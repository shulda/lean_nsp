import NspFormalization.StandardDisplayPacket
import NspFormalization.StandardParentOracle
import NspFormalization.StandardChildController
import NspFormalization.StandardHierarchicalIndex

namespace NspFormalization.StandardSearchRecursion

open StandardIndexEncoding
open Cslib.Logic.PL hiding occurrences
open StandardRowQueries (Packet encPacket)
open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open ComputableInPolyTime

universe v p w
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [DecidableEq S]

/-- Fixed data of one rank; the parent sort may vary between ranks. -/
structure RankConfig (A : Palette.{0,v,0} S X) where
  Parent : Type p
  scope : ParentSearch.Scope A Parent
  component : S → Nat

variable (r : RankConfig.{v,p} A)

noncomputable def base (n : Nat) (next : Packet A → Bool) (I : Packet A) : Bool :=
  StandardChildController.solveNative n next (StandardDisplayPacket.base r.scope r.component I)

noncomputable def separation (n : Nat) (next : Packet A → Bool)
    (q : StandardParentOracle.Request A) : Bool :=
  StandardChildController.solveNative n next
    (StandardDisplayPacket.separation r.scope r.component q.1 q.2.1 q.2.2)

/-- The actual parent loop calls the native child controller on its two
    compiled display packets, each of which calls only the next rank. -/
noncomputable def rankStep (n : Nat) (next : Packet A → Bool) : Packet A → Bool :=
  StandardParentOracle.solvePacket r.scope n (base r n next) (separation r n next)

section Time
variable [Finite S] [∀ s t, Finite (A.Colour s t)]

theorem base_time (n : Nat) (next : Packet A → Bool)
    (hn : ComputableInPolyTime next encPacket encBool) :
    ComputableInPolyTime (base r n next) encPacket encBool := by
  exact (StandardChildController.solveNative_time n next hn).comp
    (StandardDisplayPacket.base_time r.scope r.component)

theorem separation_time (n : Nat) (next : Packet A → Bool)
    (hn : ComputableInPolyTime next encPacket encBool) :
    ComputableInPolyTime (separation r n next) StandardParentOracle.encRequest encBool := by
  exact (StandardChildController.solveNative_time n next hn).comp
    (StandardDisplayPacket.separation_time r.scope r.component)

theorem rankStep_time (n : Nat) (next : Packet A → Bool)
    (hn : ComputableInPolyTime next encPacket encBool) :
    ComputableInPolyTime (rankStep r n next) encPacket encBool :=
  StandardParentOracle.solvePacket_time r.scope n _ _ (base_time r n next hn)
    (separation_time r n next hn)

end Time

/-- Ranks are fixed template parameters, not part of the input encoding.
    The number of protected index annotations grows by one per rank. -/
noncomputable def solveRanks (leaf : Packet A → Bool) :
    Nat → List (RankConfig.{v,p} A) → Packet A → Bool
  | _, [] => leaf
  | n, r :: rs => rankStep r n (solveRanks leaf (n+1) rs)

@[simp] theorem solveRanks_nil (leaf : Packet A → Bool) (n : Nat) :
    solveRanks leaf n ([] : List (RankConfig.{v,p} A)) = leaf := rfl

@[simp] theorem solveRanks_cons (leaf : Packet A → Bool) (n : Nat) (rs : List (RankConfig.{v,p} A)) :
    solveRanks leaf n (r :: rs) = rankStep r n (solveRanks leaf (n+1) rs) := rfl

section Time
variable [Finite S] [∀ s t, Finite (A.Colour s t)]

theorem solveRanks_time (leaf : Packet A → Bool) (hl : ComputableInPolyTime leaf encPacket encBool)
    (n : Nat) (rs : List (RankConfig.{v,p} A)) :
    ComputableInPolyTime (solveRanks leaf n rs) encPacket encBool := by
  induction rs generalizing n with
  | nil => exact hl
  | cons r rs ih => exact rankStep_time r n _ (ih (n+1))

def flat (I : Packet A) : StandardIndexEncoding.Input A := I.1 ++ I.2

def inputPacket (F : StandardIndexEncoding.Input A) : Packet A := (F, [])

omit [DecidableEq S] in
theorem flat_time : ComputableInPolyTime (flat (A := A)) encPacket (encInput A) :=
  listAppend' (fst (encInput A) (encInput A)) (snd (encInput A) (encInput A))

omit [DecidableEq S] in
theorem inputPacket_time : ComputableInPolyTime (inputPacket (A := A)) (encInput A) encPacket :=
  id'.prod (const (encOut := encInput A) [])

theorem solveInput_time (leaf : Packet A → Bool) (hl : ComputableInPolyTime leaf encPacket encBool)
    (n : Nat) (rs : List (RankConfig.{v,p} A)) :
    ComputableInPolyTime (fun F => solveRanks leaf n rs (inputPacket F)) (encInput A) encBool :=
  (solveRanks_time leaf hl n rs).comp inputPacket_time

end Time

section Correctness

open StandardParentQueries (Values)
open StandardIndexedCertificate (Mask problem)
open StandardParentPartitionState (pairs selected pairs_iff selected_iff)
open StandardChildController (LocalContracts)
open StandardRowStateSize (ChildState)

/-- The next rank decides the indexed problem on the two lists together. -/
def Decides {n : Nat} (M : Mask A n) (next : Packet A → Bool) : Prop :=
  ∀ I, next I = true ↔ flat I ∈ problem M

noncomputable def semanticOracle {n : Nat} (M : Mask A n) (I : Packet A) : Bool := by
  classical
  exact decide (flat I ∈ problem M)

theorem semanticOracle_correct {n : Nat} (M : Mask A n) : Decides M (semanticOracle M) := by
  classical
  intro I
  simp [semanticOracle]

theorem eq_semanticOracle {n : Nat} (M : Mask A n) (next : Packet A → Bool)
    (h : Decides M next) : next = semanticOracle M := by
  funext I
  have he := (h I).trans ((semanticOracle_correct M I).symm)
  cases h₁ : next I <;> cases h₂ : semanticOracle M I <;> simp_all

/-- A display packet has the native local assembly contracts and its full
    initial assembly is exactly the original requested indexed problem.
    This is a geometric premise, not a supplied decision procedure. -/
def DisplayGeometry (n : Nat) (M : Mask A n) (Mnext : Mask A (n+1))
    (J : Packet A) (F : Input A) : Prop :=
  ∃ G : Packet A → RowSearch.Assembly Nat Nat (Values X),
    (∀ I, ChildState J I → valid (n+2) (flat I) = true →
      LocalContracts G I n (semanticOracle Mnext)) ∧
    ((∃ a, (G (StandardRowState.initial J)).Full a) ↔ F ∈ problem M)

theorem display_correct (n : Nat) (M : Mask A n) (Mnext : Mask A (n+1))
    (next : Packet A → Bool) (hn : Decides Mnext next) (J : Packet A) (F : Input A)
    (hg : DisplayGeometry n M Mnext J F) (hv : valid (n+1) (flat J) = true) :
    StandardChildController.solveNative n next J = true ↔ F ∈ problem M := by
  rw [eq_semanticOracle Mnext next hn]
  obtain ⟨G,hG,hF⟩ := hg
  exact (StandardChildController.solveNative_correct G n _ J hG hv).trans hF

/-- The outstanding geometric contracts at a rank, restricted to valid
    provisional packets and separation requests that actually occur. -/
structure RankGeometry (n : Nat) (M : Mask A n) (Mnext : Mask A (n+1)) : Prop where
  least : ∀ I : Packet A, valid (n+1) (flat I) = true →
    StandardParentQueries.relaxed r.scope I ∈ problem M →
      ∃ g : Values X, StandardParentPartitionState.Least r.scope M I g
  base : ∀ I : Packet A, valid (n+1) (flat I) = true →
    DisplayGeometry n M Mnext (StandardDisplayPacket.base r.scope r.component I)
      (StandardParentQueries.relaxed r.scope I)
  separation : ∀ I : Packet A, valid (n+1) (flat I) = true → ∀ q ∈ pairs r.scope I,
    DisplayGeometry n M Mnext (StandardDisplayPacket.separation r.scope r.component I q.1 q.2)
      (StandardParentQueries.separated r.scope I q.1 q.2)

variable [∀ s, Nonempty (X s)]

theorem rankStep_correct (n : Nat) (M : Mask A n) (Mnext : Mask A (n+1))
    (next : Packet A → Bool) (hn : Decides Mnext next)
    (hp : Nonempty (Sigma X)) (h : RankGeometry r n M Mnext) :
    Decides M (rankStep r n next) := by
  intro J
  apply StandardParentOracle.solve_correct r.scope (base r n next) (separation r n next) M hp
  · intro I hv
    exact display_correct n M Mnext next hn _ _ (h.base I hv)
      (StandardDisplayPacket.base_valid r.scope r.component n I hv)
  · intro I hv q hq
    have hh := (pairs_iff r.scope I q).mp hq
    have ha := ((selected_iff r.scope I q.1).mp hh.1).1
    have hb := ((selected_iff r.scope I q.2).mp hh.2).1
    exact display_correct n M Mnext next hn _ _ (h.separation I hv q hq)
      (StandardDisplayPacket.separation_valid r.scope r.component n I q.1 q.2 ha hb hv)
  · exact h.least

/-- Consecutive actual rank contracts, with each successive mask interpreted
    on exactly one more protected annotation. -/
def RankGeometries (M : (n : Nat) → Mask A n) :
    Nat → List (RankConfig.{v,p} A) → Prop
  | _, [] => True
  | n, r :: rs => RankGeometry r n (M n) (M (n+1)) ∧ RankGeometries M (n+1) rs

theorem solveRanks_correct (M : (n : Nat) → Mask A n) (leaf : Packet A → Bool)
    (hp : Nonempty (Sigma X)) (n : Nat) (rs : List (RankConfig.{v,p} A))
    (hg : RankGeometries M n rs) (hl : Decides (M (n+rs.length)) leaf) :
    Decides (M n) (solveRanks leaf n rs) := by
  induction rs generalizing n with
  | nil => simpa [solveRanks] using hl
  | cons r rs ih =>
    change RankGeometry r n (M n) (M (n+1)) ∧ RankGeometries M (n+1) rs at hg
    have he : n+1+rs.length = n+(r::rs).length := by simp; omega
    exact rankStep_correct r n (M n) (M (n+1)) _ (ih (n+1) hg.2 (he ▸ hl)) hp hg.1

section Time
variable [Finite S] [∀ s t, Finite (A.Colour s t)]

/-- A fixed-depth native polynomial solver from the actual fixed leaf table,
    conditional only on the stated geometric contracts and a leaf P result. -/
theorem mem_P (M : (n : Nat) → Mask A n) (hp : Nonempty (Sigma X))
    (n : Nat) (rs : List (RankConfig.{v,p} A)) (hg : RankGeometries M n rs)
    (hl : problem (M (n+rs.length)) ∈ P (encInput A)) :
    problem (M n) ∈ P (encInput A) := by
  obtain ⟨f,hf,hs⟩ := hl
  let leaf : Packet A → Bool := fun I => f (flat I)
  have ht : ComputableInPolyTime leaf encPacket encBool := hf.comp flat_time
  have hd : Decides (M (n+rs.length)) leaf := fun I => (hs (flat I)).symm
  have h := solveRanks_correct M leaf hp n rs hg hd
  refine ⟨fun F => solveRanks leaf n rs (inputPacket F), solveInput_time leaf ht n rs, ?_⟩
  intro F
  simpa [inputPacket,flat] using (h (inputPacket F)).symm

end Time
end Correctness

section Root

open StandardParentQueries (Values Annotated All Holds)
open StandardIndexedCertificate (Mask problem)
open StandardNetwork (Atom)

/-- Add an empty annotation history to every actual variable occurrence. -/
def rootName (n : Nat) : Name := (n,[])

def rootInput (F : StandardCertificateTime.Input A) : Input A :=
  F.map (Constraint.relabel rootName)

omit [DecidableEq S] in
theorem forget_rootInput (F : StandardCertificateTime.Input A) : forget (rootInput F) = F := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    simp only [rootInput,forget,List.map_cons,List.cons.injEq] at *
    refine ⟨?_,ih⟩
    cases c
    simp [Constraint.relabel,List.map_map,Function.comp_def,rootName]

omit [DecidableEq S] in
theorem tags_rootInput (F : StandardCertificateTime.Input A) :
    tags (rootInput F) = (StandardCertificateTime.tags F).map (fun p => (p.1,rootName p.2)) := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    have hc : tagsC (c.relabel rootName) =
        (StandardCertificateTime.tagsC c).map (fun p => (p.1,rootName p.2)) := by
      rcases c with ⟨r,l⟩
      cases r with
      | inl s => cases l <;> rfl
      | inr e => cases l with
        | nil => rfl
        | cons a rest => cases rest <;> rfl
    simpa [rootInput,tags,StandardCertificateTime.tags,List.flatMap_cons,List.map_append,hc] using
      congrArg (List.append (tagsC (c.relabel rootName))) ih

omit [DecidableEq S] in
theorem rootInput_wf (F : StandardCertificateTime.Input A)
    (h : F.WellFormed (StandardNetwork.arity A)) :
    (rootInput F).WellFormed (StandardNetwork.arity A) := by
  intro c hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
  simpa [Constraint.relabel] using h b hb

omit [DecidableEq S] in
theorem rootTag_mem (F : StandardCertificateTime.Input A) (s : S) (n : Nat) :
    (s,rootName n) ∈ tags (rootInput F) ↔ (s,n) ∈ StandardCertificateTime.tags F := by
  rw [tags_rootInput,List.mem_map]
  constructor
  · rintro ⟨⟨t,m⟩,hm,he⟩
    cases he
    exact hm
  · intro h
    exact ⟨(s,n),h,rfl⟩

/-- Only realized colours need to satisfy the empty-history mask. -/
def RootMask (M : Mask A 0) : Prop :=
  ∀ s t (p : Pattern 0) (x : X s) (y : X t), M s t p (A.colour s t x y)

theorem root_valid_of_coherent (F : StandardCertificateTime.Input A)
    (hw : F.WellFormed (StandardNetwork.arity A))
    (hc : StandardNetwork.Coherent (StandardNetwork.atoms F)) :
    valid 0 (rootInput F) = true := by
  apply (valid_iff _ _).mpr
  refine ⟨rootInput_wf F hw,?_,?_⟩
  · intro a ha
    rw [tags_rootInput,List.mem_map] at ha
    obtain ⟨⟨s,n⟩,_,rfl⟩ := ha
    rfl
  · intro a ha b hb he
    rw [tags_rootInput,List.mem_map] at ha hb
    obtain ⟨⟨s,n⟩,hs,rfl⟩ := ha
    obtain ⟨⟨t,m⟩,ht,rfl⟩ := hb
    change n = m at he
    subst m
    rw [StandardCertificateTime.tags_eq F hw] at hs ht
    have e := hc s t n hs ht
    subst t
    rfl

variable [∀ s, Nonempty (X s)]

/-- Root correctness includes malformed syntax, conflicting sort declarations,
    and the empty list; it does not silently restrict the native input type. -/
theorem rootInput_correct (M : Mask A 0) (hM : RootMask M)
    (F : StandardCertificateTime.Input A) :
    rootInput F ∈ problem M ↔ F ∈ StandardNetwork.problem A := by
  classical
  constructor
  · intro h
    have hv := h.2.1
    have hw : F.WellFormed (StandardNetwork.arity A) := by
      simpa only [forget_rootInput] using
        forget_wellFormed (rootInput F) ((valid_iff _ _).mp hv).1
    obtain ⟨hp,g,_,hg⟩ := (StandardParentQueries.native_iff M _ hv).mp h
    let f : Nat → Sigma X := fun n =>
      if hn : ∃ s, (s,n) ∈ StandardCertificateTime.tags F then
        ⟨Classical.choose hn,g (Classical.choose hn) (rootName n)⟩
      else Classical.choice hp
    have hf (s : S) (n : Nat) (hs : (s,n) ∈ StandardCertificateTime.tags F) :
        f n = ⟨s,g s (rootName n)⟩ := by
      have hn : ∃ t, (t,n) ∈ StandardCertificateTime.tags F := ⟨s,hs⟩
      have he := ((valid_iff _ _).mp hv).2.2 _ ((rootTag_mem F s n).mpr hs)
        _ ((rootTag_mem F (Classical.choose hn) n).mpr (Classical.choose_spec hn)) rfl
      have hs' : s = Classical.choose hn := congrArg Prod.fst he
      simp only [f,dite_eq_left hn]
      rw [← hs']
    rw [StandardNetwork.problem,ExactCSPSAT.mem_iff]
    refine ⟨hw,f,(StandardNetwork.eval_iff A _ f).mpr ?_⟩
    intro c hc
    obtain ⟨a,_,rfl⟩ := Atom.parse_of_arity c (hw c hc)
    have htags : ∀ s n, (s,n) ∈ a.tags → (s,n) ∈ StandardCertificateTime.tags F := by
      intro s n h
      exact List.mem_flatMap.mpr ⟨a.toConstraint,hc,by simpa using h⟩
    have hh := hg (a.toConstraint.relabel rootName) (List.mem_map.mpr ⟨_,hc,rfl⟩)
    cases a with
    | guard s n =>
      change StandardNetwork.sem A (.inl s) [f n] = true
      rw [hf s n (htags s n (by simp [Atom.tags]))]
      simp
    | edge s t L n m =>
      change L (A.colour s t (g s (rootName n)) (g t (rootName m))) = true at hh
      change StandardNetwork.sem A (.inr ⟨s,t,L⟩) [f n,f m] = true
      rw [hf s n (htags s n (by simp [Atom.tags])),hf t m (htags t m (by simp [Atom.tags]))]
      simpa [StandardNetwork.sem] using hh
  · intro h
    rw [StandardNetwork.problem,ExactCSPSAT.mem_iff] at h
    obtain ⟨hw,f,hf⟩ := h
    have hp : Nonempty (Sigma X) := ⟨f 0⟩
    have he := StandardNetwork.atoms_roundtrip F hw
    have ha : CSP.eval (StandardNetwork.sem A) f ((StandardNetwork.atoms F).map Atom.toConstraint) = true := by
      rwa [he]
    have hs (s : S) (n : Nat) (h : (s,n) ∈ StandardCertificateTime.tags F) : (f n).1 = s :=
      StandardNetwork.tag_of_solution _ f ha s n (by rwa [← StandardCertificateTime.tags_eq F hw])
    have hv := root_valid_of_coherent F hw (fun s t n h₁ h₂ =>
      (StandardNetwork.tag_of_solution _ f ha s n h₁).symm.trans
        (StandardNetwork.tag_of_solution _ f ha t n h₂))
    let g : Values X := fun s a => if h : (f a.1).1 = s then h ▸ (f a.1).2
      else Classical.choice inferInstance
    have hg (s : S) (n : Nat) (h : (s,n) ∈ StandardCertificateTime.tags F) :
        f n = ⟨s,g s (rootName n)⟩ := by
      simp only [g,rootName,dite_eq_left (hs s n h)]
      exact StandardNetwork.tag_cast (f n) s (hs s n h)
    apply (StandardParentQueries.native_iff M _ hv).mpr
    refine ⟨hp,g,?_,?_⟩
    · intro a _ b _
      exact hM _ _ _ _ _
    · intro c hc
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
      obtain ⟨a,_,rfl⟩ := Atom.parse_of_arity b (hw b hb)
      have ht : ∀ s n, (s,n) ∈ a.tags → (s,n) ∈ StandardCertificateTime.tags F := by
        intro s n h
        exact List.mem_flatMap.mpr ⟨a.toConstraint,hb,by simpa using h⟩
      have hh := (StandardNetwork.eval_iff A _ f).mp hf _ hb
      cases a with
      | guard => trivial
      | edge s t L n m =>
        change StandardNetwork.sem A (.inr ⟨s,t,L⟩) [f n,f m] = true at hh
        rw [hg s n (ht s n (by simp [Atom.tags])),hg t m (ht t m (by simp [Atom.tags]))] at hh
        simpa [Atom.toConstraint,Constraint.relabel,Holds,StandardNetwork.sem] using hh

section Time
variable [Finite S] [∀ s t, Finite (A.Colour s t)]

omit [DecidableEq S] [∀ s, Nonempty (X s)] in
theorem rootName_time : ComputableInPolyTime rootName encNat encName :=
  id'.prod (const (encOut := encList encNat) [])

omit [DecidableEq S] [∀ s, Nonempty (X s)] in
theorem rootInput_time : ComputableInPolyTime (rootInput (A := A)) (StandardNetwork.encoding A) (encInput A) := by
  apply ComputableInPolyTime.map
  exact encConstraint_mk_polyTime (encConstraint_rel_polyTime id')
    ((ComputableInPolyTime.map rootName_time).comp (encConstraint_scope_polyTime id'))

theorem native_mem_P (M : (n : Nat) → Mask A n) (hp : Nonempty (Sigma X))
    (rs : List (RankConfig.{v,p} A)) (hroot : RootMask (M 0))
    (hg : RankGeometries M 0 rs)
    (hl : problem (M rs.length) ∈ P (encInput A)) :
    StandardNetwork.problem A ∈ P (StandardNetwork.encoding A) := by
  obtain ⟨f,hf,hs⟩ := mem_P M hp 0 rs hg (by rw [Nat.zero_add]; exact hl)
  refine ⟨fun F => f (rootInput F),hf.comp rootInput_time,?_⟩
  intro F
  exact (rootInput_correct (M 0) hroot F).symm.trans (hs (rootInput F))

end Time
end Root

section HierarchyLeaf

open HierarchicalProjectionReadout HierarchicalCopiedAge SafeBandProjectedAge HierarchicalProjectionMatch
open BinaryExtraction AgeExtensionSchedule
open HierarchicalIndexTable (CopyLaws RawCopyOp)
open HierarchicalIndexReindex (mask)
open StandardIndexedCertificate (Mask)

variable [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable [∀ s, Nonempty (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}

/-- Connect the native recursive solver to the existing finite indexed table,
    with its conservative WNU and copy-operation premises left explicit. -/
theorem native_mem_P_of_hierarchy_leaf (H : Hierarchy hom normal nonhard)
    [Finite H.Rank] (rs : List (RankConfig.{v,p} A)) (e : Fin rs.length ≃ H.Rank)
    (M : (n : Nat) → Mask A n) (hp : Nonempty (Sigma X))
    (hroot : RootMask (M 0)) (hg : RankGeometries M 0 rs)
    (hleaf : M rs.length = mask H e)
    (hfinite : FineWNUCertificate.FiniteWNUTractability)
    (available : ∀ n : H.Rank → Nat, (∀ k, 3 ≤ n k) →
      ∃ N : Model.{0,v,0} (copyLanguage (nativeScheme H n) A),
        ExactAge H (nativeScheme H n) N ∧
          ∃ f : RawCopyOp (A := A) H (nativeScheme H n), CopyLaws H N f) :
    StandardNetwork.problem A ∈ P (StandardNetwork.encoding A) := by
  apply native_mem_P M hp rs hroot hg
  rw [hleaf]
  exact StandardHierarchicalIndex.native_mem_P H e hfinite available

end HierarchyLeaf

end NspFormalization.StandardSearchRecursion
