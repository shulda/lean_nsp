import NspFormalization.ProjectedSupportComparisonWitness
import NspFormalization.ProjectedSupportResidual

set_option maxHeartbeats 3000000

namespace NspFormalization.ProjectedSupportDescent
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge
open ProjectedComparisonMasks ProjectedComparisonLimit ProjectedSupportPlacement ProjectedSupportPinning
open ProjectedSupportComparisonWitness ProjectedOwnerReadout ProjectedMixedAlgebraicity OrbitAvoidance CoordinateForest
open SafeBandCorrespondence SiteCyclicDiagram NativeSiteRecurrence
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n) {c e : Copy P} (p : ProjectedComparisonMasks.Site H P c e)
variable (M N : Model.{0,v,0} (copyLanguage P A))
variable (haM : ExactAge H P M) (haN : ExactComparisonAge H P p N)

/-- A retained role is either omitted, a real value, or an actual owner cut
    on that role. The cut is the original representative, not a new symbol. -/
inductive Slot (i : Copy P) where
  | omitted
  | real
  | owner (d : CutIndex A) (hi : Nonempty (SafeParentChart.ParentMap d.invariant i.1))

variable {i : Copy P}

/-- Literal equality of the ambient readout. -/
def agrees (r : Slot H P i) (x y : M.Point i) : Prop := match r with
  | .omitted => True
  | .real => x = y
  | .owner d hi => copyOwner H P M haM d i hi x = copyOwner H P M haM d i hi y

/-- Literal equality of the actual comparison readout. -/
def compAgrees (r : Slot H P i) (x y : N.Point i) : Prop := match r with
  | .omitted => True
  | .real => x = y
  | .owner d hi => comparisonCopyOwner H P p N haN d i hi x = comparisonCopyOwner H P p N haN d i hi y

noncomputable def entries (r : Slot H P i) (x : M.Point i) : List (Entry H P M haM) := match r with
  | .omitted => []
  | .real => [.inl ⟨i,x⟩]
  | .owner d hi => [.inr ⟨d,copyOwner H P M haM d i hi x⟩]

theorem entries_rep (r : Slot H P i) (x : M.Point i) (a : Entry H P M haM)
    (h : a ∈ entries H P M haM r x) : Represents H P M haM a ⟨i,x⟩ := by
  cases r with
  | omitted => simp [entries] at h
  | real =>
    have he := List.mem_singleton.mp h
    subst a
    rfl
  | owner d hi =>
    have he := List.mem_singleton.mp h
    subst a
    exact (represents_owner_iff H P M haM d i hi x _).mpr rfl

theorem entries_eq (r : Slot H P i) (x y : M.Point i) (h : agrees H P M haM r x y) :
    entries H P M haM r x = entries H P M haM r y := by
  cases r with
  | omitted => rfl
  | real => exact congrArg (entries H P M haM (.real : Slot H P i)) h
  | owner d hi =>
    change copyOwner H P M haM d i hi x = copyOwner H P M haM d i hi y at h
    simp only [entries,h]

theorem agrees_symm (r : Slot H P i) (x y : M.Point i) :
    agrees H P M haM r x y → agrees H P M haM r y x := by
  cases r with
  | omitted => exact id
  | real => exact Eq.symm
  | owner d hi => exact Eq.symm

/-- Readout equality is both preserved and reflected by a matching pair. -/
theorem agrees_transfer (r : Slot H P i) {x y : M.Point i} {u z : N.Point i}
    (he : N.colour i i u z = M.colour i i x y) :
    compAgrees H P p N haN r u z ↔ agrees H P M haM r x y := by
  cases r with
  | omitted => rfl
  | real => exact real_eq_transfer H P M N he
  | owner d hi => exact comparisonCopyOwner_iff H P p M N haM haN d hi hi he

/-- An automorphism fixing the recorded entries preserves their actual values. -/
theorem agrees_fixed (r : Slot H P i) (x : M.Point i) (L : List (Entry H P M haM))
    (g : Relabelling M.palette) (hg : (fixMixed H P M haM L).mem g)
    (h : ∀ a ∈ entries H P M haM r x, a ∈ L) :
    agrees H P M haM r (g.forward i x) x := by
  cases r with
  | omitted => trivial
  | real => exact retained_real_fixed H P M haM x L g hg (h _ (by simp [entries]))
  | owner d hi => exact retained_owner_fixed H P M haM d hi x L g hg (h _ (by simp [entries]))

theorem agrees_of_fixed (r : Slot H P i) (x y : M.Point i)
    (L K : List (Entry H P M haM)) (g h : Relabelling M.palette)
    (hg : (fixMixed H P M haM L).mem g) (hh : (fixMixed H P M haM K).mem h)
    (hx : ∀ a ∈ entries H P M haM r x, a ∈ L) (hy : ∀ a ∈ entries H P M haM r y, a ∈ K) :
    agrees H P M haM r (g.forward i x) (h.forward i y) ↔ agrees H P M haM r x y := by
  cases r with
  | omitted => rfl
  | real =>
    change g.forward i x = h.forward i y ↔ x = y
    rw [retained_real_fixed H P M haM x L g hg (hx _ (by simp [entries])),
      retained_real_fixed H P M haM y K h hh (hy _ (by simp [entries]))]
  | owner d hi =>
    change copyOwner H P M haM d i hi (g.forward i x) = copyOwner H P M haM d i hi (h.forward i y) ↔ _
    rw [retained_owner_fixed H P M haM d hi x L g hg (hx _ (by simp [entries])),
      retained_owner_fixed H P M haM d hi y K h hh (hy _ (by simp [entries]))]
    rfl

section Pair
variable {σ : Bool → Copy P}
variable {u : SiteCyclicDiagram.Site M.Point σ} {w : SiteCyclicDiagram.Site N.Point σ}

abbrev Reads (σ : Bool → Copy P) := (b : Bool) → Slot H P (σ b)

def same (r : Reads H P σ) (x y : SiteCyclicDiagram.Site M.Point σ) : Prop :=
  ∀ b, agrees H P M haM (r b) (x b) (y b)

def compSame (r : Reads H P σ) (x y : SiteCyclicDiagram.Site N.Point σ) : Prop :=
  ∀ b, compAgrees H P p N haN (r b) (x b) (y b)

/-- Exact readout comparison for every matching record. -/
theorem same_transfer (r : Reads H P σ) {a b : FixedSite N.palette w} {x y : FixedSite M.palette u}
    (he : record x y = record a b) :
    compSame H P p N haN r a.val b.val ↔ same H P M haM r x.val y.val := by
  exact forall_congr' (fun k => agrees_transfer H P p M N haM haN (r k)
    ((congrFun (congrFun he k) k).symm))

variable (E : Setoid (FixedSite M.palette u))
variable (homM : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette I)
variable (hE : ∀ g : Relabelling M.palette, ∀ x y, E.r x y → E.r (act g x) (act g y))

/-- Saturation of the original equivalence under retained readouts transfers
    to the genuine comparison equivalence, by a simultaneous two-site lift. -/
theorem comparison_saturated (hw : ∀ a b, Read N.palette w w a b = Read M.palette u u a b)
    (r : Reads H P σ) (hs : ∀ x y : FixedSite M.palette u, same H P M haM r x.val y.val → E.r x y)
    (a b : FixedSite N.palette w) (hab : compSame H P p N haN r a.val b.val) :
    (comparisonSetoid H P p M N haM haN E homM hE hw).r a b := by
  let z : Fin 2 → FixedSite N.palette w := fun i => if i = 0 then a else b
  obtain ⟨f,hf⟩ := comparison_lift_sites H P p M N haM haN hw z
  have he : record (f 0) (f 1) = record a b := hf 0 1
  exact (comparisonSetoid_iff H P p M N haM haN E homM hE hw he).mpr
    (hs _ _ ((same_transfer H P p M N haM haN r he).mp hab))

end Pair

section Placement
variable {u : SiteCyclicDiagram.Site M.Point (roles H P c e)} {w : SiteCyclicDiagram.Site N.Point (roles H P c e)}

/-- Keep both the old and proposed readout of each role in a literal mixed
    frame, so neither the relation nor the new equality is lost in repair. -/
noncomputable def frame (r s : Reads H P (roles H P c e)) (x : SiteCyclicDiagram.Site M.Point (roles H P c e)) :
    RoleFrame H P M haM (x false) (x true) where
  left := entries H P M haM (r false) (x false) ++ entries H P M haM (s false) (x false)
  right := entries H P M haM (r true) (x true) ++ entries H P M haM (s true) (x true)
  left_rep a h := by
    rcases List.mem_append.mp h with h | h
    · exact entries_rep H P M haM _ _ a h
    · exact entries_rep H P M haM _ _ a h
  right_rep a h := by
    rcases List.mem_append.mp h with h | h
    · exact entries_rep H P M haM _ _ a h
    · exact entries_rep H P M haM _ _ a h

theorem frame_contains (r s : Reads H P (roles H P c e)) (x : SiteCyclicDiagram.Site M.Point (roles H P c e)) (b : Bool) :
    (∀ a ∈ entries H P M haM (r b) (x b), a ∈ (frame H P M haM r s x).entries) ∧
    (∀ a ∈ entries H P M haM (s b) (x b), a ∈ (frame H P M haM r s x).entries) := by
  cases b <;> simp only [frame,RoleFrame.entries,List.mem_append] <;> tauto

/-- A common retained role gives precisely the shared-frame contract used
    by the actual two-sided repair. The other role need not agree. -/
theorem frame_shared (r s : Reads H P (roles H P c e)) (x y : SiteCyclicDiagram.Site M.Point (roles H P c e))
    (hshare : ∃ b, agrees H P M haM (r b) (x b) (y b) ∧ agrees H P M haM (s b) (x b) (y b)) :
    LeftShared H P M haM (frame H P M haM r s x) (frame H P M haM r s y) ∨
    RightShared H P M haM (frame H P M haM r s x) (frame H P M haM r s y) := by
  obtain ⟨b,hr,hs⟩ := hshare
  have er := entries_eq H P M haM (r b) (x b) (y b) hr
  have es := entries_eq H P M haM (s b) (x b) (y b) hs
  have eq := congrArg₂ List.append er es
  cases b
  · left
    change (frame H P M haM r s x).left = (frame H P M haM r s y).left at eq
    exact ⟨fun a h => (frame H P M haM r s y).left_rep a (eq ▸ h),
      fun a h => (frame H P M haM r s x).left_rep a (eq.symm ▸ h)⟩
  · right
    change (frame H P M haM r s x).right = (frame H P M haM r s y).right at eq
    exact ⟨fun a h => (frame H P M haM r s y).right_rep a (eq ▸ h),
      fun a h => (frame H P M haM r s x).right_rep a (eq.symm ▸ h)⟩

variable (E : Setoid (FixedSite M.palette u))
variable (hroot : Finite H.RootType) (hproper : ∀ d, Finite (H.ProperType d))
variable (homM : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette I)
variable (hE : ∀ g : Relabelling M.palette, ∀ x y, E.r x y → E.r (act g x) (act g y))
variable (hp : Read M.palette u u false true = p.label) (hne : c ≠ e)
variable (hw : ∀ a b, Read N.palette w w a b = Read M.palette u u a b)
include hroot hproper hp hne

/-- The non-conflict branch transfers a proposed pair to the actual
    comparison, preserving/reflection of both retained and proposed values,
    and exact membership in the saturated site equivalence. -/
theorem comparison_pair (r s : Reads H P (roles H P c e))
    (hsat : ∀ x y : FixedSite M.palette u, same H P M haM r x.val y.val → E.r x y)
    (x y : FixedSite M.palette u)
    (hshare : ∃ b, agrees H P M haM (r b) (x.val b) (y.val b) ∧
      agrees H P M haM (s b) (x.val b) (y.val b))
    (hsafe : ∀ k, Tied H P p k → ¬ ProjectedSupportFirst.Conflict H P M k y x) :
    ∃ a b : FixedSite N.palette w,
      ((comparisonSetoid H P p M N haM haN E homM hE hw).r a b ↔ E.r x y) ∧
      (∀ j, compAgrees H P p N haN (r j) (a.val j) (b.val j) ↔
        agrees H P M haM (r j) (x.val j) (y.val j)) ∧
      (∀ j, compAgrees H P p N haN (s j) (a.val j) (b.val j) ↔
        agrees H P M haM (s j) (x.val j) (y.val j)) := by
  let L := frame H P M haM r s x.val
  let K := frame H P M haM r s y.val
  have safe (k : H.Rank) (hk : Tied H P p k) (i j : Bool) :
      ¬ StrictRead H P M k (y.val i) (x.val j) := by
    rintro ⟨a,b,he,ht⟩
    exact hsafe k hk ⟨i,j,a,b,he,ht⟩
  obtain ⟨g,h,hg,hh,z,hz⟩ := repair_and_realize H P p M N haM haN hroot hproper homM hne
    (x.val false) (x.val true) (y.val false) (y.val true)
    ((x.property false true).trans hp) ((y.property false true).trans hp) L K
    (frame_shared H P M haM r s x.val y.val hshare)
    (fun k hk => ⟨safe k hk false false,safe k hk false true,safe k hk true false,safe k hk true true⟩)
  let x' := act g x
  let y' := act h y
  have hxz (j : Bool) : twoSites H P M (g.forward c (x.val false)) (g.forward e (x.val true))
      (h.forward c (y.val false)) (h.forward e (y.val true)) 0 j = x'.val j := by cases j <;> rfl
  have hyz (j : Bool) : twoSites H P M (g.forward c (x.val false)) (g.forward e (x.val true))
      (h.forward c (y.val false)) (h.forward e (y.val true)) 1 j = y'.val j := by cases j <;> rfl
  let a : FixedSite N.palette w := ⟨z 0,fun j k => by
    have he := hz 0 0 j k
    change N.colour _ _ _ _ = M.colour _ _ _ _ at he
    rw [hxz,hxz] at he
    exact he.trans ((x'.property j k).trans (hw j k).symm)⟩
  let b : FixedSite N.palette w := ⟨z 1,fun j k => by
    have he := hz 1 1 j k
    change N.colour _ _ _ _ = M.colour _ _ _ _ at he
    rw [hyz,hyz] at he
    exact he.trans ((y'.property j k).trans (hw j k).symm)⟩
  have he : record x' y' = record a b := by
    funext j k
    have eq := hz 0 1 j k
    change N.colour _ _ _ _ = M.colour _ _ _ _ at eq
    rw [hxz,hyz] at eq
    exact eq.symm
  have hx : E.r x' x := hsat _ _ (fun j => agrees_fixed H P M haM (r j) (x.val j) L.entries g hg
    (frame_contains H P M haM r s x.val j).1)
  have hy : E.r y' y := hsat _ _ (fun j => agrees_fixed H P M haM (r j) (y.val j) K.entries h hh
    (frame_contains H P M haM r s y.val j).1)
  refine ⟨a,b,(comparisonSetoid_iff H P p M N haM haN E homM hE hw he).trans
    ⟨fun h => E.trans (E.symm hx) (E.trans h hy),fun h => E.trans hx (E.trans h (E.symm hy))⟩,?_,?_⟩
  · intro j
    exact (agrees_transfer H P p M N haM haN (r j) ((congrFun (congrFun he j) j).symm)).trans
      (agrees_of_fixed H P M haM (r j) (x.val j) (y.val j) L.entries K.entries g h hg hh
        (frame_contains H P M haM r s x.val j).1 (frame_contains H P M haM r s y.val j).1)
  · intro j
    exact (agrees_transfer H P p M N haM haN (s j) ((congrFun (congrFun he j) j).symm)).trans
      (agrees_of_fixed H P M haM (s j) (x.val j) (y.val j) L.entries K.entries g h hg hh
        (frame_contains H P M haM r s x.val j).2 (frame_contains H P M haM r s y.val j).2)

/-- Any comparison descent along the chosen actual original representatives
    is sound in the ambient slice for every non-conflicting proposed pair. -/
theorem transfer_descent (r s : Reads H P (roles H P c e))
    (hsat : ∀ x y : FixedSite M.palette u, same H P M haM r x.val y.val → E.r x y)
    (hc : ∀ a b : FixedSite N.palette w, compSame H P p N haN s a.val b.val →
      (comparisonSetoid H P p M N haM haN E homM hE hw).r a b)
    (x y : FixedSite M.palette u) (hs : same H P M haM s x.val y.val)
    (hshare : ∃ j, agrees H P M haM (r j) (x.val j) (y.val j))
    (hsafe : ∀ k, Tied H P p k → ¬ ProjectedSupportFirst.Conflict H P M k y x) : E.r x y := by
  obtain ⟨j,hj⟩ := hshare
  obtain ⟨a,b,he,_,hnew⟩ := comparison_pair H P p M N haM haN E hroot hproper homM hE hp hne hw
    r s hsat x y ⟨j,hj,hs j⟩ hsafe
  exact he.mp (hc a b (fun j => (hnew j).mpr (hs j)))

/-- A terminal comparison slice cannot identify different retained values
    in a non-conflicting ambient pair. -/
theorem transfer_terminal (r : Reads H P (roles H P c e))
    (hsat : ∀ x y : FixedSite M.palette u, same H P M haM r x.val y.val → E.r x y)
    (hc : ∀ a b : FixedSite N.palette w, (comparisonSetoid H P p M N haM haN E homM hE hw).r a b →
      (∃ j, compAgrees H P p N haN (r j) (a.val j) (b.val j)) → compSame H P p N haN r a.val b.val)
    (x y : FixedSite M.palette u) (hxy : E.r x y)
    (hshare : ∃ j, agrees H P M haM (r j) (x.val j) (y.val j))
    (hsafe : ∀ k, Tied H P p k → ¬ ProjectedSupportFirst.Conflict H P M k y x) :
    same H P M haM r x.val y.val := by
  obtain ⟨j,hj⟩ := hshare
  obtain ⟨a,b,he,hr,_⟩ := comparison_pair H P p M N haM haN E hroot hproper homM hE hp hne hw
    r r hsat x y ⟨j,hj,hj⟩ hsafe
  have h := hc a b (he.mpr hxy) ⟨j,(hr j).mpr hj⟩
  exact fun k => (hr k).mp (h k)

end Placement

section Product
open ProjectedSupportProduct ProjectedSupportResidual OrbitalRecurrenceTransfer
universe z
variable {I : Type z} [DecidableEq I] {σ : I → Bool → Copy P}
variable (ref : (i : I) → SiteCyclicDiagram.Site M.Point (σ i))
variable (E : Setoid ((i : I) → Sites H P M ref i))
variable (i₀ : I) (q : ProjectedComparisonMasks.Site H P (σ i₀ false) (σ i₀ true))

omit [DecidableEq I] in
/-- The selected first descent is exactly a pair of role readouts: keep
    both real slots, keep a single proper parent, or omit both at the root. -/
def firstReads (D : FirstChoice H P M ref E i₀ q) : Reads H P (σ i₀) := match D with
  | .keep _ => fun _ => .real
  | .parent (.inl _) _ _ => fun _ => .omitted
  | .parent (.inr ⟨d,_⟩) hw _ => fun b => match b with
    | false => .owner (H.rep d) (relevant_maps H P hw.1.1).1
    | true => .omitted

omit [DecidableEq I] in
/-- These readouts have exactly the kernel of the actual first projection. -/
theorem firstReads_iff (D : FirstChoice H P M ref E i₀ q)
    (x y : Sites H P M ref i₀) :
    same H P M haM (firstReads H P M ref E i₀ q D) x.val y.val ↔
      choiceProjection H P M ref E haM i₀ q D x = choiceProjection H P M ref E haM i₀ q D y := by
  cases D with
  | keep hw =>
    constructor
    · intro he
      exact Subtype.ext (funext fun b => he b)
    · intro he b
      exact congrFun (congrArg Subtype.val he) b
  | parent k hw hmax =>
    cases k with
    | inl l =>
      constructor
      · intro _
        rfl
      · intro _ b
        cases b <;> trivial
    | inr l =>
      obtain ⟨d,k⟩ := l
      constructor
      · intro h
        exact h false
      · intro h b
        cases b
        · exact h
        · trivial

variable (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
variable (hE : ∀ g x y, E.r x y → E.r (piAct (siteAct H P M ref) g x) (piAct (siteAct H P M ref) g y))
variable (hq : Read M.palette (ref i₀) (ref i₀) false true = q.label)

include homM hE hq in
/-- Saturation under the first readouts is a theorem for every product
    slice, not a further hypothesis of the comparison. -/
theorem firstReads_saturated (D : FirstChoice H P M ref E i₀ q)
    (b : (i : I) → Sites H P M ref i) (x y : Sites H P M ref i₀)
    (h : same H P M haM (firstReads H P M ref E i₀ q D) x.val y.val) : (slice E i₀ b).r x y :=
  choice_slice H P M ref E haM homM hE i₀ q hq D b x y
    ((firstReads_iff H P M haM ref E i₀ q D x y).mp h)

variable (qs : ∀ i, ProjectedComparisonMasks.Site H P (σ i false) (σ i true))

/-- Distinct related first readouts cannot have a tied conflict. Maximality
    excludes higher conflicts; lower ones give equal chosen parent values. -/
theorem firstReads_no_conflict (D : FirstChoice H P M ref E i₀ (qs i₀))
    (hlabel : Read M.palette (ref i₀) (ref i₀) false true = (qs i₀).label)
    (b : (i : I) → Sites H P M ref i) (x y : Sites H P M ref i₀)
    (hxy : (slice E i₀ b).r x y)
    (hne : ¬ same H P M haM (firstReads H P M ref E i₀ (qs i₀) D) x.val y.val)
    {k : H.Rank} (hk : Tied H P (qs i₀) k) : ¬ ProjectedSupportFirst.Conflict H P M k y x := by
  intro hc
  have hw : Witnessed H P M ref E i₀ (qs i₀) k := by
    refine ⟨hk,Function.update b i₀ y,Function.update b i₀ x,E.symm hxy,?_⟩
    simpa only [Function.update_self] using hc
  cases D with
  | keep hn => exact hn k hw
  | parent l hl hm =>
    apply hne
    apply (firstReads_iff H P M haM ref E i₀ (qs i₀) (.parent l hl hm) x y).mpr
    exact (parentProjection_coarsens H P M ref haM qs i₀ hk hl.1 (hm k hw) y x
      (conflict_parent H P M ref haM qs i₀ hlabel hk y x hc)).symm

end Product
end NspFormalization.ProjectedSupportDescent
