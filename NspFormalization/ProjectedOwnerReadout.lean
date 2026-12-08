import NspFormalization.HierarchicalSelfRecurrence
import NspFormalization.HierarchicalBottomAlgebraicity
import NspFormalization.HierarchicalProjectedAmalgamation

set_option maxHeartbeats 2000000

namespace NspFormalization.ProjectedOwnerReadout
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalNormalization HierarchicalProjectionMatch HierarchicalCopiedAge
open HierarchicalSelfRecurrence CoordinateForest OrbitAvoidance CutGeometry
open SafeBandCorrespondence SafeBandProjectedAP
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels Grouped Lift groupAssign grouped_finite)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)

/-- The proper coordinate equality test is intrinsic to a projected pair label,
    even across different eligible band vectors. -/
theorem pairProject_coordinate {s t : S} {l m l' m' : H.Rank → Nat}
    {x a : X s} {y b : X t} (he : pairProject H l m x y = pairProject H l' m' a b)
    (d : CutIndex A) (f : SafeParentChart.ParentMap d.invariant s)
    (g : SafeParentChart.ParentMap d.invariant t) : f x = g y ↔ f a = g b := by
  by_cases hx : ∃ k, H.Hidden k l m x y
  · obtain ⟨k,hk⟩ := hx
    by_cases ha : ∃ j, H.Hidden j l' m' a b
    · obtain ⟨j,hj⟩ := ha
      rw [pairProject_hidden H hk,pairProject_hidden H hj] at he
      have eq := profile_rank H ((rank_allowed_iff H k x y).mpr hk.1)
        ((rank_allowed_iff H j a b).mpr hj.1) (Sum.inr.inj he)
      subst j
      exact H.strict_coordinates hk.1 hj.1 d f g
    · rw [pairProject_hidden H hk,pairProject_visible H ha] at he
      cases he
  · by_cases ha : ∃ j, H.Hidden j l' m' a b
    · obtain ⟨j,hj⟩ := ha
      rw [pairProject_visible H hx,pairProject_hidden H hj] at he
      cases he
    · rw [pairProject_visible H hx,pairProject_visible H ha] at he
      obtain ⟨r,_,hr⟩ := full_edge_transitive hom s t (x,y) (a,b) (Sum.inl.inj he)
      have hx' : r.forward s x = a := congrArg Prod.fst hr
      have hy' : r.forward t y = b := congrArg Prod.snd hr
      rw [← hx',← hy']
      change _ ↔ f ((sortAction A s).act r x) = g ((sortAction A t).act r y)
      rw [f.equivariant,g.equivariant]
      exact ⟨congrArg (d.action.act r),fun he => d.action.act_injective r he⟩

/-- The equality test for a common chart includes sorts without a coordinate. -/
theorem pairProject_parent {s t : S} {l m l' m' : H.Rank → Nat}
    {x a : X s} {y b : X t} (he : pairProject H l m x y = pairProject H l' m' a b)
    (d : CutIndex A) :
    SameParent (SafeParentChart.chart d.invariant) x y ↔ SameParent (SafeParentChart.chart d.invariant) a b := by
  let hh := full_edge_transitive hom
  let hno := StandardNonhard.obstructionFree nonhard hom
  by_cases hf : Nonempty (SafeParentChart.ParentMap d.invariant s)
  · by_cases hg : Nonempty (SafeParentChart.ParentMap d.invariant t)
    · let f := hf.some
      let g := hg.some
      have readf := SafeParentChart.chart_value d.invariant hh hno d.floor f
      have readg := SafeParentChart.chart_value d.invariant hh hno d.floor g
      have eq_iff (u : X s) (z : X t) :
          SameParent (SafeParentChart.chart d.invariant) u z ↔ f u = g z := by
        unfold SameParent
        simp only [readf,readg,Option.some.injEq]
        exact ⟨fun ⟨q,hq,hr⟩ => hq.trans hr.symm,fun h => ⟨_,rfl,h.symm⟩⟩
      exact (eq_iff x y).trans ((pairProject_coordinate H he d f g).trans (eq_iff a b).symm)
    · constructor <;> rintro ⟨q,_,h⟩ <;> rw [SafeParentChart.chart_absent d.invariant hg] at h <;> cases h
  · constructor <;> rintro ⟨q,h,_⟩ <;> rw [SafeParentChart.chart_absent d.invariant hf] at h <;> cases h

/-- The selected chart and strict-rank relations are also readable on arbitrary pair lifts. -/
theorem pairProject_status {s t : S} {l m l' m' : H.Rank → Nat}
    {x a : X s} {y b : X t} (he : pairProject H l m x y = pairProject H l' m' a b) (j : H.Rank) :
    (H.Together j x y ↔ H.Together j a b) ∧ (H.Strict j x y ↔ H.Strict j a b) := by
  by_cases hx : ∃ k, H.Hidden k l m x y
  · obtain ⟨k,hk⟩ := hx
    by_cases ha : ∃ r, H.Hidden r l' m' a b
    · obtain ⟨r,hr⟩ := ha
      rw [pairProject_hidden H hk,pairProject_hidden H hr] at he
      have eq := profile_rank H ((rank_allowed_iff H k x y).mpr hk.1)
        ((rank_allowed_iff H r a b).mpr hr.1) (Sum.inr.inj he)
      subst r
      refine ⟨H.strict_together hk.1 hr.1,?_⟩
      constructor
      · intro hj
        exact (H.strict_unique hj hk.1).symm ▸ hr.1
      · intro hj
        exact (H.strict_unique hj hr.1).symm ▸ hk.1
    · rw [pairProject_hidden H hk,pairProject_visible H ha] at he
      cases he
  · by_cases ha : ∃ k, H.Hidden k l' m' a b
    · obtain ⟨k,hk⟩ := ha
      rw [pairProject_visible H hx,pairProject_hidden H hk] at he
      cases he
    · rw [pairProject_visible H hx,pairProject_visible H ha] at he
      exact ⟨H.together_fine (Sum.inl.inj he), H.strict_fine (Sum.inl.inj he)⟩

section Model
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A))

/-- A finite family of actual points, grouped by the copied sort. -/
def Frame (L : List (Sigma M.Point)) (c : Copy P) := {x : M.Point c // Sigma.mk c x ∈ L}

/-- The frame is finite independently of the size of the projected sorts. -/
theorem frame_finite (L : List (Sigma M.Point)) : FiniteFamily (Frame H P M L) := by
  classical
  let f (z : Sigma (Frame H P M L)) : {z : Sigma M.Point // z ∈ L.toFinset} :=
    ⟨⟨z.1,z.2.val⟩,List.mem_toFinset.mpr z.2.property⟩
  let : Finite (Sigma (Frame H P M L)) := Finite.of_injective f (by
    rintro ⟨c,x⟩ ⟨e,y⟩ h
    have he := congrArg Subtype.val h
    change (Sigma.mk c x.val : Sigma M.Point) = Sigma.mk e y.val at he
    have hc : c = e := congrArg Sigma.fst he
    subst e
    have hv : x.val = y.val := by injection he
    exact congrArg (Sigma.mk c) (Subtype.ext hv))
  exact FiniteFamily.of_finite

/-- Every finite projected frame has a simultaneous original fine lift. -/
theorem lift_frame (ha : ExactAge H P M) (L : List (Sigma M.Point)) :
    ∃ f : Lift (X := X) P (Frame H P M L), Valid H P f ∧ Maximal H P f ∧
      ∀ c e x y, pairProject H (copyLabels P c) (copyLabels P e) (f c x) (f e y) =
        M.colour c e x.val y.val :=
  lift_assignment H P M ha (frame_finite H P M L) (fun c (x : Frame H P M L c) => x.val)

/-- Projected vertices that carry this proper owner coordinate. -/
def Part (d : CutIndex A) := {p : Sigma M.Point // Nonempty (SafeParentChart.ParentMap d.invariant p.1.1)}

/-- Equality of actual owner values is read from the projected label. -/
def Read (d : CutIndex A) (p q : Sigma M.Point) : Prop :=
  ∃ x : X p.1.1, ∃ y : X q.1.1,
    pairProject H (copyLabels P p.1) (copyLabels P q.1) x y = M.colour p.1 q.1 p.2 q.2 ∧
    SameParent (SafeParentChart.chart d.invariant) x y

/-- Any representatives of the projected label give the same answer. -/
theorem read_iff (d : CutIndex A) {p q : Sigma M.Point} {x : X p.1.1} {y : X q.1.1}
    (he : pairProject H (copyLabels P p.1) (copyLabels P q.1) x y = M.colour p.1 q.1 p.2 q.2) :
    Read H P M d p q ↔ SameParent (SafeParentChart.chart d.invariant) x y := by
  constructor
  · rintro ⟨a,b,hab,h⟩
    exact (pairProject_parent H (hab.trans he.symm) d).mp h
  · exact fun h => ⟨x,y,he,h⟩

/-- An automorphism preserves the readout, even between distinct copies. -/
theorem read_move (d : CutIndex A) (a : Relabelling M.palette) (p q : Sigma M.Point) :
    Read H P M d ((realAction M.palette).act a p) ((realAction M.palette).act a q) ↔ Read H P M d p q := by
  rcases p with ⟨c,x⟩
  rcases q with ⟨e,y⟩
  unfold Read
  change (∃ u : X c.1, ∃ z : X e.1,
    pairProject H (copyLabels P c) (copyLabels P e) u z = M.colour c e (a.forward c x) (a.forward e y) ∧ _) ↔ _
  rw [show M.colour c e (a.forward c x) (a.forward e y) = M.colour c e x y from a.preserves c e x y]
  rfl

/-- A fine lift reads a unique owner value on every participating sort. -/
noncomputable def ownerValue (d : CutIndex A) {c : Copy P}
    (hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1)) (x : X c.1) : d.Point := hc.some x

theorem owner_value (d : CutIndex A) {c : Copy P}
    (hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1)) (x : X c.1) :
    (SafeParentChart.chart d.invariant).value c.1 x = some (ownerValue H P d hc x) :=
  SafeParentChart.chart_value d.invariant (full_edge_transitive hom)
    (StandardNonhard.obstructionFree nonhard hom) d.floor hc.some x

theorem same_parent_iff (d : CutIndex A) {c e : Copy P}
    (hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1))
    (he : Nonempty (SafeParentChart.ParentMap d.invariant e.1)) (x : X c.1) (y : X e.1) :
    SameParent (SafeParentChart.chart d.invariant) x y ↔
    ownerValue H P d hc x = ownerValue H P d he y := by
  unfold SameParent
  simp only [owner_value H P d hc x, owner_value H P d he y, Option.some.injEq]
  exact ⟨fun ⟨q,hq,hr⟩ => hq.trans hr.symm,fun h => ⟨_,rfl,h.symm⟩⟩

/-- A simultaneous frame lift reads equality exactly, not merely in one direction. -/
theorem read_frame_iff (d : CutIndex A) {L : List (Sigma M.Point)}
    {f : Lift (X := X) P (Frame H P M L)}
    (hf : ∀ c e x y, pairProject H (copyLabels P c) (copyLabels P e) (f c x) (f e y) =
        M.colour c e x.val y.val)
    (p q : Part H P M d) (hp : p.val ∈ L) (hq : q.val ∈ L) :
    Read H P M d p.val q.val ↔
      ownerValue H P d p.property (f p.val.1 ⟨p.val.2,hp⟩) =
      ownerValue H P d q.property (f q.val.1 ⟨q.val.2,hq⟩) := by
  exact (read_iff H P M d (hf _ _ ⟨_,hp⟩ ⟨_,hq⟩)).trans
    (same_parent_iff H P d p.property q.property _ _)

/-- The exact projected age supplies genuine mixed-sort owner equivalences. -/
theorem read_equivalence (ha : ExactAge H P M) (d : CutIndex A) :
    Equivalence (fun p q : Part H P M d => Read H P M d p.val q.val) := by
  constructor
  · intro p
    obtain ⟨f,_,_,hf⟩ := lift_frame H P M ha [p.val]
    exact (read_frame_iff H P M d hf p p (by simp) (by simp)).mpr rfl
  · intro p q h
    obtain ⟨f,_,_,hf⟩ := lift_frame H P M ha [p.val,q.val]
    exact (read_frame_iff H P M d hf q p (by simp) (by simp)).mpr
      ((read_frame_iff H P M d hf p q (by simp) (by simp)).mp h).symm
  · intro p q r hp hq
    obtain ⟨f,_,_,hf⟩ := lift_frame H P M ha [p.val,q.val,r.val]
    exact (read_frame_iff H P M d hf p r (by simp) (by simp)).mpr
      (((read_frame_iff H P M d hf p q (by simp) (by simp)).mp hp).trans
        ((read_frame_iff H P M d hf q r (by simp) (by simp)).mp hq))

/-- All participating projected vertices, modulo their actual common-owner readout. -/
def ownerSetoid (ha : ExactAge H P M) (d : CutIndex A) : Setoid (Part H P M d) :=
  ⟨fun p q => Read H P M d p.val q.val,read_equivalence H P M ha d⟩

abbrev Owner (ha : ExactAge H P M) (d : CutIndex A) := Quotient (ownerSetoid H P M ha d)

def owner (ha : ExactAge H P M) (d : CutIndex A) (p : Part H P M d) : Owner H P M ha d :=
  Quotient.mk _ p

theorem owner_eq (ha : ExactAge H P M) (d : CutIndex A) (p q : Part H P M d) :
    owner H P M ha d p = owner H P M ha d q ↔ Read H P M d p.val q.val :=
  ⟨fun h => Quotient.exact h,fun h => @Quotient.sound _ (ownerSetoid H P M ha d) p q h⟩

/-- The actual projected group acts on each owner carrier. -/
def partAction (d : CutIndex A) : Action (Relabelling M.palette) (Part H P M d) where
  act a p := ⟨(realAction M.palette).act a p.val,p.property⟩
  one_act p := Subtype.ext ((realAction M.palette).one_act p.val)
  mul_act a b p := Subtype.ext ((realAction M.palette).mul_act a b p.val)

noncomputable def ownerAction (ha : ExactAge H P M) (d : CutIndex A) :
    Action (Relabelling M.palette) (Owner H P M ha d) where
  act a := Quotient.map ((partAction H P M d).act a) (fun p q h =>
    (read_move H P M d a p.val q.val).mpr h)
  one_act q := Quotient.inductionOn q (fun p => congrArg (owner H P M ha d) ((partAction H P M d).one_act p))
  mul_act a b q := Quotient.inductionOn q (fun p => congrArg (owner H P M ha d) ((partAction H P M d).mul_act a b p))

theorem owner_equivariant (ha : ExactAge H P M) (d : CutIndex A) :
    ∀ a p, owner H P M ha d ((partAction H P M d).act a p) =
      (ownerAction H P M ha d).act a (owner H P M ha d p) := fun _ _ => rfl


/-- The descended owner map from each participating copy is equivariant. -/
noncomputable def copyOwner (ha : ExactAge H P M) (d : CutIndex A) (c : Copy P)
    (hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1)) :
    Hom (sortAction M.palette c) (ownerAction H P M ha d) where
  toFun x := owner H P M ha d ⟨⟨c,x⟩,hc⟩
  equivariant _ _ := rfl

/-- The image of each nonempty participating copy is one actual orbit. -/
theorem copy_owner_transitive (ha : ExactAge H P M) (d : CutIndex A) (c : Copy P)
    (hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1))
    (homM : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette I)
    (x y : M.Point c) : ∃ a : Relabelling M.palette,
      (ownerAction H P M ha d).act a (copyOwner H P M ha d c hc x) = copyOwner H P M ha d c hc y := by
  obtain ⟨a,hr⟩ := sort_transitive (full_edge_transitive homM) c x y
  exact ⟨a,((copyOwner H P M ha d c hc).equivariant a x).symm.trans (congrArg (copyOwner H P M ha d c hc) hr)⟩

/-- Two participating copy images either coincide or are disjoint.
    No identification of copies is asserted just from the original maps. -/
theorem copy_images (ha : ExactAge H P M) (d : CutIndex A) (c e : Copy P)
    (hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1))
    (he : Nonempty (SafeParentChart.ParentMap d.invariant e.1))
    (homM : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette I)
    (x : M.Point c) (y : M.Point e)
    (hxy : copyOwner H P M ha d c hc x = copyOwner H P M ha d e he y) :
    Set.range (copyOwner H P M ha d c hc) = Set.range (copyOwner H P M ha d e he) := by
  ext q
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨a,hr⟩ := copy_owner_transitive H P M ha d c hc homM x z
    exact ⟨a.forward e y,by
      rw [show copyOwner H P M ha d e he (a.forward e y) =
        (ownerAction H P M ha d).act a (copyOwner H P M ha d e he y) from
        (copyOwner H P M ha d e he).equivariant a y,← hxy,hr]⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨a,hr⟩ := copy_owner_transitive H P M ha d e he homM y z
    exact ⟨a.forward c x,by
      rw [show copyOwner H P M ha d c hc (a.forward c x) =
        (ownerAction H P M ha d).act a (copyOwner H P M ha d c hc x) from
        (copyOwner H P M ha d c hc).equivariant a x,hxy,hr]⟩

/-- Owner participation is inherited by every ancestor. -/
def partAncestor {d e : CutIndex A} (k : CutIndex.Map d e) (p : Part H P M d) : Part H P M e :=
  ⟨p.val,⟨k.comp p.property.some⟩⟩

/-- Equality of an original coordinate implies equality of every ancestor,
    and this implication is retained on projected labels. -/
theorem read_ancestor {d e : CutIndex A} (k : CutIndex.Map d e)
    (p q : Part H P M d) (hr : Read H P M d p.val q.val) : Read H P M e p.val q.val := by
  obtain ⟨x,y,hxy,ht⟩ := hr
  have he := (same_parent_iff H P d p.property q.property x y).mp ht
  refine ⟨x,y,hxy,?_⟩
  let f : SafeParentChart.ParentMap e.invariant p.val.1.1 := k.comp p.property.some
  let g : SafeParentChart.ParentMap e.invariant q.val.1.1 := k.comp q.property.some
  have hf := SafeParentChart.chart_value e.invariant (full_edge_transitive hom)
    (StandardNonhard.obstructionFree nonhard hom) e.floor f x
  have hg := SafeParentChart.chart_value e.invariant (full_edge_transitive hom)
    (StandardNonhard.obstructionFree nonhard hom) e.floor g y
  exact ⟨f x,hf,hg.trans (congrArg some (congrArg k he).symm)⟩

/-- The genuine ancestor map on the projected owner actions. -/
noncomputable def ownerAncestor (ha : ExactAge H P M) {d e : CutIndex A} (k : CutIndex.Map d e) :
    Hom (ownerAction H P M ha d) (ownerAction H P M ha e) where
  toFun := Quotient.map (partAncestor H P M k) (fun p q h => read_ancestor H P M k p q h)
  equivariant _ q := Quotient.inductionOn q (fun _ => rfl)

theorem ownerAncestor_apply (ha : ExactAge H P M) {d e : CutIndex A} (k : CutIndex.Map d e)
    (p : Part H P M d) : ownerAncestor H P M ha k (owner H P M ha d p) =
      owner H P M ha e (partAncestor H P M k p) := rfl

/-- Ancestors compose on actual projected carriers, including when two
    copies share only some of the original coordinate kinds. -/
theorem ownerAncestor_comp (ha : ExactAge H P M) {d e f : CutIndex A}
    (k : CutIndex.Map d e) (l : CutIndex.Map e f) :
    (ownerAncestor H P M ha l).comp (ownerAncestor H P M ha k) = ownerAncestor H P M ha (l.comp k) := by
  apply Hom.ext
  intro q
  refine Quotient.inductionOn q ?_
  intro p
  rfl

/-- One owner readout from a real frame point is enough to fix the owner.
    This is the easy direction of unary algebraicity in the projection. -/
theorem owner_fixed_by_frame (ha : ExactAge H P M) (d : CutIndex A) (L : List (Sigma M.Point))
    (p q : Part H P M d) (hq : q.val ∈ L) (hr : Read H P M d p.val q.val) :
    ∀ a, ((realAction M.palette).fixing (fun z => z ∈ L)).mem a →
      (ownerAction H P M ha d).act a (owner H P M ha d p) = owner H P M ha d p := by
  intro a hf
  have he := (owner_eq H P M ha d p q).mpr hr
  rw [he,← owner_equivariant H P M ha d]
  exact congrArg (owner H P M ha d) (Subtype.ext (hf q.val hq))

end Model

section Edit
open HierarchicalProjectedAmalgamation
variable {W : S → Type v} {n : H.Rank → Nat} (lab : ∀ k, Sigma W → Fin (n k))

/-- Normalization preserves every common owner equality, even on a newly
    improved edge whose projected profile itself is allowed to change. -/
theorem edit_coordinate {w z : Assignment W X} (he : H.RankEdit lab w z)
    (d : CutIndex A) (i j : Sigma W)
    (f : SafeParentChart.ParentMap d.invariant i.1) (g : SafeParentChart.ParentMap d.invariant j.1) :
    f (w i.1 i.2) = g (w j.1 j.2) ↔ f (z i.1 i.2) = g (z j.1 j.2) := by
  rcases he i j with hf | ⟨k,hk,hz⟩
  · exact pairProject_coordinate H (pairProject_fine H (fun r => (lab r i).val) (fun r => (lab r j).val) hf) d f g
  · exact H.strict_coordinates hk.1 hz d f g

end Edit
section Replication
open HierarchicalProjectedAmalgamation HierarchicalCoherentAvoidance HierarchicalAncestorSchedule
open HierarchicalLevelPlacement HierarchicalBracketAvoidance
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)
variable (hroot : Finite H.RootType) (hproper : ∀ p, Finite (H.ProperType p))
variable {U V : Copy P → Type v} (hU : FiniteFamily U) (hV : FiniteFamily V)
variable (f : Lift (X := X) P U) (inc : ∀ c, V c → U c)
variable (hv : Valid H P f) (hm : Maximal H P f)
variable {K : Type v} [Finite K] (k₀ : K)

include hroot hproper hU hV hv hm in
/-- Replicate a normalized finite projected diagram over one shared base.
    A genuinely free original owner remains pairwise distinct between the
    replicas, including after global profile normalization. -/
theorem replicate_avoiding (d : CutIndex A) (c : Copy P)
    (hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1)) (u : U c)
    (hfree : Free (groupAssign P (fun e i => f e (inc e i))) d (ownerValue H P d hc (f c u))) :
    ∃ g : Assignment (fun e => K × U e) M.Point,
      (∀ k e t i j, M.colour e t (g e (k,i)) (g t (k,j)) =
        pairProject H (copyLabels P e) (copyLabels P t) (f e i) (f t j)) ∧
      (∀ k e i, g e (k,inc e i) = g e (k₀,inc e i)) ∧
      Function.Injective (fun k => copyOwner H P M ha d c hc (g c (k,u))) := by
  let W : K → S → Type v := fun _ => Grouped P U
  let I := Grouped P V
  let lab (r : H.Rank) (k : K) (i : Sigma (W k)) := groupLabel H P r i
  let idx (k : K) (s : S) (i : I s) : W k s := ⟨i.1,inc ⟨s,i.1⟩ i.2⟩
  let w (k : K) : Assignment (W k) X := groupAssign P f
  let base : Assignment I X := groupAssign P (fun e i => f e (inc e i))
  have hs : Shared base idx w := fun _ _ _ => rfl
  have hw (k : K) : H.EligibleDiagram (fun r => lab r k) (w k) := hv
  have hW (k : K) : FiniteFamily (W k) := grouped_finite P hU
  have hI : FiniteFamily I := grouped_finite P hV
  obtain ⟨a,ha',hu,hsep⟩ := place_shared H lab idx base w hI hW k₀
    (fun _ _ _ => rfl) hs hw hroot hproper
  let w' := moved a w
  let b := unionAssignment w'
  have hnorm (k : K) : Normalized H (fun r => lab r k) (w' k) :=
    move_normalized H (fun r => lab r k) (w k) (a k) hm
  obtain ⟨z,hz,hed,hn,hret⟩ := normalize_retains H (unionLabels lab) (finite_union hW) b hu
  let U' (e : Copy P) := K × U e
  let f' : Lift (X := X) P U' := fun e i => z e.1 ⟨i.1,⟨e.2,i.2⟩⟩
  let : Finite (Sigma U) := hU.to_finite
  let : Finite (Sigma U') := Finite.of_injective
    (fun i : Sigma U' => (i.2.1,(⟨i.1,i.2.2⟩ : Sigma U))) (by
      intro i j h
      exact congrArg (fun q : K × Sigma U => (⟨q.2.1,(q.1,q.2.2)⟩ : Sigma U')) h)
  have hg' : Valid H P f' ∧ Maximal H P f' := by
    apply (good_iff H P f').mpr
    intro e t i j
    let ii : Sigma (Union W) := ⟨e.1,⟨i.1,⟨e.2,i.2⟩⟩⟩
    let jj : Sigma (Union W) := ⟨t.1,⟨j.1,⟨t.2,j.2⟩⟩⟩
    exact ⟨hz ii jj,fun k => hn k (ii,jj)⟩
  obtain ⟨g,hg⟩ := realize_assignment H P M ha (FiniteFamily.of_finite (I := U')) f' hg'.1 hg'.2
  refine ⟨g,?_,?_,?_⟩
  · intro k e t i j
    let ed : ProfileNormalization.Edge (W k) := (⟨e.1,⟨e.2,i⟩⟩,⟨t.1,⟨t.2,j⟩⟩)
    have he := hret (sideEdge k ed) (fun r hr => hnorm k r ed hr)
    have he' := (move_match H (fun r => lab r k) (w k) (a k) ed).trans
      ((side_project H lab b k ed).trans (he.trans (side_project H lab z k ed).symm))
    rw [project_pair H,project_pair H] at he'
    exact (hg e t (k,i) (k,j)).trans he'.symm
  · intro k e i
    have hb : b e.1 ⟨k,⟨e.2,inc e i⟩⟩ = b e.1 ⟨k₀,⟨e.2,inc e i⟩⟩ := by
      change (a k).forward e.1 (f e (inc e i)) = (a k₀).forward e.1 (f e (inc e i))
      exact (ha' k e.1 ⟨e.2,i⟩).trans (ha' k₀ e.1 ⟨e.2,i⟩).symm
    have hz' := edit_preserves_eq H lab hed hb
    apply (M.identity_iff e _ _).mp
    exact (hg e e (k,inc e i) (k₀,inc e i)).trans
      ((pairProject_identity H _ _ _ _).mpr hz')
  · intro k l he
    by_contra hkl
    let i : Sigma (W k) := ⟨c.1,⟨c.2,u⟩⟩
    let j : Sigma (W l) := ⟨c.1,⟨c.2,u⟩⟩
    let F : SafeParentChart.ParentMap d.invariant c.1 := hc.some
    have hr : F (w' k c.1 i.2) = F (w' l c.1 j.2) := by
      apply (edit_coordinate H (unionLabels lab) hed d (⟨c.1,⟨k,i.2⟩⟩) (⟨c.1,⟨l,j.2⟩⟩) F F).mpr
      have hs' := (owner_eq H P M ha d ⟨⟨c,g c (k,u)⟩,hc⟩ ⟨⟨c,g c (l,u)⟩,hc⟩).mp he
      have ht := (read_iff H P M d (hg c c (k,u) (l,u)).symm).mp hs'
      exact (same_parent_iff H P d hc hc (f' c (k,u)) (f' c (l,u))).mp ht
    have hfr : Free base d (F (w' k c.1 i.2)) := by
      change Free base d (F ((a k).forward c.1 (f c u)))
      rw [show F ((a k).forward c.1 (f c u)) = d.action.act (a k) (F (f c u)) from F.equivariant (a k) (f c u)]
      exact (free_move_iff base d (a k) (ha' k) _).mpr hfree
    exact hsep d k l hkl i j (F (w' k c.1 i.2))
      (owner_value H P d hc _) ((owner_value H P d hc _).trans (congrArg some hr.symm)) hfr

end Replication

section Algebraicity
open HierarchicalCoherentAvoidance HierarchicalBracketAvoidance HierarchicalBottomAlgebraicity
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)
variable (hroot : Finite H.RootType) (hproper : ∀ p, Finite (H.ProperType p))
variable (homM : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette I)

include hroot hproper homM in
/-- For infinite original owner kinds, algebraicity over an actual finite
    projected real frame is exactly a retained unary coordinate readout. -/
theorem real_frame_iff (d : CutIndex A) (hd : Infinite d.Point) (L : List (Sigma M.Point))
    (p : Part H P M d) :
    Finite ((ownerAction H P M ha d).Orbit ((realAction M.palette).fixing (fun z => z ∈ L))
      (owner H P M ha d p)) ↔
    ∃ q : Part H P M d, q.val ∈ L ∧ Read H P M d p.val q.val := by
  classical
  constructor
  · intro alg
    by_contra hnone
    let U := Frame H P M (p.val :: L)
    let V := Frame H P M L
    let inc (c : Copy P) (i : V c) : U c := ⟨i.val,List.mem_cons_of_mem _ i.property⟩
    let c := p.val.1
    let u : U c := ⟨p.val.2,by change p.val ∈ p.val :: L; simp⟩
    obtain ⟨f,hv,hm,hf⟩ := lift_frame H P M ha (p.val :: L)
    let base := groupAssign P (fun e i => f e (inc e i))
    let y := ownerValue H P d p.property (f c u)
    have hfree : Free base d y := by
      apply not_finite_iff_infinite.mp
      intro hfin
      let : Finite (Sigma (Grouped P V)) := (grouped_finite P (frame_finite H P M L)).to_finite
      obtain ⟨j,F,hF⟩ := (owner_frame_iff hom normal nonhard (baseFrame (A := A) base) d hd y).mp hfin
      obtain ⟨s,⟨b,i⟩⟩ := j
      let e : Copy P := ⟨s,b⟩
      let G : SafeParentChart.ParentMap d.invariant e.1 :=
        F.comp (TopCuts.toCut (FramePoint.equalityCut (X := X) s) (FramePoint.equality_inv (A := A) s))
      have hG : G (f e (inc e i)) = y := hF
      let q : Part H P M d := ⟨⟨e,i.val⟩,⟨G⟩⟩
      apply hnone
      refine ⟨q,i.property,?_⟩
      have hread := read_iff H P M d (p := p.val) (q := q.val) (hf c e u (inc e i))
      exact hread.mpr ⟨y,owner_value H P d p.property (f c u),
        (SafeParentChart.chart_value d.invariant (full_edge_transitive hom)
          (StandardNonhard.obstructionFree nonhard hom) d.floor G (f e (inc e i))).trans (congrArg some hG)⟩
    let T := ownerAction H P M ha d
    let fix := (realAction M.palette).fixing (fun z => z ∈ L)
    let O := T.Orbit fix (owner H P M ha d p)
    let : Finite O := alg
    let : Fintype O := Fintype.ofFinite _
    let K := ULift.{v} (Fin (Fintype.card O + 1))
    let k₀ : K := ⟨0⟩
    obtain ⟨g,hg,hbase,hinj⟩ := replicate_avoiding H P M ha hroot hproper
      (frame_finite H P M (p.val :: L)) (frame_finite H P M L) f inc hv hm k₀ d c p.property u hfree
    have halign (k : K) : ∃ a : Relabelling M.palette, ∀ e i, a.forward e i.val = g e (k,i) := by
      apply align_repeated (fun e (i : U e) => i.val) (fun e i => g e (k,i))
        (frame_finite H P M (p.val :: L)) homM
      rintro ⟨⟨e,i⟩,⟨t,j⟩⟩
      exact (hf e t i j).symm.trans (hg k e t i j).symm
    choose a hs using halign
    let b (k : K) := (a k₀)⁻¹ * a k
    have hb (k : K) : fix.mem (b k) := by
      rintro ⟨e,i⟩ hi
      let j : V e := ⟨i,hi⟩
      change (realAction M.palette).act ((a k₀)⁻¹ * a k) ⟨e,i⟩ = ⟨e,i⟩
      rw [(realAction M.palette).mul_act]
      have he : (realAction M.palette).act (a k) ⟨e,i⟩ = (realAction M.palette).act (a k₀) ⟨e,i⟩ := by
        apply congrArg (Sigma.mk e)
        exact (hs k e (inc e j)).trans ((hbase k e j).trans (hs k₀ e (inc e j)).symm)
      rw [he,(realAction M.palette).inv_act]
    have hact (k : K) : T.act (b k) (owner H P M ha d p) =
        T.act (a k₀)⁻¹ (copyOwner H P M ha d c p.property (g c (k,u))) := by
      rw [show b k = (a k₀)⁻¹ * a k from rfl,T.mul_act]
      apply congrArg (T.act (a k₀)⁻¹)
      change T.act (a k) (copyOwner H P M ha d c p.property p.val.2) = _
      rw [← (copyOwner H P M ha d c p.property).equivariant,show (sortAction M.palette c).act (a k) p.val.2 = g c (k,u) from hs k c u]
    let emb (k : K) : O := ⟨T.act (b k) (owner H P M ha d p),b k,hb k,rfl⟩
    have hin : Function.Injective emb := by
      intro k l he
      have he' := congrArg Subtype.val he
      change T.act (b k) (owner H P M ha d p) = T.act (b l) (owner H P M ha d p) at he'
      rw [hact,hact] at he'
      exact hinj (T.act_injective (a k₀)⁻¹ he')
    have le := Fintype.card_le_of_injective emb hin
    have : Fintype.card K = Fintype.card O + 1 := by simp [K]
    omega
  · rintro ⟨q,hq,hr⟩
    let T := ownerAction H P M ha d
    let O := T.Orbit ((realAction M.palette).fixing (fun z => z ∈ L)) (owner H P M ha d p)
    have hconst (o : O) : o.val = owner H P M ha d p := by
      obtain ⟨a,hfix,he⟩ := o.property
      exact he.symm.trans (owner_fixed_by_frame H P M ha d L p q hq hr a hfix)
    exact Finite.of_injective (fun _ : O => ()) (fun x z _ => Subtype.ext ((hconst x).trans (hconst z).symm))

end Algebraicity

end NspFormalization.ProjectedOwnerReadout
