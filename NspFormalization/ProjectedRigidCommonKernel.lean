import NspFormalization.ProjectedRigidActualTransport
import NspFormalization.TransportSupportCancellation

set_option maxHeartbeats 2000000

namespace NspFormalization.ProjectedRigidCommonKernel
noncomputable section

open AgeExtensionSchedule BinaryExtraction FinitaryImplications FinitarySiteTransport
open RelativeOperations RelativeNativeTransport TransportSupportCancellation
open ActualCutForest Cslib.Complexity HierarchicalCopiedAge HierarchicalRankCoverage
open ProjectedSupportComparisonWitness ProjectedSupportDescent ProjectedOwnerOnlySupport
open ProjectedOwnerReadout
open ProjectedBottomSites ProjectedOrderedOwnerSupport ProjectedRigidActualOrdered
open ProjectedRigidActualTransport NativeSiteRecurrence SiteCyclicDiagram
open SafeBandProjectedAge (Scheme Copy copyLanguage)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable {n : (allHierarchy hom normal nonhard).Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable (ha : ExactAge (allHierarchy hom normal nonhard) P M)
local notation "H" => allHierarchy hom normal nonhard
local notation "K" => unrestrictedClone M.palette

section Values
variable (G : HierarchicalProjectionReadout.Hierarchy hom normal nonhard)
variable {nG : G.Rank → Nat} (Q : Scheme S nG)
variable (N : Model.{0,v,0} (copyLanguage Q A)) (hN : ExactAge G Q N)
variable {c : Copy Q} (r : Slot G Q c)

/-- Use the realized image of the read, whose elements have representatives
    in the copied sort that supplies this slot. -/
private abbrev Image := Set.range (value G Q N hN r)

private def image (x : N.Point c) : Image G Q N hN r := ⟨value G Q N hN r x,⟨x,rfl⟩⟩

private theorem image_eq (x y : N.Point c) :
    image G Q N hN r x = image G Q N hN r y ↔ agrees G Q N hN r x y :=
  ⟨fun h => (value_eq G Q N hN r x y).mp (congrArg Subtype.val h),
    fun h => Subtype.ext ((value_eq G Q N hN r x y).mpr h)⟩

private def imageRep (a : Image G Q N hN r) : N.Point c :=
  Classical.choose a.property

private theorem imageRep_value (a : Image G Q N hN r) :
    value G Q N hN r (imageRep G Q N hN r a) = a.val := Classical.choose_spec a.property

variable (f : Operation N.Point 2)

private def imageCombine (xy : Image G Q N hN r × Image G Q N hN r) : Image G Q N hN r :=
  image G Q N hN r (f c (two (imageRep G Q N hN r xy.1) (imageRep G Q N hN r xy.2)))

private theorem imageCombine_read (hf : ListPreserving N.palette f) (x y : N.Point c) :
    image G Q N hN r (f c (two x y)) =
      imageCombine G Q N hN r f (image G Q N hN r x,image G Q N hN r y) := by
  apply Subtype.ext
  exact (value_combine_eq G Q N hN f hf r _ _ _ _
    (imageRep_value G Q N hN r (image G Q N hN r x))
    (imageRep_value G Q N hN r (image G Q N hN r y))).symm

private theorem imageCombine_injective (hr : r ≠ .real) (hi : OwnerInjective G Q N hN f) :
    Function.Injective (imageCombine G Q N hN r f) := by
  have cancel (x y u w : N.Point c)
      (he : value G Q N hN r (f c (two x y)) = value G Q N hN r (f c (two u w))) :
      value G Q N hN r x = value G Q N hN r u ∧
        value G Q N hN r y = value G Q N hN r w := by
    cases r with
    | omitted => exact ⟨rfl,rfl⟩
    | real => exact (hr rfl).elim
    | owner d hd => exact hi d c hd x y u w he
  intro xy uw h
  have he := cancel _ _ _ _ (congrArg Subtype.val h)
  exact Prod.ext (Subtype.ext ((imageRep_value G Q N hN r xy.1).symm.trans
    (he.1.trans (imageRep_value G Q N hN r uw.1))))
    (Subtype.ext ((imageRep_value G Q N hN r xy.2).symm.trans
      (he.2.trans (imageRep_value G Q N hN r uw.2))))

end Values

section Kernel
variable [∀ c, Countable (M.Point c)]
variable (homM : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette I)
variable (p : Word M.palette) (hp : Nonempty (Test p))
variable (hn : ¬ CyclicTable K p)
local notation "σ" => roles H P p.s p.t
local notation "site" => asSite P M p

include ha homM in
/-- The common owner-injective operation can be oriented to retain the first
    state of a rigid word, while keeping all of its owner injections. -/
theorem first_owner_injection (hp : Nonempty (Test p)) (hn : ¬ CyclicTable K p) :
    ∃ (f : Operation M.Point 2) (hf : ListPreserving M.palette f),
      FirstChoice K p f hf ∧ OwnerInjective H P M ha f := by
  obtain ⟨f,hf,hcan,hi⟩ := ProjectedVisibleAncestorPair.common_injection P M ha homM
  obtain ⟨a,ha'⟩ := canonical_choices p hf hcan hp
  obtain ⟨b,hb⟩ := canonical_choices (opposite p) hf hcan (opposite_actual hp)
  rcases choice_table K p f hf a b ha' hb with h | h | h
  · exact ⟨f,hf,h,hi⟩
  · refine ⟨swapped f,swapped_preserves_list hf,?_,?_⟩
    · intro x y
      exact (InactiveNativeTransport.swapped_state p f hf x y).trans (h y x)
    · intro d c hc x y u w he
      have he' : copyOwner H P M ha d c hc (f c (two y x)) =
          copyOwner H P M ha d c hc (f c (two w u)) := by
        simpa only [swapped,swapTuple,two_zero,two_one] using he
      have h' := hi d c hc y x w u he'
      exact ⟨h'.2,h'.1⟩
  · exact (hn (cyclic_of_mixed K p h)).elim

/-- The same owner read describes the largest kernel on both state fibres. -/
def CommonKernel (r : Reads H P σ) : Prop :=
  ∀ x y : Domain p, (kernel K p).r x y ↔
    state x = state y ∧ same H P M ha r (site x.val) (site y.val)

omit [∀ c, Countable (M.Point c)] in
private theorem combine_read (f : Operation M.Point 2) (hf : ListPreserving M.palette f)
    (a x : Domain p) (j : Bool) :
    site (combine K p f hf a x).val j = f (σ j) (two (site a.val j) (site x.val j)) := by
  cases j <;> apply congrArg (f _) <;> funext i <;>
    rcases fin2_cases i with rfl | rfl <;> rfl

include ha homM in
theorem common_of_state_reads (hp : Nonempty (Test p)) (hn : ¬ CyclicTable K p) (r : Bool → Reads H P σ) (hr : ∀ b j, r b j ≠ .real)
    (hstate : ∀ b (x y : Domain p), state x = b → state y = b →
      ((kernel K p).r x y ↔ same H P M ha (r b) (site x.val) (site y.val))) :
    ∀ b, CommonKernel P M ha p (r b) := by
  obtain ⟨f,hf,hfirst,hi⟩ := first_owner_injection P M ha homM p hp hn
  obtain ⟨t⟩ := hp
  let C (i : Bool × Bool) := Image H P M ha (r i.1 i.2)
  let read (i : Bool × Bool) (x : Domain p) : C i := image H P M ha (r i.1 i.2) (site x.val i.2)
  have hread (b : Bool) (x y : Domain p) :
      KernelOn read (fun i => i.1 = b) x y ↔ same H P M ha (r b) (site x.val) (site y.val) := by
    constructor
    · intro h j
      exact (image_eq H P M ha _ _ _).mp (h (b,j) rfl)
    · rintro h ⟨a,j⟩ (rfl : a = b)
      exact (image_eq H P M ha _ _ _).mpr (h j)
  let pad : Padding (state (p := p)) (kernel K p) read (fun b i => i.1 = b) := {
    combine := combine K p f hf
    coord := fun i => imageCombine H P M ha (r i.1 i.2) f
    injective := fun i => imageCombine_injective H P M ha _ f (hr i.1 i.2) hi
    first_state := hfirst
    reads := by
      intro i a x
      change image H P M ha (r i.1 i.2) (site (combine K p f hf a x).val i.2) = _
      rw [combine_read]
      exact imageCombine_read H P M ha (r i.1 i.2) f hf _ _
    preserved := by
      intro a b x y hab hxy
      apply TransportQuotient.largest_preserved (ops := FinitarySiteTransport.ops K p)
        2 (FinitarySiteTransport.op K p f hf) ⟨f,hf,rfl⟩ (two a x) (two b y)
      intro i
      rcases fin2_cases i with rfl | rfl
      · exact hab
      · rw [two_one,two_one]
        exact hxy
    kernel := fun b x y hx hy => (hstate b x y hx hy).trans (hread b x y).symm
    onto := by
      intro b
      cases b
      · exact ⟨⟨t.first,Or.inl t.first_colour⟩,(state_false _).mpr t.first_colour⟩
      · exact ⟨⟨t.second,Or.inr t.second_colour⟩,(state_true _).mpr t.second_colour⟩ }
  intro b x y
  have hsame (a z : Domain p) (h : (kernel K p).r a z) :=
    (TransportQuotient.largest_eligible (act := FinitarySiteTransport.act K p)
      (ops := FinitarySiteTransport.ops K p) (s := state)).same_state a z h
  exact (common_kernel pad hsame b x y).trans
    (and_congr_right (fun _ => hread b x y))

/-- Irredundancy of the literal generators at a point of the actual word. -/
def IrredundantAt (r : Reads H P σ) (x : Domain p) : Prop :=
  Irredundant H P M ha (fun _ : Unit => site x.val) () r ⟨site x.val,fun _ _ => rfl⟩

omit [∀ c, Countable (M.Point c)] in
private def onOrbit (a x : Domain p) (h : state x = state a) : FixedSite M.palette (site a.val) :=
  ⟨site x.val,same_record P M p x.val a.val ((state_eq _ _).mp h)⟩

include ha homM in
/-- Each original state supplies an owner read describing the largest kernel
    on the whole domain. Its generators are irredundant on the supplying state. -/
theorem actual_common (hp : Nonempty (Test p))
    (hs : Infinite (X p.s.1)) (ht : Infinite (X p.t.1)) (hn : ¬ CyclicTable K p)
    (hne : p.s ≠ p.t)
    (hv : (∃ a : A.Colour p.s.1 p.t.1, p.first = Sum.inl a) ∧
      (∃ b : A.Colour p.s.1 p.t.1, p.second = Sum.inl b)) :
    ∃ r : Bool → Reads H P σ, (∀ b j, r b j ≠ .real) ∧
      (∀ b, CommonKernel P M ha p (r b)) ∧ ∀ x : Domain p, IrredundantAt P M ha p (r (state x)) x := by
  classical
  obtain ⟨t⟩ := hp
  let a (b : Bool) : Domain p :=
    if b then ⟨t.second,Or.inr t.second_colour⟩ else ⟨t.first,Or.inl t.first_colour⟩
  have haState (b : Bool) : state (a b) = b := by
    cases b
    · exact (state_false _).mpr t.first_colour
    · exact (state_true _).mpr t.second_colour
  have fibre (b : Bool) : ∃ r : Reads H P σ, (∀ j, r j ≠ .real) ∧
      (∀ x : Domain p, state x = b → IrredundantAt P M ha p r x) ∧
      ∀ x y : Domain p, state x = b → state y = b →
        ((kernel K p).r x y ↔ same H P M ha r (site x.val) (site y.val)) := by
    have hsite : Read M.palette (site (a b).val) (site (a b).val) false true = p.first ∨
        Read M.palette (site (a b).val) (site (a b).val) false true = p.second := (a b).property
    obtain ⟨r,hr,hred,hker⟩ := actual_ordered_kernel P M ha homM p ⟨t⟩ hs ht hn
      (site (a b).val) hsite hne hv
    let atOrbit (x : Domain p) (hx : state x = b) : FixedSite M.palette (site (a b).val) :=
      onOrbit P M p (a b) x (hx.trans (haState b).symm)
    have ret (x : Domain p) (hx : state x = b) :
        toDomain P M p (site (a b).val) hsite (atOrbit x hx) = x := Subtype.ext rfl
    refine ⟨r,hr,fun x hx => hred (atOrbit x hx),?_⟩
    intro x y hx hy
    have h := hker (atOrbit x hx) (atOrbit y hy)
    rwa [ret,ret] at h
  choose r hr hred hker using fibre
  refine ⟨r,hr,common_of_state_reads P M ha homM p ⟨t⟩ hn r hr hker,?_⟩
  intro x
  exact hred (state x) x rfl

end Kernel
end
end NspFormalization.ProjectedRigidCommonKernel
