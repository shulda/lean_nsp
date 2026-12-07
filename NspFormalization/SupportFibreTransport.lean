import NspFormalization.SimultaneousBooleanTerms
import NspFormalization.RelativeSupportOrbits

namespace NspFormalization.SupportFibreTransport
noncomputable section
open BinaryExtraction CutGeometry BooleanTerms SupportBooleanCode SimultaneousBooleanTerms
open Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {p : Word A} (C D : Support p)

/-- An actual relabelling takes an equivalence class to the class of its
    moved representative. The target representative need not be that point. -/
theorem cut_move_iff {s : S} (E : Setoid (X s))
    (hE : ColourInvariant (A.colour s s) E) (a : Relabelling A)
    {x y : X s} (h : E.r y (a.forward s x)) (z : X s) :
    E.r x z ↔ E.r y (a.forward s z) := by
  have he := hE (a.forward s x) (a.forward s z) x z (a.preserves s s x z)
  exact ⟨fun hz => E.iseqv.trans h (he.mpr hz),
    fun hz => he.mp (E.iseqv.trans (E.iseqv.symm h) hz)⟩

/-- The two supports use the same cuts. Only their actual representatives
    change; bit preservation is inherited from the real relabelling. -/
theorem domain_move_iff (a : Relabelling A)
    (hl : C.left = D.left) (hr : C.right = D.right)
    (ha : D.domain (mapEdge a C.anchor)) (e : Edge X p.s p.t) :
    C.domain e ↔ D.domain (mapEdge a e) := by
  have hL : C.left.r C.anchor.1 e.1 ↔ D.left.r D.anchor.1 (a.forward p.s e.1) := by
    rw [hl]
    exact cut_move_iff D.left D.left_invariant a ha.1 e.1
  have hR : C.right.r C.anchor.2 e.2 ↔ D.right.r D.anchor.2 (a.forward p.t e.2) := by
    rw [hr]
    exact cut_move_iff D.right D.right_invariant a ha.2.1 e.2
  unfold Support.domain
  rw [colour_mapEdge]
  exact and_congr hL (and_congr hR Iff.rfl)

/-- Exact transport of actual Boolean code domains and bits, with no
    requirement that the automorphism be an involution. -/
theorem code_transport (hC : C.Both) (hD : D.Both) (a : Relabelling A)
    (hl : C.left = D.left) (hr : C.right = D.right)
    (ha : D.domain (mapEdge a C.anchor)) : CodeTransport a (C.code hC) (D.code hD) := by
  constructor
  · intro t
    change C.domain (Support.read t) ↔ D.domain (Support.read (moveTuple a t))
    rw [show Support.read (moveTuple a t) = mapEdge a (Support.read t) from rfl]
    exact domain_move_iff C D a hl hr ha _
  · intro t _
    change Support.bit (p := p) (mapEdge a (Support.read t)) = Support.bit (Support.read t)
    classical
    simp only [Support.bit,colour_mapEdge]

/-- Inducing an operation on a nonempty actual code fixes its two cut
    values even though it need not fix their real representatives. -/
theorem fixes_of_induces (hC : C.Both) {n : Nat} {f : Operation X n} {b : Op (Fin n)}
    (hf : ListPreserving A f) (hi : Induces (C.code hC) f b) : C.Fixes f := by
  obtain ⟨e,he,_⟩ := hC false
  let t := pairAssignment.{0,v,v} e
  have ht : (C.code hC).domain t := by
    change C.domain (Support.read t)
    rw [Support.read_write]
    exact he
  have ho : C.domain (Support.out f (fun _ => e)) := by
    have h := (hi (fun _ => t) (fun _ => ht)).1
    change C.domain (Support.read (evaluate (columns (fun _ => t)) f)) at h
    simpa only [Support.read_evaluate,Support.read_write,t] using h
  obtain ⟨i,hL⟩ := hf (⟨p.s,diagonal C.anchor.1⟩,⟨p.s,diagonal e.1⟩)
  obtain ⟨j,hR⟩ := hf (⟨p.t,diagonal C.anchor.2⟩,⟨p.t,diagonal e.2⟩)
  have hl : C.left.r (f p.s (diagonal C.anchor.1)) (f p.s (diagonal e.1)) :=
    (C.left_invariant _ _ _ _ hL).mpr he.1
  have hr : C.right.r (f p.t (diagonal C.anchor.2)) (f p.t (diagonal e.2)) :=
    (C.right_invariant _ _ _ _ hR).mpr he.2.1
  exact ⟨C.left.iseqv.trans ho.1 (C.left.iseqv.symm hl),
    C.right.iseqv.trans ho.2.1 (C.right.iseqv.symm hr)⟩

variable [Countable S] [∀ s, Countable (X s)] [Finite S] [DecidableEq S]
variable [∀ s t, Finite (A.Colour s t)]

/-- Pin both actual anchors when extracting the initial nonprojection.
    Then use the already checked joint term construction, which preserves
    the two code domains rather than unnecessarily pinning real points. -/
theorem simultaneous (hC : C.Both) (hD : D.Both) (a : Relabelling A)
    (hCD : CodeTransport a (C.code hC) (D.code hD))
    (hDC : CodeTransport a (D.code hD) (C.code hC))
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (uC : ∀ n (f : Operation X n), ListPreserving A f → C.Uniform f)
    (uD : ∀ n (f : Operation X n), ListPreserving A f → D.Uniform f) :
    ∃ (f : Operation X 3) (b : Op (Fin 3)), ListPreserving A f ∧
      Induces (C.code hC) f b ∧ Induces (D.code hD) f b ∧
      Idempotent b ∧ Cyclic b ∧ C.Fixes f ∧ D.Fixes f := by
  let g := pairAssignment.{0,v,v} D.anchor
  have hJ : FiniteFamily (PairSlots.{0,v} p.s p.t) := pairSlots_finite p.s p.t
  obtain ⟨n,F,_,hp,hF,hn⟩ := C.nonprojection hC g hJ hh hno (fun k _ f _ hf => uC k f hf)
  have hc : C.Fixes F := C.fixes_of_pins g hp
  have hd : D.Fixes F := by
    have hl := hp p.s (.inl ⟨.inl ⟨rfl⟩⟩)
    have hr := hp p.t (.inl ⟨.inr ⟨rfl⟩⟩)
    change F p.s (diagonal D.anchor.1) = D.anchor.1 at hl
    change F p.t (diagonal D.anchor.2) = D.anchor.2 at hr
    exact ⟨hl.symm ▸ D.left.iseqv.refl _, hr.symm ▸ D.right.iseqv.refl _⟩
  obtain ⟨f,b,hf,hc',hd',hi,hcy⟩ := common_cyclic_list (C.code hC) (D.code hD) a hCD hDC
    hF (C.rule_induces hC hF hc (uC n F hF)) (D.rule_induces hD hF hd (uD n F hF))
    (C.rule_idempotent hC hF) (D.rule_idempotent hD hF) hn
  exact ⟨f,b,hf,hc',hd',hi,hcy,fixes_of_induces C hC hf hc',fixes_of_induces D hD hf hd'⟩

end
end NspFormalization.SupportFibreTransport

namespace NspFormalization.SupportFibreTransport
noncomputable section
open BinaryExtraction CutGeometry CoordinateCharts RelativeOperations
universe u v w y
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {α : Type y} {B : Palette Unit (fun _ => α)} {s : S}
variable (Q : Coordinate A s B) (E : Setoid α) (o : α)

/-- Fixing the parent class on the diagonal suffices for an actual
    ambient operation to preserve that entire owner class. -/
theorem weak_class_closed {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (hE : ColourInvariant (B.colour () ()) E)
    (hdiag : E.r o (Q.induced f () (fun _ => o))) (xs : Fin n → CutClass E o) :
    E.r o (Q.induced f () (fun i => (xs i).val)) :=
  E.iseqv.trans hdiag (Coordinate.preserves_cut E hE (Q.induced_preserves hf) (fun _ => o)
    (fun i => (xs i).val) (fun i => (xs i).property))

/-- No pin on a real representative is needed to restrict a real
    operation which fixes the parent class. -/
def weakClassInduced {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (hE : ColourInvariant (B.colour () ()) E)
    (hdiag : E.r o (Q.induced f () (fun _ => o))) : Operation (fun _ : Unit => CutClass E o) n :=
  fun _ xs => ⟨Q.induced f () (fun i => (xs i).val),weak_class_closed Q E o hf hE hdiag xs⟩

theorem weak_class_agrees {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (hE : ColourInvariant (B.colour () ()) E)
    (hdiag : E.r o (Q.induced f () (fun _ => o))) :
    ∀ q, (Q.classChart E o).Agrees q f (weakClassInduced Q E o hf hE hdiag) := by
  rintro ⟨t,x⟩; cases t
  have he := Q.induced_eq hf (fun i => (x i).val)
  have hd := weak_class_closed Q E o hf hE hdiag (fun i => ⟨Q.value (x i).val,(x i).property⟩)
  change E.r o (Q.induced f () (fun i => Q.value (x i).val)) at hd
  rw [he] at hd
  exact ⟨hd,Subtype.ext he.symm⟩

theorem weak_class_local {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (hE : ColourInvariant (B.colour () ()) E)
    (hdiag : E.r o (Q.induced f () (fun _ => o))) :
    (Q.classChart E o).Local (unrestrictedClone A) (weakClassInduced Q E o hf hE hdiag) :=
  (Q.classChart E o).local_of_global (unrestrictedClone A) hf (weak_class_agrees Q E o hf hE hdiag)

/-- A diagonal test at any representative in the class is sufficient,
    not necessarily the particular representative used to define it. -/
theorem weak_diag_of_point {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (hE : ColourInvariant (B.colour () ()) E) (x : X s)
    (hx : E.r o (Q.value x)) (h : E.r (Q.value x) (Q.value (f s (diagonal x)))) :
    E.r o (Q.induced f () (fun _ => o)) := by
  have he := Coordinate.preserves_cut E hE (Q.induced_preserves hf) (fun _ => o) (fun _ => Q.value x) (fun _ => hx)
  rw [Q.induced_eq hf (fun _ => x)] at he
  exact E.iseqv.trans hx (E.iseqv.trans h (E.iseqv.symm he))

end
end NspFormalization.SupportFibreTransport

namespace NspFormalization.SupportFibreTransport
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerRootedSlices OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open RelativeSupportPattern RelativeSupportAssembly NativeBottomFamily RelativeBottomSites RelativeLowerSlices
open RelativePatternPackaging RelativeSupportOrbits RelativeKernelGlobalization
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (D : ∀ t, Data A t) (p : ExternalPair (D s)) (hi : Infinite (X s))
variable [∀ t r, Finite (A.Colour t r)]
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
variable (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) (href : Refines (D s).cut E)
variable (r : ParentRead D hi ht hf E hE href) (L : Pattern (D s) hi)
local notation "OD" => OwnerDomain (D s) p
local notation "par" => parentValue D p hi ht hf E hE href r
local notation "pts" => supportPoint D p hi ht hf
local notation "ACT" => RelativeKernelGlobalization.globalAction (Data.coord (D s)) (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
local notation "W" => OwnerSiteCoarsening.action ht hf

/-- If the reversed ordered tuple is realized in the same parent and
    belongs to the common orbit, an actual relabelling exchanges the two
    ordered support tuples. It need not exchange the real representatives
    or square to the identity on the ambient structure. -/
theorem reverse_swap (x y : OD) (hp : par x = par y)
    (hrev : ∀ i, pts L x i = pts L y (reverseIndex i))
    (horb : OrderedOrbit D p hi ht hf E hE href r L x y) :
    ∃ g : Relabelling A,
      par ((ACT).act g x) = par y ∧ par ((ACT).act g y) = par x ∧
      Agrees L p ((ACT).act g x) y ∧ Agrees L p ((ACT).act g y) x := by
  obtain ⟨g,hg,hpts⟩ := horb
  refine ⟨g,?_,?_,?_,?_⟩
  · rw [parentValue_move]
    exact hg
  · rw [parentValue_move,← hp,hg,hp]
  · apply (agrees_iff_points D p hi ht hf L ((ACT).act g x) y).mpr
    intro i
    rw [supportPoint_move]
    exact hpts i
  · apply (agrees_iff_points D p hi ht hf L ((ACT).act g y) x).mpr
    intro i
    rw [supportPoint_move]
    have he := hrev (reverseIndex i)
    rw [reverseIndex_involutive] at he
    rw [← he,hpts,hrev]

end
end NspFormalization.SupportFibreTransport
