import NspFormalization.InactiveSupportReadout
import NspFormalization.SupportBooleanCode
import NspFormalization.RelativeSupportOrbits

namespace NspFormalization.InactiveOrbitCode
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open InactiveSupportReadout RelativeSupportOrbits CanonicalCutOperations TransportQuotient
open BooleanTerms Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {p : Word A} {Q : Projection p} {D : Cuts Q}
variable (L : Pattern Q D)
local notation "K" => unrestrictedClone A
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
local notation "W" => OwnerSiteCoarsening.action ht hf
local notation "pts" => supportPoint L ht hf

/-- The actual ordered support tuple, under the original real group. -/
def Ordered (x y : Q.Sites) : Prop := ∃ g : Relabelling A,
    ∀ i, (W).act g (pts x i) = pts y i

def Reversed (x y : Q.Sites) : Prop := L.size = 2 ∧ ∃ g : Relabelling A,
    ∀ i, (W).act g (pts x i) = pts y (reverseIndex i)

theorem same_state (x y : Q.Sites) (he : Q.siteState K x = Q.siteState K y) :
    Ordered L ht hf x y := by
  obtain ⟨g,hg⟩ := fibre_transitive Q ht (Q.siteState K x) ⟨x,rfl⟩ ⟨y,he.symm⟩
  have he' : move Q g x = y := congrArg Subtype.val hg
  exact ⟨g,fun i => (supportPoint_move L ht hf g x i).symm.trans (congrArg (fun z => pts z i) he')⟩

theorem ordered_symm (x y : Q.Sites) (h : Ordered L ht hf x y) : Ordered L ht hf y x := by
  obtain ⟨g,hs⟩ := h
  exact ⟨g⁻¹,fun i => by rw [← hs i,(W).inv_act]⟩

theorem ordered_trans (x y z : Q.Sites) (h : Ordered L ht hf x y)
    (k : Ordered L ht hf y z) : Ordered L ht hf x z := by
  obtain ⟨g,hs⟩ := h
  obtain ⟨f,ks⟩ := k
  exact ⟨f*g,fun i => by rw [(W).mul_act,hs i,ks i]⟩

theorem reversed_transport (x y u v : Q.Sites) (h : Reversed L ht hf x y)
    (a : Ordered L ht hf u x) (b : Ordered L ht hf y v) : Reversed L ht hf u v := by
  obtain ⟨hn,g,hs⟩ := h
  obtain ⟨f,fs⟩ := a
  obtain ⟨k,ks⟩ := b
  exact ⟨hn,k*(g*f),fun i => by rw [(W).mul_act,(W).mul_act,fs i,hs i,ks]⟩

theorem reversed_symm (x y : Q.Sites) (h : Reversed L ht hf x y) : Reversed L ht hf y x := by
  obtain ⟨hn,g,hs⟩ := h
  refine ⟨hn,g⁻¹,?_⟩
  intro i
  have he := hs (reverseIndex i)
  rw [reverseIndex_involutive] at he
  rw [← he,(W).inv_act]

/-- The permutation can exchange only identical canonical coordinate types. -/
theorem reversed_kind (x y : Q.Sites) (h : Reversed L ht hf x y) (i : Fin L.size) :
    (L.read i).kind = (L.read (reverseIndex i)).kind := by
  obtain ⟨_,g,hs⟩ := h
  have he := hs i
  change Point.value ⟨(L.read i).kind,((pick (L.read i).kind.val).action).act g ((L.read i).read x)⟩ =
    Point.value ⟨(L.read (reverseIndex i)).kind,(L.read (reverseIndex i)).read y⟩ at he
  exact congrArg Sigma.fst (Point.value.inj he)

theorem ordered_realizes (x y : Q.Sites) (h : Ordered L ht hf x y) :
    ∃ z : Q.Sites, Q.siteState K z = Q.siteState K y ∧ Agrees L x z := by
  obtain ⟨g,hs⟩ := ordered_symm L ht hf x y h
  refine ⟨move Q g y,move_state Q g y,(agrees_iff_points L ht hf x _).mpr ?_⟩
  intro i
  rw [supportPoint_move]
  exact (hs i).symm

def OrbitAlternative : Prop :=
    (∀ x y : Q.Sites, Ordered L ht hf x y) ∨
    ((∀ x y : Q.Sites, Ordered L ht hf x y ↔ Q.siteState K x = Q.siteState K y) ∧
      ∀ x y : Q.Sites, Q.siteState K x ≠ Q.siteState K y → Reversed L ht hf x y)

/-- One actual matched pair decides the orbits of all support tuples. -/
theorem orbit_alternative (x y : Q.Sites) (hx : Q.siteState K x = false) (hy : Q.siteState K y = true)
    (h : Agrees L x y ∨ (L.size = 2 ∧ ∀ i, pts x i = pts y (reverseIndex i))) :
    OrbitAlternative L ht hf := by
  classical
  have same := same_state L ht hf
  have symm := ordered_symm L ht hf
  have trans := ordered_trans L ht hf
  have forward (a b : Q.Sites) (ha : Q.siteState K a = false) (hb : Q.siteState K b = true)
      (hxy : Ordered L ht hf x y) : Ordered L ht hf a b :=
    trans a y b (trans a x y (same a x (ha.trans hx.symm)) hxy) (same y b (hy.trans hb.symm))
  by_cases he : Ordered L ht hf x y
  · left
    intro a b
    cases ha : Q.siteState K a <;> cases hb : Q.siteState K b
    · exact same a b (ha.trans hb.symm)
    · exact forward a b ha hb he
    · exact symm b a (forward b a hb ha he)
    · exact same a b (ha.trans hb.symm)
  · have hrev : Reversed L ht hf x y := by
      rcases h with ha | ⟨hn,hs⟩
      · exact (he ⟨1,fun i => ((W).one_act _).trans ((agrees_iff_points L ht hf x y).mp ha i)⟩).elim
      · exact ⟨hn,1,fun i => ((W).one_act _).trans (hs i)⟩
    have no_forward (a b : Q.Sites) (ha : Q.siteState K a = false) (hb : Q.siteState K b = true) :
        ¬ Ordered L ht hf a b := by
      intro hab
      exact he (trans x b y (trans x a b (same x a (hx.trans ha.symm)) hab) (same b y (hb.trans hy.symm)))
    have reverse_forward (a b : Q.Sites) (ha : Q.siteState K a = false) (hb : Q.siteState K b = true) :
        Reversed L ht hf a b :=
      reversed_transport L ht hf x y a b hrev (same a x (ha.trans hx.symm)) (same y b (hy.trans hb.symm))
    right
    constructor
    · intro a b
      refine ⟨?_,same a b⟩
      intro hab
      cases ha : Q.siteState K a <;> cases hb : Q.siteState K b
      · rfl
      · exact (no_forward a b ha hb hab).elim
      · exact (no_forward b a hb ha (symm a b hab)).elim
      · rfl
    · intro a b hne
      cases ha : Q.siteState K a <;> cases hb : Q.siteState K b
      · exact (hne (ha.trans hb.symm)).elim
      · exact reverse_forward a b ha hb
      · exact reversed_symm L ht hf b a (reverse_forward b a hb ha)
      · exact (hne (ha.trans hb.symm)).elim

end
end NspFormalization.InactiveOrbitCode

namespace NspFormalization.InactiveOrbitCode
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open InactiveSupportReadout CanonicalCutOperations TransportQuotient
open BooleanTerms Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {p : Word A} {Q : Projection p} {D : Cuts Q}
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
local notation "P" => Point A ht hf
local notation "W" => OwnerSiteCoarsening.action ht hf
local notation "K" => unrestrictedClone A

/-- Read the left part of a typed support pattern from the original real
    left endpoint. A right read contributes only the constant root. -/
def leftRead (R : SlotRead Q D) : Hom (sortAction A p.s) W where
  toFun x := match R with
    | .left k m => Point.value ⟨k,m (Quotient.mk Q.left x)⟩
    | .right _ _ => Point.root
  equivariant g x := by
    cases R with
    | left k m =>
      change Point.value ⟨k,m (Quotient.mk Q.left (g.forward p.s x))⟩ =
        Point.value ⟨k,(pick k.val).action.act g (m (Quotient.mk Q.left x))⟩
      exact congrArg (fun z => (Point.value ⟨k,z⟩ : P)) (m.equivariant g (Quotient.mk Q.left x))
    | right k m => rfl

def rightRead (R : SlotRead Q D) : Hom (sortAction A p.t) W where
  toFun x := match R with
    | .left _ _ => Point.root
    | .right k m => Point.value ⟨k,m (Quotient.mk Q.right x)⟩
  equivariant g x := by
    cases R with
    | left k m => rfl
    | right k m =>
      change Point.value ⟨k,m (Quotient.mk Q.right (g.forward p.t x))⟩ =
        Point.value ⟨k,(pick k.val).action.act g (m (Quotient.mk Q.right x))⟩
      exact congrArg (fun z => (Point.value ⟨k,z⟩ : P)) (m.equivariant g (Quotient.mk Q.right x))

variable (L : Pattern Q D)

def leftCut : Setoid (X p.s) where
  r a b := ∀ i, leftRead ht hf (L.read i) a = leftRead ht hf (L.read i) b
  iseqv := ⟨fun _ _ => rfl,fun h i => (h i).symm,fun h k i => (h i).trans (k i)⟩

def rightCut : Setoid (X p.t) where
  r a b := ∀ i, rightRead ht hf (L.read i) a = rightRead ht hf (L.read i) b
  iseqv := ⟨fun _ _ => rfl,fun h i => (h i).symm,fun h k i => (h i).trans (k i)⟩

theorem left_invariant : ColourInvariant (A.colour p.s p.s) (leftCut ht hf L) := by
  intro a b c d h
  exact ⟨fun e i => (real_kernel_invariant W (leftRead ht hf (L.read i)) ht _ _ _ _ h).mp (e i),
    fun e i => (real_kernel_invariant W (leftRead ht hf (L.read i)) ht _ _ _ _ h).mpr (e i)⟩

theorem right_invariant : ColourInvariant (A.colour p.t p.t) (rightCut ht hf L) := by
  intro a b c d h
  exact ⟨fun e i => (real_kernel_invariant W (rightRead ht hf (L.read i)) ht _ _ _ _ h).mp (e i),
    fun e i => (real_kernel_invariant W (rightRead ht hf (L.read i)) ht _ _ _ _ h).mpr (e i)⟩

/-- Each typed read depends on just one of the two real endpoints. -/
theorem real_read_agrees (R : SlotRead Q D) (a b : Domain p) :
    R.point ht hf (Q.project a) = R.point ht hf (Q.project b) ↔
    leftRead ht hf R a.val.1 = leftRead ht hf R b.val.1 ∧
      rightRead ht hf R a.val.2 = rightRead ht hf R b.val.2 := by
  cases R with
  | left k m => exact ⟨fun h => ⟨h,rfl⟩,fun h => h.1⟩
  | right k m => exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩

/-- The actual real preimage of a support tuple is a product of two
    cut classes, with the original two colours as domain guard. -/
theorem real_agrees (a b : Domain p) : Agrees L (Q.project a) (Q.project b) ↔
    (leftCut ht hf L).r a.val.1 b.val.1 ∧ (rightCut ht hf L).r a.val.2 b.val.2 := by
  rw [agrees_iff_points L ht hf]
  constructor
  · intro h
    exact ⟨fun i => ((real_read_agrees ht hf (L.read i) a b).mp (h i)).1,
      fun i => ((real_read_agrees ht hf (L.read i) a b).mp (h i)).2⟩
  · rintro ⟨hl,hr⟩ i
    exact (real_read_agrees ht hf (L.read i) a b).mpr ⟨hl i,hr i⟩

def realSupport (a : Domain p) : SupportBooleanCode.Support p where
  left := leftCut ht hf L
  right := rightCut ht hf L
  left_invariant := left_invariant ht hf L
  right_invariant := right_invariant ht hf L
  anchor := a.val

theorem real_domain (a b : Domain p) : (realSupport ht hf L a).domain b.val ↔
    Agrees L (Q.project a) (Q.project b) := by
  rw [real_agrees ht hf L]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,b.property⟩⟩

/-- Realise both bits at each common ordered support, without choosing
    real representatives compatibly across different sites. -/
theorem real_both (a : Domain p) (honto : ∀ b : Bool, ∃ x : Q.Sites, Q.siteState K x = b)
    (horb : ∀ x y : Q.Sites, Ordered L ht hf x y) : (realSupport ht hf L a).Both := by
  intro b
  obtain ⟨x,hx⟩ := honto b
  obtain ⟨z,hz,hagree⟩ := ordered_realizes L ht hf (Q.project a) x (horb _ _)
  obtain ⟨d,rfl⟩ := Quotient.mk_surjective z
  exact ⟨d.val,(real_domain ht hf L a d).mpr hagree,hz.trans hx⟩

/-- Congruence of the maximal real kernel forces an equal-bit action
    on every support fibre; this step does not use a projection oracle. -/
theorem real_uniform (a : Domain p)
    (common : ∀ x y : Q.Sites, (Q.siteKernel K).r x y ↔ Q.siteState K x = Q.siteState K y ∧ Agrees L x y)
    {n : Nat} {f : Operation X n} (h : ListPreserving A f) : (realSupport ht hf L a).Uniform f := by
  intro es ds he hd hb
  let e (i : Fin n) : Domain p := ⟨es i,(he i).2.2⟩
  let d (i : Fin n) : Domain p := ⟨ds i,(hd i).2.2⟩
  have hk (i : Fin n) : (Q.siteKernel K).r (Q.project (e i)) (Q.project (d i)) := by
    apply (common _ _).mpr
    exact ⟨hb i,fun j => (((real_domain ht hf L a (e i)).mp (he i)) j).symm.trans
      (((real_domain ht hf L a (d i)).mp (hd i)) j)⟩
  have hr (i : Fin n) : (FinitarySiteTransport.kernel K p).r (e i) (d i) := (Q.kernel_pullback K _ _).mp (hk i)
  have out := largest_preserved (act := FinitarySiteTransport.act K p) (ops := FinitarySiteTransport.ops K p)
    (s := FinitarySiteTransport.state) n (FinitarySiteTransport.op K p f h) ⟨f,h,rfl⟩ e d hr
  have hs := largest_same_state (FinitarySiteTransport.op K p f h e) (FinitarySiteTransport.op K p f h d) out
  exact hs

variable [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)] [∀ t, Countable (X t)]
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include hh hno in
/-- A cyclic rule on the actual common support fibre follows from
    nonhardness of the original structure, even with arbitrary finite
    real pins. No rigidity premise is added to the local Boolean code. -/
theorem local_cyclic (a : Domain p)
    (honto : ∀ b : Bool, ∃ x : Q.Sites, Q.siteState K x = b)
    (horb : ∀ x y : Q.Sites, Ordered L ht hf x y)
    (common : ∀ x y : Q.Sites, (Q.siteKernel K).r x y ↔ Q.siteState K x = Q.siteState K y ∧ Agrees L x y)
    {J : S → Type v} (g : Assignment J X) (hJ : FiniteFamily J) :
    ∃ (f : Operation X 3) (b : Op (Fin 3)),
      Pins (withFrame g (pairAssignment.{0,v,v} a.val)) f ∧ ListPreserving A f ∧
        Induces ((realSupport ht hf L a).code (real_both ht hf L a honto horb)) f b ∧ Idempotent b ∧ Cyclic b :=
  (realSupport ht hf L a).cyclic_term (real_both ht hf L a honto horb) g hJ hh hno
    (fun _ _ _ _ hf' => real_uniform ht hf L a common hf')

end
end NspFormalization.InactiveOrbitCode
