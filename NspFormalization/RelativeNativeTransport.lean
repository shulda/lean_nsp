import NspFormalization.RelativeBottomSites
import NspFormalization.BooleanTerms

namespace NspFormalization.RelativeNativeTransport
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable (K : AmbientClone A) (p : Word A)

def combine (f : Operation X 2) (hf : K.allowed 2 f) (x y : Domain p) : Domain p :=
  FinitarySiteTransport.op K p f hf (two x y)

theorem combine_colour (f : Operation X 2) (hf : K.allowed 2 f) (x y : Domain p) :
    colour A (combine K p f hf x y).val = colour A (applyEdge f x.val y.val) := by
  change colour A (edgeOp f (fun i => (two x y i).val)) = _
  have he : (fun i => (two x y i).val) = two x.val y.val := by
    funext i; rcases fin2_cases i with rfl | rfl <;> simp
  rw [he,edgeOp_two]

theorem combine_choice (f : Operation X 2) (hf : K.allowed 2 f) (x y : Domain p) :
    state (combine K p f hf x y) = state x ∨ state (combine K p f hf x y) = state y := by
  rcases output_choice (K.preserves 2 f hf) x.val y.val with h | h
  · exact Or.inl ((state_eq _ _).mpr ((combine_colour K p f hf x y).trans h))
  · exact Or.inr ((state_eq _ _).mpr ((combine_colour K p f hf x y).trans h))

def MixedConstant : Prop :=
  ∃ (f : Operation X 2) (hf : K.allowed 2 f) (d : Bool),
    ∀ x y : Domain p, state x ≠ state y → state (combine K p f hf x y) = d

def FirstChoice (f : Operation X 2) (hf : K.allowed 2 f) : Prop :=
  ∀ x y : Domain p, state (combine K p f hf x y) = state x

def SecondChoice (f : Operation X 2) (hf : K.allowed 2 f) : Prop :=
  ∀ x y : Domain p, state (combine K p f hf x y) = state y

theorem mixed_01 (f : Operation X 2) (hf : K.allowed 2 f) (r : Fin 2)
    (hr : ∀ t : Test p, t.chooses f r) (x y : Domain p)
    (hx : state x = false) (hy : state y = true) :
    state (combine K p f hf x y) = decide (r = 1) := by
  let t : Test p := ⟨x.val,y.val,(state_false x).mp hx,(state_true y).mp hy⟩
  have h : colour A (applyEdge f x.val y.val) = p.pick r := hr t
  rw [← combine_colour K p f hf x y] at h
  rcases fin2_cases r with rfl | rfl
  · exact (state_false _).mpr h
  · exact (state_true _).mpr (by simpa only [Word.at_one] using h)

theorem mixed_10 (f : Operation X 2) (hf : K.allowed 2 f) (r : Fin 2)
    (hr : ∀ t : Test (opposite p), t.chooses f r) (x y : Domain p)
    (hx : state x = true) (hy : state y = false) :
    state (combine K p f hf x y) = decide (r = 0) := by
  let t : Test (opposite p) := ⟨x.val,y.val,(state_true x).mp hx,(state_false y).mp hy⟩
  have h : colour A (applyEdge f x.val y.val) = (opposite p).pick r := hr t
  rw [← combine_colour K p f hf x y] at h
  rcases fin2_cases r with rfl | rfl
  · exact (state_true _).mpr h
  · exact (state_false _).mpr (by rw [Word.at_one] at h; exact h)

theorem bit_table (f : Operation X 2) (hf : K.allowed 2 f) (r t : Fin 2)
    (h0 : ∀ x : Test p, x.chooses f r) (h1 : ∀ x : Test (opposite p), x.chooses f t)
    (x y : Domain p) : state (combine K p f hf x y) =
      if state x = state y then state x else
        if state x = false then decide (r = 1) else decide (t = 0) := by
  by_cases h : state x = state y
  · rw [ite_eq_left h]
    exact (combine_choice K p f hf x y).elim id (fun e => e.trans h.symm)
  rw [ite_eq_right h]
  cases hx : state x <;> cases hy : state y
  · exact (h (hx.trans hy.symm)).elim
  · simpa only [hx,hy,ite_true] using mixed_01 K p f hf r h0 x y hx hy
  · simpa only [hx,hy,Bool.true_eq_false,ite_false] using mixed_10 K p f hf t h1 x y hx hy
  · exact (h (hx.trans hy.symm)).elim

/-- The two mixed words of one operation determine its four-entry table. -/
theorem choice_table (f : Operation X 2) (hf : K.allowed 2 f) (r t : Fin 2)
    (h0 : ∀ x : Test p, x.chooses f r) (h1 : ∀ x : Test (opposite p), x.chooses f t) :
    FirstChoice K p f hf ∨ SecondChoice K p f hf ∨ MixedConstant K p := by
  have tab := bit_table K p f hf r t h0 h1
  rcases fin2_cases r with rfl | rfl <;> rcases fin2_cases t with rfl | rfl
  · left; intro x y; rw [tab]; cases state x <;> cases state y <;> decide
  · exact Or.inr (Or.inr ⟨f,hf,false,fun x y h => by rw [tab,ite_eq_right h]; cases state x <;> decide⟩)
  · exact Or.inr (Or.inr ⟨f,hf,true,fun x y h => by rw [tab,ite_eq_right h]; cases state x <;> decide⟩)
  · right; left; intro x y; rw [tab]; cases state x <;> cases state y <;> decide

/-- The absence of a uniform semilattice implies the needed rigidity. -/
theorem rigid_choices (h : ¬ MixedConstant K p) (f : Operation X 2) (hf : K.allowed 2 f) :
    ¬ ((∀ t : Test p, t.chooses f 0) ∧ (∀ t : Test (opposite p), t.chooses f 1)) ∧
    ¬ ((∀ t : Test p, t.chooses f 1) ∧ (∀ t : Test (opposite p), t.chooses f 0)) := by
  constructor
  · rintro ⟨h0,h1⟩
    apply h
    refine ⟨f,hf,false,?_⟩
    intro x y hn
    rw [bit_table K p f hf 0 1 h0 h1,ite_eq_right hn]
    cases state x <;> decide
  · rintro ⟨h0,h1⟩
    apply h
    refine ⟨f,hf,true,?_⟩
    intro x y hn
    rw [bit_table K p f hf 1 0 h0 h1,ite_eq_right hn]
    cases state x <;> decide

/-- A single actual ternary operation inducing an idempotent cyclic bit rule
    on every test from the two-state site domain. -/
def CyclicTable : Prop :=
  ∃ (f : Operation X 3) (hf : K.allowed 3 f) (w : BooleanTerms.Op (Fin 3)),
    BooleanTerms.Idempotent w ∧ BooleanTerms.Cyclic w ∧
    ∀ xs : Fin 3 → Domain p, state (FinitarySiteTransport.op K p f hf xs) = w (fun i => state (xs i))

def fold3 (f : Operation X 2) : Operation X 3 :=
  compose f (two (projection 0) (compose f (two (projection 1) (projection 2))))

theorem fold3_allowed (f : Operation X 2) (hf : K.allowed 2 f) : K.allowed 3 (fold3 f) := by
  apply K.compose 2 3 f _ hf
  intro i
  rcases fin2_cases i with rfl | rfl
  · exact K.projections 3 0
  · rw [two_one]
    apply K.compose 2 3 f _ hf
    intro j
    rcases fin2_cases j with rfl | rfl
    · exact K.projections 3 1
    · rw [two_one]; exact K.projections 3 2

theorem fold3_op (f : Operation X 2) (hf : K.allowed 2 f) (xs : Fin 3 → Domain p) :
    FinitarySiteTransport.op K p (fold3 f) (fold3_allowed K f hf) xs =
      combine K p f hf (xs 0) (combine K p f hf (xs 1) (xs 2)) := by
  apply Subtype.ext
  apply Prod.ext
  · change f p.s (fun i => two (projection 0) (compose f (two (projection 1) (projection 2))) i p.s (fun j => (xs j).val.1)) = _
    congr 1
    funext i
    rcases fin2_cases i with rfl | rfl
    · rfl
    · simp only [two_one,compose,combine,FinitarySiteTransport.op,edgeOp]
      congr 1; funext j; rcases fin2_cases j with rfl | rfl <;> rfl
  · change f p.t (fun i => two (projection 0) (compose f (two (projection 1) (projection 2))) i p.t (fun j => (xs j).val.2)) = _
    congr 1
    funext i
    rcases fin2_cases i with rfl | rfl
    · rfl
    · simp only [two_one,compose,combine,FinitarySiteTransport.op,edgeOp]
      congr 1; funext j; rcases fin2_cases j with rfl | rfl <;> rfl

theorem cyclic_of_mixed (h : MixedConstant K p) : CyclicTable K p := by
  obtain ⟨f,hf,d,hd⟩ := h
  have same (x y : Domain p) (he : state x = state y) : state (combine K p f hf x y) = state x :=
    (combine_choice K p f hf x y).elim id (fun e => e.trans he.symm)
  cases d
  · have meet (x y : Domain p) : state (combine K p f hf x y) = (state x && state y) := by
      cases hx : state x <;> cases hy : state y
      · simpa [hx,hy] using same x y (hx.trans hy.symm)
      · simpa [hx,hy] using hd x y (by rw [hx,hy]; decide)
      · simpa [hx,hy] using hd x y (by rw [hx,hy]; decide)
      · simpa [hx,hy] using same x y (hx.trans hy.symm)
    refine ⟨fold3 f,fold3_allowed K f hf,BooleanTerms.meet3,?_,BooleanTerms.meet3_cyclic,?_⟩
    · intro b; cases b <;> rfl
    · intro xs; rw [fold3_op K p f hf,meet,meet]; exact (Bool.and_assoc _ _ _).symm
  · have join (x y : Domain p) : state (combine K p f hf x y) = (state x || state y) := by
      cases hx : state x <;> cases hy : state y
      · simpa [hx,hy] using same x y (hx.trans hy.symm)
      · simpa [hx,hy] using hd x y (by rw [hx,hy]; decide)
      · simpa [hx,hy] using hd x y (by rw [hx,hy]; decide)
      · simpa [hx,hy] using same x y (hx.trans hy.symm)
    refine ⟨fold3 f,fold3_allowed K f hf,BooleanTerms.join3,?_,BooleanTerms.join3_cyclic,?_⟩
    · intro b; cases b <;> rfl
    · intro xs; rw [fold3_op K p f hf,join,join]; exact (Bool.or_assoc _ _ _).symm

end
end NspFormalization.RelativeNativeTransport

namespace NspFormalization.RelativeNativeTransport
noncomputable section
open BinaryExtraction RelativeOperations CoordinateCharts CutGeometry
open FinitaryImplications FinitarySiteTransport FinitaryOwnerTransport
open RelativeKernelGlobalization NativeSiteRecurrence RelativeSiteRecurrence Cslib.Complexity
universe v y
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} {Y : Type y} {B : Palette Unit (fun _ => Y)}
variable (Q : Coordinate A s B) (E : Setoid Y) (hE : ColourInvariant (B.colour () ()) E) (o : Y)
local notation "L" => classClone Q E o
local notation "BC" => classPalette B E o

variable [Countable S] [∀ t, Countable (X t)] [∀ t u, Finite (A.Colour t u)]
variable (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)

include hE hh

/-- The actual class chart has the unrestricted local binary compactness
    property. The real naming frame is only used for compactness. -/
theorem class_compact : (FinitaryImplications.binary L).ChoiceCompact := by
  let a := Q.rep o
  have ha := Q.value_rep o
  exact (Q.classChart E o).unpinned_choiceCompact _ (Q.class_reads E o)
    (pairAssignment.{0,v,v} (a,a)) (pairSlots_finite s s) hh (Q.class_frameInvariant E o hE a ha)

omit [Countable S] [∀ t, Countable (X t)] [∀ t u, Finite (A.Colour t u)] in
/-- Only automorphisms having an actual real lift are used. -/
theorem class_trans : (FinitaryImplications.binary L).EdgeTransitive :=
  Q.class_edge_transitive E o hE (full_edge_transitive hh)

omit [Countable S] [∀ t, Countable (X t)] [∀ t u, Finite (A.Colour t u)] in
include Q in
/-- Every realized internal owner colour occurs in every class. -/
theorem class_realizes (c : B.Colour () ()) (x y : Y) (hc : B.colour () () x y = c)
    (hin : E.r x y) : ∃ e : Edge (fun _ : Unit => CutClass E o) () (), colour BC e = c := by
  have he : B.colour () () x x = B.colour () () o o :=
    ((B.identity_iff () _ _).mpr rfl).trans ((B.identity_iff () _ _).mpr rfl).symm
  obtain ⟨g,hg,_⟩ := Q.action_align (full_edge_transitive hh) x x o o he
  have hy : E.r o (Q.actionMap g y) := by
    rw [← hg]
    exact (hE _ _ _ _ (Q.actionMap_preserves g x y)).mpr hin
  let e : Edge (fun _ : Unit => CutClass E o) () () := (⟨o,E.iseqv.refl _⟩,⟨_,hy⟩)
  refine ⟨e,?_⟩
  change B.colour () () o (Q.actionMap g y) = c
  rw [← hg,Q.actionMap_preserves,hc]

variable [Finite S] [DecidableEq S] [Infinite (X s)]
variable (hn : ∀ J : S → Type v, TriangleNormal A J)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hre : RecurrentRanks A)

include hn hno hre

omit [Countable S] in
/-- Arbitrary finitary corner witnesses on this class have transport on
    their actual largest site congruences, including newly constructed
    witnesses from pinned finite tests. -/
theorem class_transport {p q : Word BC} (W : FinitaryImplications.Witness L p q)
    (V : FinitaryImplications.Witness L q p) : FinitarySiteTransport.Conclusion W V := by
  obtain ⟨a,c,_,ha,hc⟩ := W.first_corner
  obtain ⟨b,d,_,hb,hd⟩ := W.second_corner
  exact FinitarySiteTransport.transport W V (class_trans Q E hE o hh)
    ⟨⟨a,b,ha,hb⟩⟩ ⟨⟨c,d,hc,hd⟩⟩
    (relative_recurrent Q E hE o hn hh hno hre p) (relative_recurrent Q E hE o hn hh hno hre q)

/-- Either a uniform cyclic table is already supplied by a semilattice,
    or both rigid forbidden-corner witnesses exist and their straight
    branches give the checked equivariant transport. -/
theorem class_dichotomy (p : Word BC) (hp : Nonempty (Test p)) :
    CyclicTable L p ∨ (¬ MixedConstant L p ∧
      ∃ (W : FinitaryImplications.Witness L p (opposite p))
        (V : FinitaryImplications.Witness L (opposite p) p), FinitarySiteTransport.Conclusion W V) := by
  classical
  by_cases h : MixedConstant L p
  · exact Or.inl (cyclic_of_mixed L p h)
  · right
    refine ⟨h,?_⟩
    obtain ⟨⟨W⟩,⟨V⟩⟩ := rigid_opposite L (class_compact Q E hE o hh) (class_trans Q E hE o hh) p hp
      (fun f hf _ => rigid_choices L p h f hf)
    exact ⟨W,V,class_transport Q E hE o hh hn hno hre W V⟩

end
end NspFormalization.RelativeNativeTransport

namespace NspFormalization.RelativeNativeTransport
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport TransportQuotient
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable (K : AmbientClone A) (p : Word A)

def oppositeSite (x : Domain p) : Domain (opposite p) := ⟨x.val,x.property.symm⟩

def unoppositeSite (x : Domain (opposite p)) : Domain p := ⟨x.val,x.property.symm⟩

@[simp] theorem unopposite_opposite (x : Domain p) : unoppositeSite p (oppositeSite p x) = x := rfl
@[simp] theorem opposite_unopposite (x : Domain (opposite p)) : oppositeSite p (unoppositeSite p x) = x := rfl

theorem opposite_state_eq (x y : Domain p) : state (oppositeSite p x) = state (oppositeSite p y) ↔ state x = state y := by
  rw [state_eq,state_eq]
  rfl

theorem unopposite_state_eq (x y : Domain (opposite p)) : state (unoppositeSite p x) = state (unoppositeSite p y) ↔ state x = state y := by
  rw [state_eq,state_eq]
  rfl

/-- Opposite presentations have precisely the same largest congruence,
    after the actual site is relabelled; the operation family is unchanged. -/
theorem opposite_kernel (x y : Domain p) :
    (kernel K (opposite p)).r (oppositeSite p x) (oppositeSite p y) ↔ (kernel K p).r x y := by
  let P : Setoid (Domain p) := ⟨fun a b => (kernel K (opposite p)).r (oppositeSite p a) (oppositeSite p b),
    ⟨fun _ => (kernel K (opposite p)).iseqv.refl _, (kernel K (opposite p)).iseqv.symm, (kernel K (opposite p)).iseqv.trans⟩⟩
  have hp : Eligible (FinitarySiteTransport.act K p) (ops K p) state P := by
    constructor
    · intro a u v h
      exact largest_invariant a (oppositeSite p u) (oppositeSite p v) h
    · rintro n f ⟨g,hg,rfl⟩ u v h
      exact largest_preserved n (FinitarySiteTransport.op K (opposite p) g hg) ⟨g,hg,rfl⟩
        (fun i => oppositeSite p (u i)) (fun i => oppositeSite p (v i)) h
    · intro u v h
      exact (opposite_state_eq p u v).mp (largest_same_state _ _ h)
  let R : Setoid (Domain (opposite p)) := ⟨fun a b => (kernel K p).r (unoppositeSite p a) (unoppositeSite p b),
    ⟨fun _ => (kernel K p).iseqv.refl _, (kernel K p).iseqv.symm, (kernel K p).iseqv.trans⟩⟩
  have hr : Eligible (FinitarySiteTransport.act K (opposite p)) (ops K (opposite p)) state R := by
    constructor
    · intro a u v h
      exact largest_invariant a (unoppositeSite p u) (unoppositeSite p v) h
    · rintro n f ⟨g,hg,rfl⟩ u v h
      exact largest_preserved n (FinitarySiteTransport.op K p g hg) ⟨g,hg,rfl⟩
        (fun i => unoppositeSite p (u i)) (fun i => unoppositeSite p (v i)) h
    · intro u v h
      exact (unopposite_state_eq p u v).mp (largest_same_state _ _ h)
  exact ⟨fun h => le_largest hp h, fun h => le_largest hr (show R.r (oppositeSite p x) (oppositeSite p y) from h)⟩

end
end NspFormalization.RelativeNativeTransport

namespace NspFormalization.RelativeNativeTransport
noncomputable section
open BinaryExtraction RelativeOperations CoordinateCharts CutGeometry
open FinitaryImplications FinitarySiteTransport FinitaryOwnerTransport
open RelativeKernelGlobalization NativeSiteRecurrence NativeBottomFamily RelativeBottomSites Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (D : Data A s) (p : ExternalPair D)
variable (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) (href : Refines D.cut E)
variable (a : X s)
local notation "H" => D.higherCut E
local notation "o" => D.coord.value a
local notation "L" => classClone D.coord H o
local notation "W" => classWord H o (ownerFirst D p) (ownerSecond D p) (read_distinct D p)
local notation "LS" => LocalSite H o (ownerFirst D p) (ownerSecond D p) (read_distinct D p)

variable (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)

include hE href hh in
/-- Both external fine colours internal to the selected parent are
    realized on the actual owner class at every real representative. -/
theorem native_test (inside : ∀ z : FineDomain D p, E.r z.val.1 z.val.2) : Nonempty (Test W) := by
  obtain ⟨x,y,hxy⟩ := p.realizedFirst
  obtain ⟨z,w,hzw⟩ := p.realizedSecond
  have hinv := D.higherCut_invariant E href hE
  have ha : (H).r (D.coord.value x) (D.coord.value y) :=
    (D.higherCut_iff E href _ _).mp (inside ⟨(x,y),Or.inl hxy⟩)
  have hb : (H).r (D.coord.value z) (D.coord.value w) :=
    (D.higherCut_iff E href _ _).mp (inside ⟨(z,w),Or.inr hzw⟩)
  obtain ⟨e,he⟩ := class_realizes D.coord H hinv o hh (ownerFirst D p) (D.coord.value x) (D.coord.value y)
    ((first_iff D p _ _).mpr hxy) ha
  obtain ⟨d,hd⟩ := class_realizes D.coord H hinv o hh (ownerSecond D p) (D.coord.value z) (D.coord.value w)
    ((second_iff D p _ _).mpr hzw) hb
  exact ⟨⟨e,d,he,hd⟩⟩

variable [Finite S] [DecidableEq S] [∀ t, Countable (X t)] [∀ t r, Finite (A.Colour t r)] [Infinite (X s)]
variable (hn : ∀ J : S → Type v, TriangleNormal A J)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hre : RecurrentRanks A)

include hE href hn hh hno hre in
/-- Native relative rigidity/transport on the actual bottom external pair.
    No alignment at the selected parent cut is an input. -/
theorem native_dichotomy (inside : ∀ z : FineDomain D p, E.r z.val.1 z.val.2) :
    CyclicTable L W ∨ (¬ MixedConstant L W ∧
      ∃ (U : FinitaryImplications.Witness L W (opposite W))
        (V : FinitaryImplications.Witness L (opposite W) W), FinitarySiteTransport.Conclusion U V) :=
  class_dichotomy D.coord H (D.higherCut_invariant E href hE) o hh hn hno hre W
    (native_test D p E hE href a hh inside)

end
end NspFormalization.RelativeNativeTransport
