import NspFormalization.RelativePatternPackaging
import NspFormalization.RelativeMatchedStabilizers

namespace NspFormalization.RelativeSupportOrbits
noncomputable section

universe u
variable {V : Type u}

/-- Inclusion of ranges of an injective finite list gives an injection of
    its indices, retaining the actual values. -/
theorem index_embedding {n m : Nat} (a : Fin n → V) (b : Fin m → V)
    (ha : Function.Injective a) (sub : Set.range a ⊆ Set.range b) :
    ∃ f : Fin n → Fin m, Function.Injective f ∧ ∀ i, b (f i) = a i := by
  classical
  have h (i : Fin n) : ∃ j, b j = a i := sub ⟨i,rfl⟩
  let f (i : Fin n) := Classical.choose (h i)
  have hf (i : Fin n) := Classical.choose_spec (h i)
  exact ⟨f,fun i j he => ha ((hf i).symm.trans ((congrArg b he).trans (hf j))),hf⟩

theorem size_le_of_range_subset {n m : Nat} (a : Fin n → V) (b : Fin m → V)
    (ha : Function.Injective a) (sub : Set.range a ⊆ Set.range b) : n ≤ m := by
  obtain ⟨f,hf,_⟩ := index_embedding a b ha sub
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf

theorem size_eq_of_range_eq {n m : Nat} (a : Fin n → V) (b : Fin m → V)
    (ha : Function.Injective a) (hb : Function.Injective b) (he : Set.range a = Set.range b) : n = m :=
  le_antisymm (size_le_of_range_subset a b ha he.le) (size_le_of_range_subset b a hb he.ge)

theorem reindex_of_range_subset {n m : Nat} (a : Fin n → V) (b : Fin m → V)
    (ha : Function.Injective a) (hnm : n = m) (sub : Set.range a ⊆ Set.range b) :
    ∃ e : Fin n ≃ Fin m, ∀ i, b (e i) = a i := by
  obtain ⟨f,hf,he⟩ := index_embedding a b ha sub
  have bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf,by simpa only [Fintype.card_fin] using hnm⟩
  exact ⟨Equiv.ofBijective f bij,he⟩

variable [PartialOrder V]

theorem antichain_injective {n : Nat} (a : Fin n → V)
    (ha : ∀ i j, i ≠ j → ¬ a i ≤ a j) : Function.Injective a := by
  intro i j he
  by_contra hn
  exact ha i j hn (le_of_eq he)

/-- Equal length and coverage by an irredundant family force the other
    family to be irredundant too. No distinctness of its entries is assumed. -/
theorem antichain_of_cover {n m : Nat} (a : Fin n → V) (b : Fin m → V)
    (ha : ∀ i j, i ≠ j → ¬ a i ≤ a j) (hnm : n = m) (sub : Set.range a ⊆ Set.range b) :
    Set.range a = Set.range b ∧ ∀ i j, i ≠ j → ¬ b i ≤ b j := by
  obtain ⟨e,he⟩ := reindex_of_range_subset a b (antichain_injective a ha) hnm sub
  constructor
  · apply Set.Subset.antisymm sub
    rintro _ ⟨j,rfl⟩
    exact ⟨e.symm j,by rw [← he,e.apply_symm_apply]⟩
  · intro i j hij hle
    apply ha (e.symm i) (e.symm j) (fun h => hij (e.symm.injective h))
    rw [← he,← he,e.apply_symm_apply,e.apply_symm_apply]
    exact hle

end
end NspFormalization.RelativeSupportOrbits

namespace NspFormalization.RelativeSupportOrbits
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerRootedSlices OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open RelativeSupportPattern RelativeSupportAssembly NativeBottomFamily RelativeBottomSites RelativeLowerSlices OwnerBoundedCoarsening CanonicalCutOperations Cslib.Complexity
open RelativePatternPackaging
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (D : ∀ t, Data A t) (p : ExternalPair (D s)) (hi : Infinite (X s))
variable [∀ t r, Finite (A.Colour t r)]
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
local notation "P" => Point A ht hf
local instance : PartialOrder P := OwnerSiteCoarsening.instPartialOrderPointOfFiniteColour ht hf
local notation "W" => OwnerSiteCoarsening.action ht hf
local notation "OD" => OwnerDomain (D s) p
local notation "ACT" => RelativeKernelGlobalization.globalAction (Data.coord (D s)) (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
variable (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) (href : Refines (D s).cut E)
variable (r : ParentRead D hi ht hf E hE href)
local notation "par" => parentValue D p hi ht hf E hE href r
local notation "pts" => supportPoint D p hi ht hf
variable (within : ∀ a : FineDomain (D s) p, E.r a.val.1 a.val.2)

include within in
/-- The selected parent can equally be read at either original slot. -/
theorem parent_at_slot (x : OD) (i : Fin 2) :
    r.read (ownerQuotient (D s) hi (two x.val.1 x.val.2 i)) = par x := by
  rcases fin2_cases i with rfl | rfl
  · rfl
  · obtain ⟨a,rfl⟩ := realToOwner_surj (D s) p x
    change r.read (ownerQuotient (D s) hi ((D s).coord.value a.val.2)) =
      r.read (ownerQuotient (D s) hi ((D s).coord.value a.val.1))
    rw [ownerQuotient_value,ownerQuotient_value,r.kernel]
    exact Quotient.sound (E.iseqv.symm (within a))

include ht in
omit [∀ t r, Finite (A.Colour t r)] in
/-- The actual ambient action is transitive on each realized bit. -/
theorem owner_move_of_state (x y : OD) (h : state x = state y) :
    ∃ g : Relabelling A, (ACT).act g x = y := by
  obtain ⟨g,h1,h2⟩ := (D s).coord.action_align ht x.val.1 x.val.2 y.val.1 y.val.2 ((state_eq x y).mp h)
  exact ⟨g,Subtype.ext (Prod.ext h1 h2)⟩

include within in
/-- Strictness below the parent transfers across both states, since a
    readout depends on only one original slot and both slots lie in E. -/
theorem below_transfer (L : Pattern (D s) hi) (x y : OD) (i : Fin L.size)
    (hx : pts L x i < par x) : pts L y i < par y := by
  let R := L.read i
  let slot (z : OD) := two z.val.1 z.val.2 R.slot
  obtain ⟨g,hg⟩ := coordinate_transitive (D s).coord ht (slot x) (slot y)
  change (D s).coord.actionMap g (slot x) = slot y at hg
  have hr : pts L y i = (W).act g (pts L x i) := by
    change Point.value ⟨R.kind,R.map (ownerQuotient (D s) hi (slot y))⟩ =
      Point.value ⟨R.kind,((pick R.kind.val).action).act g (R.map (ownerQuotient (D s) hi (slot x)))⟩
    rw [← hg,ownerQuotient_act,R.map.equivariant]
  have hp : par y = (W).act g (par x) := by
    rw [← parent_at_slot D p hi ht hf E hE href r within y R.slot,
      ← parent_at_slot D p hi ht hf E hE href r within x R.slot]
    change r.read (ownerQuotient (D s) hi (slot y)) = _
    rw [← hg,ownerQuotient_act,r.read.equivariant]
  rw [hr,hp]
  exact lt_of_le_of_ne ((order_move ht hf g _ _).mpr (le_of_lt hx)) (fun he =>
    (ne_of_lt hx) ((W).act_injective g he))

/-- Reducedness transfers along a real same-state orbit, without using
    homogeneity of any projected quotient. -/
theorem reduced_move (L : Pattern (D s) hi) (x y : OD) (same : state x = state y)
    (hx : ReducedAt D p hi ht hf E hE href r L x) : ReducedAt D p hi ht hf E hE href r L y := by
  obtain ⟨g,rfl⟩ := owner_move_of_state D p ht x y same
  constructor
  · intro i
    rw [supportPoint_move,parentValue_move]
    exact lt_of_le_of_ne ((order_move ht hf g _ _).mpr (le_of_lt (hx.1 i)))
      (fun he => (ne_of_lt (hx.1 i)) ((W).act_injective g he))
  · intro i j hne h
    rw [supportPoint_move,supportPoint_move] at h
    exact hx.2 i j hne ((order_move ht hf g _ _).mp h)

/-- Equality of refined stabilizers is retained as a relation on actual
    owner sites, including the parent even for an empty support. -/
def Matched (x y : OD) : Prop := ∀ g : Relabelling A,
    Refined D p E ((ACT).act g x) x ↔ Refined D p E ((ACT).act g y) y

omit [∀ t r, Finite (A.Colour t r)] in
/-- The common-kernel description supplies the state-wise pattern in
    either state, even before its irredundancy in that state is proved. -/
theorem pattern_of_common (L : Pattern (D s) hi)
    (h : ∀ x y : OD, Refined D p E x y ↔ state x = state y ∧ ((D s).higherCut E).r x.val.1 y.val.1 ∧ Agrees L p x y)
    (b : Bool) : HasPattern D p hi E L b := by
  intro x y hx hy
  exact ⟨fun hxy => ((h x y).mp hxy).2,fun hp => (h x y).mpr ⟨hx.trans hy.symm,hp⟩⟩

variable [Finite S] [DecidableEq S] [∀ t, Countable (X t)]
variable (hn : ∀ J : S → Type v, TriangleNormal A J)
variable (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include hn hh hno in
/-- Actual matched stabilizers give inclusion of irredundant support
    values in any strict comparison pattern (possibly redundant). -/
theorem matched_subset (L M : Pattern (D s) hi) (x y : OD) (hp : par x = par y)
    (hL : HasPattern D p hi E L (state x)) (hM : HasPattern D p hi E M (state y))
    (red : ReducedAt D p hi ht hf E hE href r L x) (below : ∀ i, pts M y i < par y)
    (hmatch : Matched D p E x y) : Set.range (pts L x) ⊆ Set.range (pts M y) := by
  apply support_subset ht hf hn hh hno (par x) (pts L x) (pts M y) red.1 (fun i => hp.symm ▸ below i) red.2
  intro g
  have a := pattern_stabilizer D p hi ht hf E hE href r L (state x) hL x rfl g
  have b := pattern_stabilizer D p hi ht hf E hE href r M (state y) hM y rfl g
  rw [← hp] at b
  exact a.symm.trans ((hmatch g).trans b)

include hn hh hno in
theorem matched_equal (L M : Pattern (D s) hi) (x y : OD) (hp : par x = par y)
    (hL : HasPattern D p hi E L (state x)) (hM : HasPattern D p hi E M (state y))
    (redL : ReducedAt D p hi ht hf E hE href r L x) (redM : ReducedAt D p hi ht hf E hE href r M y)
    (hmatch : Matched D p E x y) : Set.range (pts L x) = Set.range (pts M y) :=
  Set.Subset.antisymm (matched_subset D p hi ht hf E hE href r hn hh hno L M x y hp hL hM redL redM.1 hmatch)
    (matched_subset D p hi ht hf E hE href r hn hh hno M L y x hp.symm hM hL redM redL.1 (fun g => (hmatch g).symm))

include hn hh hno within in
/-- Two reduced state-wise witnesses, together with a common kernel and
    one matched opposite-state pair, force the common pattern to remain
    reduced in the other state. The proof includes supports of size zero. -/
theorem reduced_common (L M : Pattern (D s) hi) (x y : OD) (hp : par x = par y)
    (common : ∀ z w : OD, Refined D p E z w ↔ state z = state w ∧ ((D s).higherCut E).r z.val.1 w.val.1 ∧ Agrees L p z w)
    (hM : HasPattern D p hi E M (state y))
    (redL : ReducedAt D p hi ht hf E hE href r L x) (redM : ReducedAt D p hi ht hf E hE href r M y)
    (hmatch : Matched D p E x y) : L.size = M.size ∧ ReducedAt D p hi ht hf E hE href r L y := by
  have hLx := pattern_of_common D p hi E L common (state x)
  have hLy := pattern_of_common D p hi E L common (state y)
  have eq := matched_equal D p hi ht hf E hE href r hn hh hno L M x y hp hLx hM redL redM hmatch
  have hsize := size_eq_of_range_eq (pts L x) (pts M y) (antichain_injective _ redL.2) (antichain_injective _ redM.2) eq
  have below (i : Fin L.size) : pts L y i < par y := below_transfer D p hi ht hf E hE href r within L x y i (redL.1 i)
  have sub := matched_subset D p hi ht hf E hE href r hn hh hno M L y y rfl hM hLy redM below (fun _ => Iff.rfl)
  have indep := (antichain_of_cover (pts M y) (pts L y) redM.2 hsize.symm sub).2
  exact ⟨hsize,below,indep⟩

end
end NspFormalization.RelativeSupportOrbits

namespace NspFormalization.RelativeSupportOrbits
noncomputable section
universe u
variable {V : Type u}

/-- The order reversal of the finite support index, also valid when empty. -/
def reverseIndex {n : Nat} (i : Fin n) : Fin n := ⟨n - 1 - i.val,by omega⟩

theorem reverseIndex_involutive {n : Nat} (i : Fin n) : reverseIndex (reverseIndex i) = i := by
  apply Fin.ext
  change n - 1 - (n - 1 - i.val) = i.val
  omega

theorem reverseIndex_ne {n : Nat} (hn : n = 2) (i : Fin n) : reverseIndex i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  change n - 1 - i.val = i.val at he
  omega

/-- In a family of at most two indices every permutation is the identity
    or a genuine reversal of two positions. -/
theorem perm_small {n : Nat} (small : n ≤ 2) (e : Equiv.Perm (Fin n)) :
    (∀ i, e i = i) ∨ (n = 2 ∧ ∀ i, e i = reverseIndex i) := by
  classical
  by_cases h : ∀ i, e i = i
  · exact Or.inl h
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have hv : (e i).val ≠ i.val := fun he => hi (Fin.ext he)
    have hn : n = 2 := by omega
    right
    refine ⟨hn,?_⟩
    intro j
    by_cases hj : j = i
    · subst j
      apply Fin.ext
      change (e i).val = n - 1 - i.val
      omega
    · have hje : (e j).val ≠ (e i).val := fun he => hj (e.injective (Fin.ext he))
      have hjv : j.val ≠ i.val := fun he => hj (Fin.ext he)
      apply Fin.ext
      change (e j).val = n - 1 - j.val
      omega

/-- Equal unordered support sets produce either equality of ordered
    tuples or one simultaneous reversal. -/
theorem ordered_compare {n : Nat} (a b : Fin n → V) (small : n ≤ 2)
    (ha : Function.Injective a) (he : Set.range a = Set.range b) :
    (∀ i, a i = b i) ∨ (n = 2 ∧ ∀ i, a i = b (reverseIndex i)) := by
  obtain ⟨e,he'⟩ := reindex_of_range_subset a b ha rfl he.le
  rcases perm_small small e with h | ⟨hn,h⟩
  · exact Or.inl (fun i => (he' i).symm.trans (congrArg b (h i)))
  · exact Or.inr ⟨hn,fun i => (he' i).symm.trans (congrArg b (h i))⟩

end
end NspFormalization.RelativeSupportOrbits

namespace NspFormalization.RelativeSupportOrbits
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerRootedSlices OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open RelativeSupportPattern RelativeSupportAssembly NativeBottomFamily RelativeBottomSites RelativeLowerSlices OwnerBoundedCoarsening CanonicalCutOperations Cslib.Complexity
open RelativePatternPackaging
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (D : ∀ t, Data A t) (p : ExternalPair (D s)) (hi : Infinite (X s))
variable [∀ t r, Finite (A.Colour t r)]
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
local notation "P" => Point A ht hf
local instance : PartialOrder P := OwnerSiteCoarsening.instPartialOrderPointOfFiniteColour ht hf
local notation "W" => OwnerSiteCoarsening.action ht hf
local notation "OD" => OwnerDomain (D s) p
local notation "ACT" => RelativeKernelGlobalization.globalAction (Data.coord (D s)) (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
variable (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) (href : Refines (D s).cut E)
variable (r : ParentRead D hi ht hf E hE href)
local notation "par" => parentValue D p hi ht hf E hE href r
local notation "pts" => supportPoint D p hi ht hf
variable (L : Pattern (D s) hi)

/-- The ordered orbit retains the actual parent and the ordered values. -/
def OrderedOrbit (x y : OD) : Prop := ∃ g : Relabelling A,
    (W).act g (par x) = par y ∧ ∀ i, (W).act g (pts L x i) = pts L y i

/-- An orbit correspondence with one reversal of the two positions. -/
def ReversedOrbit (x y : OD) : Prop := L.size = 2 ∧ ∃ g : Relabelling A,
    (W).act g (par x) = par y ∧ ∀ i, (W).act g (pts L x i) = pts L y (reverseIndex i)

theorem same_state_orbit (x y : OD) (he : state x = state y) :
    OrderedOrbit D p hi ht hf E hE href r L x y := by
  obtain ⟨g,rfl⟩ := owner_move_of_state D p ht x y he
  exact ⟨g,(parentValue_move D p hi ht hf E hE href r g x).symm,
    fun i => (supportPoint_move D p hi ht hf L g x i).symm⟩

theorem orbit_symm (x y : OD) (h : OrderedOrbit D p hi ht hf E hE href r L x y) :
    OrderedOrbit D p hi ht hf E hE href r L y x := by
  obtain ⟨g,hp,hs⟩ := h
  exact ⟨g⁻¹,by rw [← hp,(W).inv_act],fun i => by rw [← hs i,(W).inv_act]⟩

theorem orbit_trans (x y z : OD) (h : OrderedOrbit D p hi ht hf E hE href r L x y)
    (k : OrderedOrbit D p hi ht hf E hE href r L y z) : OrderedOrbit D p hi ht hf E hE href r L x z := by
  obtain ⟨g,hp,hs⟩ := h
  obtain ⟨f,kp,ks⟩ := k
  exact ⟨f*g,by rw [(W).mul_act,hp,kp],fun i => by rw [(W).mul_act,hs i,ks i]⟩

theorem reversed_transport (x y u v : OD) (h : ReversedOrbit D p hi ht hf E hE href r L x y)
    (a : OrderedOrbit D p hi ht hf E hE href r L u x) (b : OrderedOrbit D p hi ht hf E hE href r L y v) :
    ReversedOrbit D p hi ht hf E hE href r L u v := by
  obtain ⟨hn,g,hp,hs⟩ := h
  obtain ⟨f,fp,fs⟩ := a
  obtain ⟨k,kp,ks⟩ := b
  exact ⟨hn,k*(g*f),by rw [(W).mul_act,(W).mul_act,fp,hp,kp],
    fun i => by rw [(W).mul_act,(W).mul_act,fs i,hs i,ks]⟩

/-- A reversed match necessarily has the same canonical coordinate type
    in the two different support positions. -/
theorem reversed_kind (x y : OD) (h : ReversedOrbit D p hi ht hf E hE href r L x y) (i : Fin L.size) :
    (L.read i).kind = (L.read (reverseIndex i)).kind := by
  obtain ⟨_,g,_,hs⟩ := h
  have he := hs i
  change Point.value ⟨(L.read i).kind,((pick (L.read i).kind.val).action).act g (readOwner (L.read i) p x)⟩ =
    Point.value ⟨(L.read (reverseIndex i)).kind,readOwner (L.read (reverseIndex i)) p y⟩ at he
  exact congrArg Sigma.fst (Point.value.inj he)

variable [Finite S] [DecidableEq S] [∀ t, Countable (X t)]
variable (hn : ∀ J : S → Type v, TriangleNormal A J)
variable (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include hn hh hno in
/-- Every matched pair of reduced common supports has the same ordered
    tuple or one actual two-position reversal. -/
theorem matched_ordered (x y : OD) (hp : par x = par y)
    (common : ∀ z w : OD, Refined D p E z w ↔ state z = state w ∧ ((D s).higherCut E).r z.val.1 w.val.1 ∧ Agrees L p z w)
    (redx : ReducedAt D p hi ht hf E hE href r L x) (redy : ReducedAt D p hi ht hf E hE href r L y)
    (hmatch : Matched D p E x y) : Agrees L p x y ∨
      (L.size = 2 ∧ ∀ i, pts L x i = pts L y (reverseIndex i)) := by
  have hLx := pattern_of_common D p hi E L common (state x)
  have hLy := pattern_of_common D p hi E L common (state y)
  have he := matched_equal D p hi ht hf E hE href r hn hh hno L L x y hp hLx hLy redx redy hmatch
  rcases ordered_compare (pts L x) (pts L y) L.small (antichain_injective _ redx.2) he with h | h
  · exact Or.inl ((agrees_iff_points D p hi ht hf L x y).mpr h)
  · exact Or.inr h

include hn hh hno in
/-- One matched cross-state pair decides the two ordered orbits. The
    second alternative is disjoint from the first even if the matched
    pair's readout values happen to agree only after reversal. -/
theorem orbit_dichotomy (x y : OD) (hp : par x = par y)
    (common : ∀ z w : OD, Refined D p E z w ↔ state z = state w ∧ ((D s).higherCut E).r z.val.1 w.val.1 ∧ Agrees L p z w)
    (redx : ReducedAt D p hi ht hf E hE href r L x) (redy : ReducedAt D p hi ht hf E hE href r L y)
    (hmatch : Matched D p E x y) : OrderedOrbit D p hi ht hf E hE href r L x y ∨
      (¬ OrderedOrbit D p hi ht hf E hE href r L x y ∧ ReversedOrbit D p hi ht hf E hE href r L x y) := by
  classical
  by_cases h : OrderedOrbit D p hi ht hf E hE href r L x y
  · exact Or.inl h
  · right
    refine ⟨h,?_⟩
    rcases matched_ordered D p hi ht hf E hE href r L hn hh hno x y hp common redx redy hmatch with he | ⟨hn,he⟩
    · exact (h ⟨1,by rw [(W).one_act,hp],fun i => ((W).one_act _).trans ((agrees_iff_points D p hi ht hf L x y).mp he i)⟩).elim
    · exact ⟨hn,1,by rw [(W).one_act,hp],fun i => ((W).one_act _).trans (he i)⟩

end
end NspFormalization.RelativeSupportOrbits

namespace NspFormalization.RelativeSupportOrbits
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerRootedSlices OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open RelativeSupportPattern RelativeSupportAssembly NativeBottomFamily RelativeBottomSites RelativeLowerSlices OwnerBoundedCoarsening CanonicalCutOperations Cslib.Complexity
open RelativePatternPackaging
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (D : ∀ t, Data A t) (p : ExternalPair (D s)) (hi : Infinite (X s))
variable [∀ t r, Finite (A.Colour t r)]
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
local notation "W" => OwnerSiteCoarsening.action ht hf
local notation "OD" => OwnerDomain (D s) p
local notation "ACT" => RelativeKernelGlobalization.globalAction (Data.coord (D s)) (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
variable (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) (href : Refines (D s).cut E)
variable (r : ParentRead D hi ht hf E hE href)
local notation "par" => parentValue D p hi ht hf E hE href r
local notation "pts" => supportPoint D p hi ht hf
variable (L : Pattern (D s) hi)
local notation "O" => OrderedOrbit D p hi ht hf E hE href r L
local notation "R" => ReversedOrbit D p hi ht hf E hE href r L

/-- Reversal is its own inverse, with the actual parent transported back. -/
theorem reversed_symm (x y : OD) (h : R x y) : R y x := by
  obtain ⟨hn,g,hp,hs⟩ := h
  refine ⟨hn,g⁻¹,by rw [← hp,(W).inv_act],?_⟩
  intro i
  have he := hs (reverseIndex i)
  rw [reverseIndex_involutive] at he
  rw [← he,(W).inv_act]

/-- Ordered orbit equality implies exact realization of the ordered support
    in the other state's actual parent fibre. -/
theorem orbit_realizes (x y : OD) (h : O x y) :
    ∃ z : OD, state z = state y ∧ par z = par x ∧ Agrees L p x z := by
  obtain ⟨g,hp,hs⟩ := orbit_symm D p hi ht hf E hE href r L x y h
  let z := (ACT).act g y
  refine ⟨z,?_,?_,?_⟩
  · apply (state_eq _ _).mpr
    exact (D s).coord.actionMap_preserves g y.val.1 y.val.2
  · change par ((ACT).act g y) = par x
    rw [parentValue_move]
    exact hp
  · apply (agrees_iff_points D p hi ht hf L x z).mpr
    intro i
    change pts L x i = pts L ((ACT).act g y) i
    rw [supportPoint_move]
    exact (hs i).symm

/-- Either all ordered support tuples belong to one orbit (with the
    parent retained), or their orbit distinguishes the two bits and the
    opposite orbit is obtained by reversing the two positions. -/
def OrbitAlternative : Prop :=
    (∀ x y : OD, O x y) ∨
    ((∀ x y : OD, O x y ↔ state x = state y) ∧
      ∀ x y : OD, state x ≠ state y → R x y)

/-- The comparison of two representatives determines the orbits of
    every actual site, using only real same-state transitivity. -/
theorem orbit_alternative_of_pair (x y : OD) (hx : state x = false) (hy : state y = true)
    (h : O x y ∨ (¬ O x y ∧ R x y)) : OrbitAlternative D p hi ht hf E hE href r L := by
  have same (a b : OD) (he : state a = state b) : O a b := same_state_orbit D p hi ht hf E hE href r L a b he
  have symm (a b : OD) (he : O a b) : O b a := orbit_symm D p hi ht hf E hE href r L a b he
  have trans (a b c : OD) (ha : O a b) (hb : O b c) : O a c := orbit_trans D p hi ht hf E hE href r L a b c ha hb
  have forward (a b : OD) (ha : state a = false) (hb : state b = true) (hxy : O x y) : O a b :=
    trans a y b (trans a x y (same a x (ha.trans hx.symm)) hxy) (same y b (hy.trans hb.symm))
  rcases h with h | ⟨hne,hrev⟩
  · left
    intro a b
    cases ha : state a <;> cases hb : state b
    · exact same a b (ha.trans hb.symm)
    · exact forward a b ha hb h
    · exact symm b a (forward b a hb ha h)
    · exact same a b (ha.trans hb.symm)
  · right
    have no_forward (a b : OD) (ha : state a = false) (hb : state b = true) : ¬ O a b := by
      intro hab
      exact hne (trans x b y (trans x a b (same x a (hx.trans ha.symm)) hab) (same b y (hb.trans hy.symm)))
    have reverse_forward (a b : OD) (ha : state a = false) (hb : state b = true) : R a b :=
      reversed_transport D p hi ht hf E hE href r L x y a b hrev
        (same a x (ha.trans hx.symm)) (same y b (hy.trans hb.symm))
    constructor
    · intro a b
      refine ⟨?_,same a b⟩
      intro hab
      cases ha : state a <;> cases hb : state b
      · rfl
      · exact (no_forward a b ha hb hab).elim
      · exact (no_forward b a hb ha (symm a b hab)).elim
      · rfl
    · intro a b hne'
      cases ha : state a <;> cases hb : state b
      · exact (hne' (ha.trans hb.symm)).elim
      · exact reverse_forward a b ha hb
      · exact reversed_symm D p hi ht hf E hE href r L b a (reverse_forward b a hb ha)
      · exact (hne' (ha.trans hb.symm)).elim

end
end NspFormalization.RelativeSupportOrbits

namespace NspFormalization.RelativeSupportOrbits
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerRootedSlices OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open RelativeSupportPattern RelativeSupportAssembly NativeBottomFamily RelativeBottomSites RelativeLowerSlices OwnerBoundedCoarsening CanonicalCutOperations Cslib.Complexity
open RelativePatternPackaging
open RelativeKernelGlobalization NativeSiteRecurrence RelativeSiteRecurrence
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (D : ∀ t, Data A t) (p : ExternalPair (D s)) (hi : Infinite (X s))
variable [∀ t r, Finite (A.Colour t r)]
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
local notation "OD" => OwnerDomain (D s) p
variable (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) (href : Refines (D s).cut E)
variable (r : ParentRead D hi ht hf E hE href)
local notation "par" => parentValue D p hi ht hf E hE href r
local notation "pts" => supportPoint D p hi ht hf
variable (a : X s)
local notation "H" => Data.higherCut (D s) E
local notation "owner" => Coordinate.value (Data.coord (D s)) a
local notation "LC" => classClone (Data.coord (D s)) H owner
local notation "word" => classWord H owner (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
local notation "LS" => LocalSite H owner (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
local notation "F" => RelativeKernelGlobalization.forget H owner (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
variable (within : ∀ z : FineDomain (D s) p, E.r z.val.1 z.val.2)

/-- The selected common support on the full owner domain: actual kernel,
    irredundancy in both states, and the complete ordered orbit comparison. -/
structure CommonSupport (L : Pattern (D s) hi) : Prop where
  kernel : ∀ x y : OD, Refined D p E x y ↔ state x = state y ∧ (H).r x.val.1 y.val.1 ∧ Agrees L p x y
  reduced : ∀ x : OD, ReducedAt D p hi ht hf E hE href r L x
  ordered_match : ∀ x y : OD, par x = par y → Matched D p E x y → Agrees L p x y ∨
    (L.size = 2 ∧ ∀ i, pts L x i = pts L y (reverseIndex i))
  orbits : OrbitAlternative D p hi ht hf E hE href r L

variable [Finite S] [DecidableEq S] [∀ t, Countable (X t)]
variable (hn : ∀ J : S → Type v, TriangleNormal A J)
variable (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {j : Operation X 2} (hj : ListPreserving A j) (hc : Canonical A j)
variable (hinj : ∀ t, Function.Injective ((D t).coord.induced j ()))
variable (hforest : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) j))
variable (lower : LowerAlign D E)

include hn hh hno within hj hc hinj hforest lower in
/-- Actual opposite transport and lower alignment produce a single reduced
    common support pattern and the full ordered/reversed orbit alternative.
    No existence of a matching pair or common support is postulated. -/
theorem common_of_transport (rigid : ¬ RelativeNativeTransport.MixedConstant LC word)
    (U : FinitaryImplications.Witness LC word (opposite word))
    (V : FinitaryImplications.Witness LC (opposite word) word) (hUV : FinitarySiteTransport.Conclusion U V) :
    ∃ L : Pattern (D s) hi, CommonSupport D p hi ht hf E hE href r L := by
  obtain ⟨Ls,hLs,hcommon⟩ := native_common_pattern D p hi ht hf E hE href r hn hh hno within hj hc hinj hforest lower a rigid
  obtain ⟨x,y,hx,hy,hmatch⟩ := RelativeMatchedStabilizers.opposite_match (D s).coord H
    ((D s).higherCut_invariant E href hE) owner (ownerFirst (D s) p) (ownerSecond (D s) p) (read_distinct (D s) p)
    (inside_owner (D s) p E href within) ht U V hUV false
  let x' : OD := F x
  let y' : OD := F y
  have hx' : state x' = false := (RelativeNativeTransport.forget_state (D s) p E a x).trans hx
  have hy' : state y' = true := (RelativeNativeTransport.forget_state (D s) p E a y).trans hy
  have hp : par x' = par y' := (parentValue_kernel D p hi ht hf E hE href r x' y').mpr
    ((H).iseqv.trans ((H).iseqv.symm x.val.1.property) y.val.1.property)
  have hm : Matched D p E x' y' := hmatch
  let L := Ls false
  let M := Ls true
  have common := hcommon false
  have redx : ReducedAt D p hi ht hf E hE href r L x' := (hLs false).2 x' hx'
  have redM : ReducedAt D p hi ht hf E hE href r M y' := (hLs true).2 y' hy'
  have hM : HasPattern D p hi E M (state y') := hy'.symm ▸ (hLs true).1
  have redy := (reduced_common D p hi ht hf E hE href r within hn hh hno L M x' y' hp common hM redx redM hm).2
  have red (z : OD) : ReducedAt D p hi ht hf E hE href r L z := by
    cases hz : state z
    · exact (hLs false).2 z hz
    · exact reduced_move D p hi ht hf E hE href r L y' z (hy'.trans hz.symm) redy
  refine ⟨L,common,red,?_,?_⟩
  · intro z w hp' hm'
    exact matched_ordered D p hi ht hf E hE href r L hn hh hno z w hp' common (red z) (red w) hm'
  · exact orbit_alternative_of_pair D p hi ht hf E hE href r L x' y' hx' hy'
      (orbit_dichotomy D p hi ht hf E hE href r L hn hh hno x' y' hp common redx redy hm)

variable (hre : RecurrentRanks A)
include hn hh hno within hj hc hinj hforest lower hre in
/-- Native alternatives retain the actual rigid witnesses for later finite
    globalization, unless a cyclic relative operation is already available. -/
theorem native_support_orbits : RelativeNativeTransport.CyclicTable LC word ∨
    (¬ RelativeNativeTransport.MixedConstant LC word ∧
      ∃ (U : FinitaryImplications.Witness LC word (opposite word))
        (V : FinitaryImplications.Witness LC (opposite word) word), FinitarySiteTransport.Conclusion U V ∧
        ∃ L : Pattern (D s) hi, CommonSupport D p hi ht hf E hE href r L) := by
  let : Infinite (X s) := hi
  rcases RelativeNativeTransport.native_dichotomy (D s) p E hE href a hh hn hno hre within with easy | ⟨rigid,U,V,hUV⟩
  · exact Or.inl easy
  · exact Or.inr ⟨rigid,U,V,hUV,common_of_transport D p hi ht hf E hE href r a within hn hh hno hj hc hinj hforest lower rigid U V hUV⟩

end
end NspFormalization.RelativeSupportOrbits
