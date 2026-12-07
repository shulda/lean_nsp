import NspFormalization.RelativePatternPackaging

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
