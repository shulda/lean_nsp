import NspFormalization.ProjectedRigidFamilyAlignment
import NspFormalization.SupportFibreTransport

namespace NspFormalization.ProjectedRigidReferenceCyclic

noncomputable section

open AgeExtensionSchedule BinaryExtraction FinitarySiteTransport
open RelativeOperations RelativeNativeTransport Cslib.Complexity CutGeometry CoordinateForest OrbitAvoidance
open HierarchicalCopiedAge HierarchicalRankCoverage
open ProjectedSupportComparisonWitness ProjectedSupportDescent ProjectedSupportOwnerAncestry
open ProjectedBottomSites ProjectedCanonicalSupport ProjectedMixedAlgebraicity ProjectedOwnerReadout
open ProjectedRigidActualTransport ProjectedRigidCommonKernel ProjectedRigidFamilyAlignment
open ProjectedRigidLiteralAlignment TernaryObstructionTransport TransportQuotient
open SupportBooleanCode BooleanTerms
open SafeBandProjectedAge (Scheme Copy copyLanguage copy_finite projected_finite)

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable {n : (allHierarchy hom normal nonhard).Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable (ha : ExactAge (allHierarchy hom normal nonhard) P M)
variable (homM : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette I)
variable (p : Word M.palette)
variable (r : Reads (allHierarchy hom normal nonhard) P (roles (allHierarchy hom normal nonhard) P p.s p.t))
variable (hr : ∀ j, r j ≠ .real)

local notation "H" => allHierarchy hom normal nonhard
local notation "K" => unrestrictedClone M.palette
local notation "σ" => roles H P p.s p.t
local notation "site" => asSite P M p
local notation "move" => fun g x => FinitarySiteTransport.act K p (Subtype.mk g True.intro) x
local notation "readEq" => fun x y : Domain p => same H P M ha r (site x.val) (site y.val)
local notation "rev" => Reversed P M ha p r

private def readSetoid (j : Bool) : Setoid (M.Point (σ j)) :=
  Hom.kernel (ProjectedBottomSites.value H P M ha (r j))

local notation "R" => readSetoid P M ha p r

private theorem readSetoid_iff (j : Bool) (x y : M.Point (σ j)) :
    (R j).r x y ↔ agrees H P M ha (r j) x y :=
  value_eq H P M ha (r j) x y

private theorem readEq_refl (x : Domain p) : readEq x x :=
  fun j => (readSetoid_iff P M ha p r j _ _).mp ((R j).iseqv.refl _)

private theorem readEq_symm {x y : Domain p} (h : readEq x y) : readEq y x :=
  fun j => agrees_symm H P M ha (r j) _ _ (h j)

private theorem readEq_trans {x y z : Domain p} (h : readEq x y) (k : readEq y z) : readEq x z :=
  fun j => (readSetoid_iff P M ha p r j _ _).mp ((R j).iseqv.trans
    ((readSetoid_iff P M ha p r j _ _).mpr (h j))
    ((readSetoid_iff P M ha p r j _ _).mpr (k j)))

private theorem read_invariant (j : Bool) : ColourInvariant (M.colour (σ j) (σ j)) (R j) := by
  intro x y u w h
  simp only [readSetoid_iff P M ha p r]
  cases hj : r j with
  | omitted => rfl
  | real =>
    change x = y ↔ u = w
    change M.palette.colour (σ j) (σ j) x y = M.palette.colour (σ j) (σ j) u w at h
    rw [← M.palette.identity_iff _ x y,← M.palette.identity_iff _ u w,h]
  | owner d hd =>
    let q (a : M.Point (σ j)) : Part H P M d := ⟨⟨σ j,a⟩,hd⟩
    have h' : ProjectedOwnerReadout.Read H P M d (q x).val (q y).val ↔
        ProjectedOwnerReadout.Read H P M d (q u).val (q w).val := by
      unfold ProjectedOwnerReadout.Read
      dsimp only [q]
      rw [h]
    exact (owner_eq H P M ha d (q x) (q y)).trans (h'.trans (owner_eq H P M ha d (q u) (q w)).symm)

private theorem site_move (g : Relabelling M.palette) (x : Domain p) (j : Bool) :
    site ((move g x).val) j = g.forward (σ j) (site x.val j) := by cases j <;> rfl

private theorem readEq_move (g : Relabelling M.palette) {x y : Domain p} (h : readEq x y) :
    readEq (move g x) (move g y) := by
  intro j
  rw [site_move P M p,site_move P M p]
  exact (readSetoid_iff P M ha p r j _ _).mp
    ((read_invariant P M ha p r j _ _ _ _ (g.preserves _ _ _ _)).mpr
      ((readSetoid_iff P M ha p r j _ _).mpr (h j)))

private theorem rev_symm {x y : Domain p} (h : rev x y) : rev y x := by
  intro j
  obtain ⟨a,ha',b,hb,hab,hba⟩ := h (!j)
  exact ⟨b,by simpa only [Bool.not_not] using hb,a,ha',hba,hab⟩

private theorem rev_move (g : Relabelling M.palette) {x y : Domain p} (h : rev x y) :
    rev (move g x) (move g y) := by
  have move_slot (z : Domain p) (j : Bool) :
      slotAt P M ha p r (move g z) j =
        (slotAt P M ha p r z j).map ((entryAction H P M ha).act g) := by
    unfold slotAt
    rw [site_move P M p,entries_move]
  intro j
  obtain ⟨a,ha',b,hb,hab,hba⟩ := h j
  refine ⟨_,?_,_,?_,determines_move H P M ha g a b hab,determines_move H P M ha g b a hba⟩
  · rw [move_slot]
    exact List.mem_map.mpr ⟨a,ha',rfl⟩
  · rw [move_slot]
    exact List.mem_map.mpr ⟨b,hb,rfl⟩

include hr in
private theorem rev_rev {x y z : Domain p} (h : rev x y) (k : rev y z) : readEq x z := by
  intro j
  obtain ⟨a,ha',b,hb,hab,_⟩ := h j
  obtain ⟨b',hb',d,hd,hbd,_⟩ := k (!j)
  simp only [Bool.not_not] at hd
  have he : b = b' := by
    cases hj : r (!j) with
    | omitted => simp [slotAt,hj,entries] at hb
    | real => exact (hr (!j) hj).elim
    | owner e hc =>
      simp only [slotAt,hj,entries,List.mem_singleton] at hb hb'
      exact hb.trans hb'.symm
  have had := determines_trans H P M ha hab (he ▸ hbd)
  cases hj : r j with
  | omitted => simp [agrees]
  | real => exact (hr j hj).elim
  | owner e hc =>
    simp only [slotAt,hj,entries,List.mem_singleton] at ha' hd
    rw [ha',hd] at had
    exact determined_unique H P M ha _ e _ _ (fun _ hz => hz) had

private theorem rev_of_readEq {x y z : Domain p} (h : readEq x y) (k : rev y z) : rev x z := by
  intro j
  obtain ⟨a,ha',b,hb,hab,hba⟩ := k j
  have he : slotAt P M ha p r x j = slotAt P M ha p r y j :=
    entries_eq H P M ha (r j) _ _ (h j)
  exact ⟨a,he.symm ▸ ha',b,hb,hab,hba⟩

private theorem move_one (x : Domain p) : move 1 x = x := Subtype.ext rfl

private theorem move_mul (g h : Relabelling M.palette) (x : Domain p) :
    move (g * h) x = move g (move h x) := Subtype.ext rfl

private theorem move_state (g : Relabelling M.palette) (x : Domain p) :
    state (move g x) = state x := act_state K p _ _

private def Ordered (x y : Domain p) : Prop := ∃ g : Relabelling M.palette, readEq (move g x) y

local notation "O" => Ordered P M ha p r

private theorem ordered_trans {x y z : Domain p} (h : O x y) (k : O y z) : O x z := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨a,ha'⟩ := k
  refine ⟨a * g,?_⟩
  rw [move_mul P M p]
  exact readEq_trans P M ha p r (readEq_move P M ha p r a hg) ha'

private theorem ordered_symm {x y : Domain p} (h : O x y) : O y x := by
  obtain ⟨g,hg⟩ := h
  refine ⟨g⁻¹,?_⟩
  have h' := readEq_move P M ha p r g⁻¹ hg
  rw [← move_mul P M p, inv_mul_cancel, move_one P M p] at h'
  exact readEq_symm P M ha p r h'

include homM in
private theorem actual_move {x y : Domain p} (h : state x = state y) :
    ∃ g : Relabelling M.palette, move g x = y := by
  obtain ⟨g,_,hg⟩ := full_edge_transitive homM p.s p.t x.val y.val ((state_eq _ _).mp h)
  exact ⟨g,Subtype.ext hg⟩

include homM in
private theorem ordered_state {x y : Domain p} (h : state x = state y) : O x y := by
  obtain ⟨g,hg⟩ := actual_move P M homM p h
  exact ⟨g,hg.symm ▸ readEq_refl P M ha p r y⟩

include hr homM in
private theorem orbit_alternative (x₀ x₁ : Domain p) (h₀ : state x₀ = false) (h₁ : state x₁ = true)
    (h : readEq x₀ x₁ ∨ rev x₀ x₁) :
    (∀ x y, O x y) ∨
      (∀ x y, readEq x y → state x = state y) ∧
        (∀ x y, rev x y → state y = !state x) := by
  classical
  by_cases ho : O x₀ x₁
  · left
    intro x y
    cases hx : state x <;> cases hy : state y
    · exact ordered_state P M ha homM p r (hx.trans hy.symm)
    · exact ordered_trans P M ha p r (ordered_state P M ha homM p r (hx.trans h₀.symm))
        (ordered_trans P M ha p r ho (ordered_state P M ha homM p r (h₁.trans hy.symm)))
    · exact ordered_trans P M ha p r (ordered_state P M ha homM p r (hx.trans h₁.symm))
        (ordered_trans P M ha p r (ordered_symm P M ha p r ho)
          (ordered_state P M ha homM p r (h₀.trans hy.symm)))
    · exact ordered_state P M ha homM p r (hx.trans hy.symm)
  · right
    have hrev : rev x₀ x₁ := h.resolve_left (fun hs => ho ⟨1,by simpa only [move_one P M p] using hs⟩)
    have hsame (x y : Domain p) (hs : O x y) : state x = state y := by
      cases hx : state x <;> cases hy : state y
      · rfl
      · exact (ho (ordered_trans P M ha p r (ordered_state P M ha homM p r (h₀.trans hx.symm))
          (ordered_trans P M ha p r hs (ordered_state P M ha homM p r (hy.trans h₁.symm))))).elim
      · exact (ho (ordered_trans P M ha p r (ordered_state P M ha homM p r (h₀.trans hy.symm))
          (ordered_trans P M ha p r (ordered_symm P M ha p r hs)
            (ordered_state P M ha homM p r (hx.trans h₁.symm))))).elim
      · rfl
    refine ⟨fun x y hs => hsame x y ⟨1,by simpa only [move_one P M p] using hs⟩,?_⟩
    intro x y hxy
    by_contra hn
    have he : state y = state x := by
      cases hxs : state x <;> cases hys : state y
      · rfl
      · exact (hn (by simp only [hxs,hys,Bool.not_false])).elim
      · exact (hn (by simp only [hxs,hys,Bool.not_true])).elim
      · rfl
    cases hx : state x
    · obtain ⟨g,hg⟩ := actual_move P M homM p (he.trans (hx.trans h₀.symm))
      have hx' := rev_move P M ha p r g hxy
      rw [hg] at hx'
      have hs := hsame x x₁ ⟨g,rev_rev P M ha p r hr hx' hrev⟩
      exact Bool.false_ne_true (hx.symm.trans (hs.trans h₁))
    · obtain ⟨g,hg⟩ := actual_move P M homM p (he.trans (hx.trans h₁.symm))
      have hx' := rev_move P M ha p r g hxy
      rw [hg] at hx'
      have hs := hsame x x₀ ⟨g,rev_rev P M ha p r hr hx' (rev_symm P M ha p r hrev)⟩
      exact Bool.false_ne_true (h₀.symm.trans (hs.symm.trans hx))

private def realSupport (a : Domain p) : Support p where
  left := R false
  right := R true
  left_invariant := read_invariant P M ha p r false
  right_invariant := read_invariant P M ha p r true
  anchor := a.val

local notation "RS" => realSupport P M ha p r

private theorem domain_iff (a x : Domain p) : (RS a).domain x.val ↔ readEq a x := by
  constructor
  · intro h j
    cases j
    · exact (readSetoid_iff P M ha p r false _ _).mp h.1
    · exact (readSetoid_iff P M ha p r true _ _).mp h.2.1
  · intro h
    exact ⟨(readSetoid_iff P M ha p r false _ _).mpr (h false),
      (readSetoid_iff P M ha p r true _ _).mpr (h true),x.property⟩

private theorem both (a : Domain p) (onto : ∀ b : Bool, ∃ x : Domain p, state x = b)
    (horb : ∀ x y, O x y) : (RS a).Both := by
  intro b
  obtain ⟨x,hx⟩ := onto b
  obtain ⟨g,hg⟩ := horb x a
  exact ⟨(move g x).val,(domain_iff P M ha p r a _).mpr (readEq_symm P M ha p r hg),
    (move_state P M p g x).trans hx⟩

private theorem uniform (a : Domain p) (common : CommonKernel P M ha p r)
    {m : Nat} {f : Operation M.Point m} (hf : ListPreserving M.palette f) :
    (RS a).Uniform f := by
  intro es ds he hd hb
  let x (i : Fin m) : Domain p := ⟨es i,(he i).2.2⟩
  let y (i : Fin m) : Domain p := ⟨ds i,(hd i).2.2⟩
  have hk (i : Fin m) : (kernel K p).r (x i) (y i) :=
    (common _ _).mpr ⟨hb i,readEq_trans P M ha p r
      (readEq_symm P M ha p r ((domain_iff P M ha p r a (x i)).mp (he i)))
      ((domain_iff P M ha p r a (y i)).mp (hd i))⟩
  exact ((common _ _).mp (largest_preserved (act := FinitarySiteTransport.act K p) (ops := ops K p)
    (s := FinitarySiteTransport.state) m (op K p f hf) ⟨f,hf,rfl⟩ x y hk)).1

private theorem code_rule (a : Domain p) (hA : (RS a).Both) {f : Operation M.Point 3}
    (hf : ListPreserving M.palette f) {b : Op (Fin 3)} (h : Induces ((RS a).code hA) f b)
    (xs : Triple p) (hxs : ∀ i, readEq a (xs i)) :
    state (op K p f hf xs) = b (fun i => state (xs i)) := by
  let ts (i : Fin 3) := pairAssignment.{0,v,v} (xs i).val
  have ht (i : Fin 3) : ((RS a).code hA).domain (ts i) := by
    change (RS a).domain (Support.read (ts i))
    rw [show ts i = pairAssignment (xs i).val from rfl,Support.read_write]
    exact (domain_iff P M ha p r a _).mpr (hxs i)
  have he := (h ts ht).2
  change Support.bit (Support.read (evaluate (columns ts) f)) =
    b (fun i => Support.bit (Support.read (ts i))) at he
  simp only [Support.read_evaluate,ts,Support.read_write] at he
  exact he

variable [∀ c, Countable (M.Point c)]

local instance sortFinite : Finite (Copy P) := copy_finite P
local instance colourFinite (c e : Copy P) : Finite (M.palette.Colour c e) := projected_finite c.1 e.1

include hr homM in
private theorem reference_rule (common : CommonKernel P M ha p r) (a : Domain p)
    (onto : ∀ b : Bool, ∃ x : Domain p, state x = b) (horb : ∀ x y, O x y) :
    ∃ (f : Operation M.Point 3) (b : Op (Fin 3)) (hf : ListPreserving M.palette f),
      Idempotent b ∧ Cyclic b ∧ ∀ y, (readEq a y ∨ rev a y) → ∀ xs : Triple p,
        (∀ i, readEq y (xs i)) → state (op K p f hf xs) = b (fun i => state (xs i)) := by
  classical
  have hno := HierarchicalListReduction.projected_nonhard H P M ha
  have hA := both P M ha p r a onto horb
  by_cases h : ∃ d : Domain p, rev a d
  · obtain ⟨d,hd⟩ := h
    obtain ⟨g,hg⟩ := horb a d
    have hD := both P M ha p r d onto horb
    have hgd := rev_rev P M ha p r hr hd (rev_of_readEq P M ha p r
      (readEq_symm P M ha p r hg) (rev_move P M ha p r g hd))
    have hCD := SupportFibreTransport.code_transport (RS a) (RS d) hA hD g rfl rfl
      ((domain_iff P M ha p r d (move g a)).mpr (readEq_symm P M ha p r hg))
    have hDC := SupportFibreTransport.code_transport (RS d) (RS a) hD hA g rfl rfl
      ((domain_iff P M ha p r a (move g d)).mpr hgd)
    obtain ⟨f,b,hf,hA',hD',hi,hcy,_,_⟩ :=
      SupportFibreTransport.simultaneous (RS a) (RS d) hA hD g hCD hDC homM hno
        (fun _ _ hf' => uniform P M ha p r a common hf') (fun _ _ hf' => uniform P M ha p r d common hf')
    refine ⟨f,b,hf,hi,hcy,?_⟩
    intro y hy xs hxs
    rcases hy with hs | hr'
    · exact code_rule P M ha p r a hA hf hA' xs
        (fun i => readEq_trans P M ha p r hs (hxs i))
    · have hdy := rev_rev P M ha p r hr (rev_symm P M ha p r hd) hr'
      exact code_rule P M ha p r d hD hf hD' xs
        (fun i => readEq_trans P M ha p r hdy (hxs i))
  · have hJ : FiniteFamily (fun _ : Copy P => PEmpty.{v+1}) := ⟨[],fun ⟨_,x⟩ => PEmpty.elim x⟩
    obtain ⟨f,b,_,hf,hi,hb,hc⟩ := (RS a).cyclic_term hA (emptyFrame M.Point) hJ homM hno
      (fun _ _ _ _ hf' => uniform P M ha p r a common hf')
    refine ⟨f,b,hf,hb,hc,?_⟩
    intro y hy xs hxs
    have hs := hy.resolve_right (fun hr' => h ⟨y,hr'⟩)
    exact code_rule P M ha p r a hA hf hi xs (fun i => readEq_trans P M ha p r hs (hxs i))

include hr in
omit [∀ c, Countable (M.Point c)] in
private theorem move_family (horb : ∀ x y, O x y) (a : Domain p)
    (f : Operation M.Point 3) (b : Op (Fin 3)) (hf : ListPreserving M.palette f)
    (rule : ∀ y, (readEq a y ∨ rev a y) → ∀ xs : Triple p,
      (∀ i, readEq y (xs i)) → state (op K p f hf xs) = b (fun i => state (xs i)))
    (B : Finset (Triple p)) (t : Triple p) (hal : ∀ u ∈ B, Aligned P M ha p r t u) :
    Feasible p K b B := by
  classical
  choose g hg using fun i : Fin 3 => horb (t i) a
  let gs (i : Fin 3) : Action K := ⟨g i,trivial⟩
  have hff := RelativeFamilyPins.moved_allowed K hf gs
  refine ⟨RelativeFamilyPins.movedOp K f gs,hff,?_⟩
  intro u hu
  apply (hits_iff p K b hff u).mpr
  rw [RelativeFamilyPins.moved_output K p hf gs u]
  have hbits : (fun i => state (act K p (gs i) (u i))) = fun i => state (u i) :=
    funext (fun i => act_state K p (gs i) (u i))
  change _ = b (fun i => state (u i))
  rw [← hbits]
  rcases hal u hu with h | h
  · refine rule a (Or.inl (readEq_refl P M ha p r a)) _ (fun i => ?_)
    exact readEq_trans P M ha p r (readEq_symm P M ha p r (hg i))
      (readEq_move P M ha p r (g i) (h i))
  · have hrev (i : Fin 3) : rev a (move (g i) (u i)) := rev_of_readEq P M ha p r
      (readEq_symm P M ha p r (hg i)) (rev_move P M ha p r (g i) (h i))
    exact rule _ (Or.inr (hrev 0)) _
      (fun i => rev_rev P M ha p r hr (rev_symm P M ha p r (hrev 0)) (hrev i))

variable [DecidableEq (Triple p)]

include homM in
private theorem cyclic_of_aligned (b : Op (Fin 3)) (hi : Idempotent b) (hc : Cyclic b)
    (hal : ∀ B, MinimalBad p K b B → ∀ t ∈ B, ∀ u ∈ B, Aligned P M ha p r t u)
    (hfeas : ∀ (B : Finset (Triple p)) (t : Triple p), (∀ u ∈ B, Aligned P M ha p r t u) →
      Feasible p K b B) :
    CyclicTable K p := by
  have sat (B : Finset (Triple p)) : Feasible p K b B := by
    by_contra hb
    obtain ⟨C,_,hC⟩ := exists_minimal p K b B hb
    obtain ⟨t,ht,_,_,_⟩ := minimal_has_pair p K b C hC hi
    exact hC.bad (hfeas C t (hal C hC t ht))
  obtain ⟨f,hf,hall⟩ := InactiveAlignment.global_hits p b homM sat
  exact ⟨f,hf,b,hi,hc,fun z => (hits_iff p K b hf z).mp (hall z)⟩

include ha homM in
omit [DecidableEq (Triple p)] in
/-- A realized visible pair on distinct copies of infinite original sorts has
    a cyclic operation in the full ambient list-preserving clone. -/
theorem actual_cyclic (hp : Nonempty (Test p))
    (hs : Infinite (X p.s.1)) (ht : Infinite (X p.t.1)) (hne : p.s ≠ p.t)
    (hv : (∃ a : A.Colour p.s.1 p.t.1, p.first = Sum.inl a) ∧
      (∃ b : A.Colour p.s.1 p.t.1, p.second = Sum.inl b)) :
    CyclicTable K p := by
  classical
  by_contra hn
  obtain ⟨r,hr,hcommon,hred,hal⟩ := actual_family_alignment P M ha homM p hp hs ht hn hne hv
  obtain ⟨x₀,x₁,h₀,h₁,hm⟩ := actual_matched P M ha homM p hv hp hs ht hn false
  change state x₁ = true at h₁
  have horder := matched_ordered P M ha p r hr homM hcommon x₀ x₁ (hred _) (hred _) hm
  rcases orbit_alternative P M ha homM p r hr x₀ x₁ h₀ h₁ horder with hO | ⟨hId,hRev⟩
  · have onto (b : Bool) : ∃ x : Domain p, state x = b := by
      cases b
      · exact ⟨x₀,h₀⟩
      · exact ⟨x₁,h₁⟩
    obtain ⟨f,b,hf,hi,hc,hrule⟩ := reference_rule P M ha homM p r hr hcommon x₀ onto hO
    exact hn (cyclic_of_aligned P M ha homM p r b hi hc (hal b)
      (move_family P M ha p r hr hO x₀ f b hf hrule))
  · apply hn
    apply cyclic_of_aligned P M ha homM p r majority majority_idempotent majority_cyclic (hal majority)
    intro B t h
    apply RelativeFamilyPins.projection_family K p majority majority_idempotent majority_selfDual B t
    intro u hu
    rcases h u hu with he | hre
    · exact Or.inl (fun i => (hId _ _ (he i)).symm)
    · exact Or.inr (fun i => hRev _ _ (hre i))

end
end NspFormalization.ProjectedRigidReferenceCyclic
