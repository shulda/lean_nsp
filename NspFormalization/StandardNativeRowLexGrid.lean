import NspFormalization.FiniteProductRamsey
import NspFormalization.LocalOrder

namespace NspFormalization.StandardNativeRowLexGrid

universe u v a b

section Grid
variable {Q : Type a} [LinearOrder Q] {R : Type b} [LinearOrder R]

/-- Read a four-element subset in increasing order. -/
noncomputable def quadOrder (p : {s : Finset Q // s.card = 4}) : Fin 4 → Q :=
  p.val.orderEmbOfFin p.property

def quad (x y z w : Q) (i : Fin 4) : Q :=
  if i = 0 then x else if i = 1 then y else if i = 2 then z else w

private theorem quad_mono {x y z w : Q} (hxy : x < y) (hyz : y < z) (hzw : z < w) :
    StrictMono (quad x y z w) := by
  intro i j hij
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    first | omega | simpa [quad] using hxy | simpa [quad] using hyz | simpa [quad] using hzw |
      simpa [quad] using (lt_trans hxy hyz) | simpa [quad] using (lt_trans hyz hzw) |
      simpa [quad] using (lt_trans hxy (lt_trans hyz hzw))

noncomputable def quadOf (f : Fin 4 → Q) (hf : StrictMono f) : {s : Finset Q // s.card = 4} :=
  ⟨Finset.univ.image f,by rw [Finset.card_image_of_injective _ hf.injective]; simp⟩

theorem quadOrder_quadOf (f : Fin 4 → Q) (hf : StrictMono f) : quadOrder (quadOf f hf) = f := by
  symm
  exact Finset.orderEmbOfFin_unique (quadOf f hf).property
    (fun i => Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩) hf

/-- A finite family of prescribed reference points for each axis, with a
    single priority on all opposed comparisons. -/
structure Grid (j : Q → Q → R) (m : Nat) where
  first : Fin m → Q
  second : Fin m → Q
  first_mono : StrictMono first
  second_mono : StrictMono second
  separated : ∀ i k, first i < second k
  priority : Bool
  opposite : ∀ i i' k k' : Fin m, i < i' → k < k' →
    if priority then j (first i) (second k') < j (first i') (second k)
    else j (first i') (second k) < j (first i) (second k')

/-- One arity-four Ramsey application suffices for two arbitrarily large
    reference axes. -/
theorem exists_grid (j : Q → Q → R) (hinj : Function.Injective (fun p : Q × Q => j p.1 p.2))
    (large : ∀ n : Nat, ∃ s : Finset Q, s.card = n) (m : Nat) : Nonempty (Grid j m) := by
  classical
  obtain ⟨N,hN⟩ := FiniteRamsey.exists_finite_bound (C := Bool) 4 (m+m)
  obtain ⟨s,hs⟩ := large N
  let chi (p : {s : Finset Q // s.card = 4}) : Bool :=
    decide (j (quadOrder p 0) (quadOrder p 3) < j (quadOrder p 1) (quadOrder p 2))
  obtain ⟨t,_,ht,c,hc⟩ := hN.restricted s (by omega) chi
  let r : Fin (m+m) → Q := t.orderEmbOfFin ht
  have hr : StrictMono r := (t.orderEmbOfFin ht).strictMono
  let first (i : Fin m) : Q := r ⟨i.val,by omega⟩
  let second (i : Fin m) : Q := r ⟨m+i.val,by omega⟩
  have hf : StrictMono first := by
    intro i k h
    apply hr
    exact show i.val < k.val from h
  have hsec : StrictMono second := by
    intro i k h
    apply hr
    change m+i.val < m+k.val
    omega
  have hsep (i k : Fin m) : first i < second k := by
    apply hr
    change i.val < m+k.val
    omega
  refine ⟨⟨first,second,hf,hsec,hsep,c,?_⟩⟩
  intro i i' k k' hi hk
  let f := quad (first i) (first i') (second k) (second k')
  have hfm : StrictMono f := quad_mono (hf hi) (hsep i' k) (hsec hk)
  let p := quadOf f hfm
  have hp : p.val ⊆ t := by
    intro x hx
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hx
    have hl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    rcases hl with rfl | rfl | rfl | rfl <;>
      simp [f,quad] <;>
      exact t.orderEmbOfFin_mem ht _
  have he := hc p hp
  change decide (j (quadOrder p 0) (quadOrder p 3) < j (quadOrder p 1) (quadOrder p 2)) = c at he
  rw [quadOrder_quadOf f hfm] at he
  simp [f,quad] at he
  have hne : j (first i) (second k') ≠ j (first i') (second k) := by
    intro e
    have ep : (first i,second k') = (first i',second k) := hinj e
    have h := congrArg Prod.fst ep
    exact (ne_of_lt (hf hi)) h
  cases c with
  | false =>
    simp only [Bool.false_eq_true,ite_false,decide_eq_false_iff_not] at he ⊢
    exact lt_of_le_of_ne (le_of_not_gt he) (Ne.symm hne)
  | true =>
    simpa using he

/-- Finite reference sets of every size need only a nonempty order with no
    largest point. -/
theorem arbitrarily_large [Nonempty Q] [NoMaxOrder Q] (n : Nat) :
    ∃ s : Finset Q, s.card = n := by
  classical
  induction n with
  | zero => exact ⟨∅,rfl⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := ih
    by_cases hn : s.Nonempty
    · obtain ⟨x,hx⟩ := exists_gt (s.max' hn)
      have hnot : x ∉ s := fun h => (not_lt_of_ge (Finset.le_max' s x h)) hx
      exact ⟨insert x s,by rw [Finset.card_insert_of_notMem hnot,hs]⟩
    · have he := Finset.not_nonempty_iff_eq_empty.mp hn
      have hz : n = 0 := hs.symm.trans (by rw [he]; rfl)
      rw [hz]
      exact ⟨{Classical.choice (inferInstance : Nonempty Q)},by simp⟩

/-- Consecutive pairs of reference positions supply disjoint intervals. -/
def lowIndex {m : Nat} (i : Fin m) : Fin (m+m) := ⟨2*i.val,by omega⟩
def highIndex {m : Nat} (i : Fin m) : Fin (m+m) := ⟨2*i.val+1,by omega⟩

theorem interval_nonempty {m : Nat} {xs : Fin (m+m) → Q} (h : StrictMono xs) (i : Fin m) :
    xs (lowIndex i) < xs (highIndex i) := h (by change 2*i.val < 2*i.val+1; omega)

theorem interval_order {m : Nat} {xs : Fin (m+m) → Q} (h : StrictMono xs) {i j : Fin m} (hij : i < j) :
    xs (highIndex i) < xs (lowIndex j) := by
  apply h
  change 2*i.val+1 < 2*j.val
  omega

/-- Every selected interval is contained between the two extreme reference
    points, including the case of just one interval. -/
theorem interval_envelope {m : Nat} {xs : Fin (m+m) → Q} (h : StrictMono xs) (i : Fin m) :
    xs ⟨0,by have := i.isLt; omega⟩ ≤ xs (lowIndex i) ∧ xs (highIndex i) ≤ xs ⟨m+m-1,by have := i.isLt; omega⟩ := by
  refine ⟨h.monotone ?_,h.monotone ?_⟩
  · change 0 ≤ 2*i.val; omega
  · change 2*i.val+1 ≤ m+m-1; omega

end Grid

section Actual
open OrderPlacement OrderPlacement.LocalOrder BinaryExtraction
variable {S : Type u} {X : S → Type v} {A : Palette S X}
variable {J : S → Type v} {e : Assignment J X} {Q : Type a} [LinearOrder Q]
variable (L : LocalOrder A e Q) (f : Operation X 2)

/-- Only positive membership in the selected actual fibre is required.
    The operation is still defined on all original sorts. -/
def FibreClosed : Prop := ∀ s (x y : X s), L.Domain s x → L.Domain s y →
  L.Domain s (f s (two x y))


/-- Preservation of weak order between actual points of any two participating
    images, by the complement of the reversed strict list. -/
theorem read_le (hf : ListPreserving A f) (hc : FibreClosed L f) {s t : S} {x x' : X s} {y y' : X t}
    (hx : L.Domain s x) (hx' : L.Domain s x') (hy : L.Domain t y) (hy' : L.Domain t y')
    (h : L.value s x ≤ L.value t y) (h' : L.value s x' ≤ L.value t y') :
    L.value s (f s (two x x')) ≤ L.value t (f t (two y y')) := by
  have hl := (listPreserving_iff f).mp hf t s (fun c => ¬ L.lessList t s c)
    (two y y') (two x x') (by
      intro i
      rcases fin2_cases i with rfl | rfl
      · simpa only [two_zero] using fun hlt => (not_lt_of_ge h) ((L.reads t s y x hy hx).mpr hlt)
      · simpa only [two_one] using fun hlt => (not_lt_of_ge h') ((L.reads t s y' x' hy' hx').mpr hlt))
  exact le_of_not_gt (fun hlt => hl ((L.reads t s _ _ (hc t y y' hy hy') (hc s x x' hx hx')).mp hlt))

/-- All representatives of the same two chart values have the same output
    value, also across real sorts. -/
theorem read_eq (hf : ListPreserving A f) (hc : FibreClosed L f) {s t : S} {x x' : X s} {y y' : X t}
    (hx : L.Domain s x) (hx' : L.Domain s x') (hy : L.Domain t y) (hy' : L.Domain t y')
    (h : L.value s x = L.value t y) (h' : L.value s x' = L.value t y') :
    L.value s (f s (two x x')) = L.value t (f t (two y y')) :=
  le_antisymm (read_le L f hf hc hx hx' hy hy' h.le h'.le)
    (read_le L f hf hc hy hy' hx hx' h.ge h'.ge)

/-- Values represented in the chosen actual reference sort. The completion
    may contain cuts without real representatives. -/
def RefValue (s : S) := {q : Q // ∃ x : X s, L.Domain s x ∧ L.value s x = q}

noncomputable instance (s : S) : LinearOrder (RefValue L s) :=
  inferInstanceAs (LinearOrder {q : Q // ∃ x : X s, L.Domain s x ∧ L.value s x = q})

noncomputable def refPoint {s : S} (x : RefValue L s) : X s := Classical.choose x.property

theorem refPoint_domain {s : S} (x : RefValue L s) : L.Domain s (refPoint L x) :=
  (Classical.choose_spec x.property).1

theorem refPoint_value {s : S} (x : RefValue L s) : L.value s (refPoint L x) = x.val :=
  (Classical.choose_spec x.property).2

/-- Read the actual binary operation at reference values, not at arbitrary
    cuts of the completion. -/
noncomputable def refOutput (s : S) (x y : RefValue L s) : Q :=
  L.value s (f s (two (refPoint L x) (refPoint L y)))

theorem refOutput_eq (hf : ListPreserving A f) (hc : FibreClosed L f) {r s : S} {x y : X s} (hx : L.Domain s x) (hy : L.Domain s y)
    (a b : RefValue L r) (ha : L.value s x = a.val) (hb : L.value s y = b.val) :
    L.value s (f s (two x y)) = refOutput L f r a b := by
  exact read_eq L f hf hc hx hy (refPoint_domain L a) (refPoint_domain L b)
    (ha.trans (refPoint_value L a).symm) (hb.trans (refPoint_value L b).symm)

/-- Obtain arbitrary finite reference grids using only density of actual
    reference representatives in the ordered completion. -/
theorem ref_grid [Nonempty Q] [NoMaxOrder Q] (r : S)
    (dense : ∀ l h : Q, l < h → ∃ x, L.Domain r x ∧ l < L.value r x ∧ L.value r x < h)
    (hinj : Function.Injective (fun p : RefValue L r × RefValue L r => refOutput L f r p.1 p.2))
    (m : Nat) : Nonempty (Grid (refOutput L f r) m) := by
  have later (a : Q) : ∃ b : RefValue L r, a < b.val := by
    obtain ⟨b,hb⟩ := exists_gt a
    obtain ⟨x,hx,hl,_⟩ := dense a b hb
    exact ⟨⟨L.value r x,x,hx,rfl⟩,hl⟩
  let : Nonempty (RefValue L r) := ⟨Classical.choose (later (Classical.choice (inferInstance : Nonempty Q)))⟩
  let : NoMaxOrder (RefValue L r) := ⟨fun a => by
    obtain ⟨b,hb⟩ := later a.val
    exact ⟨b,hb⟩⟩
  exact exists_grid (refOutput L f r) hinj arbitrarily_large m

/-- Bound two actual outputs using the two reference corners. This transfers
    priority to points in different participating real images, without any
    surjectivity of one reference image onto the others. -/
theorem corner_bound (hf : ListPreserving A f) (hc : FibreClosed L f) {r s t : S} {x x' : X s} {y y' : X t}
    (hx : L.Domain s x) (hx' : L.Domain s x') (hy : L.Domain t y) (hy' : L.Domain t y')
    (a a' b b' : RefValue L r)
    (h1 : L.value s x ≤ a.val) (h2 : L.value s x' ≤ b'.val)
    (h3 : a'.val ≤ L.value t y) (h4 : b.val ≤ L.value t y')
    (hcorner : refOutput L f r a b' < refOutput L f r a' b) :
    L.value s (f s (two x x')) < L.value t (f t (two y y')) := by
  have hl := read_le L f hf hc hx hx' (refPoint_domain L a) (refPoint_domain L b')
    (h1.trans_eq (refPoint_value L a).symm) (h2.trans_eq (refPoint_value L b').symm)
  have hr := read_le L f hf hc (refPoint_domain L a') (refPoint_domain L b) hy hy'
    ((refPoint_value L a').le.trans h3) ((refPoint_value L b).le.trans h4)
  exact lt_of_le_of_lt hl (lt_of_lt_of_le hcorner hr)

/-- A strict chosen output on opposite strict input signs must use precisely
    the first fine colour, not just its sign. -/
theorem opposed_colour (hf : ListPreserving A f) (hc : FibreClosed L f) {s t : S} {x x' : X s} {y y' : X t}
    (hx : L.Domain s x) (hx' : L.Domain s x') (hy : L.Domain t y) (hy' : L.Domain t y')
    (hsecond : L.value t y' < L.value s x')
    (hout : L.value s (f s (two x x')) < L.value t (f t (two y y'))) :
    A.colour s t (f s (two x x')) (f t (two y y')) = A.colour s t x y := by
  rcases output_choice hf (x,y) (x',y') with h | h
  · exact h
  · exfalso
    have hl := (L.reads s t _ _ (hc s x x' hx hx') (hc t y y' hy hy')).mp hout
    change A.colour s t (f s (two x x')) (f t (two y y')) = A.colour s t x' y' at h
    rw [h] at hl
    exact lt_asymm hsecond ((L.reads s t x' y' hx' hy').mpr hl)

/-- If all four values are in the reference image, an injective induced
    binary operation breaks a first tie by the second strict sign. -/
theorem break_tie (hf : ListPreserving A f) (hc : FibreClosed L f) {r s t : S} {x x' : X s} {y y' : X t}
    (hx : L.Domain s x) (hx' : L.Domain s x') (hy : L.Domain t y) (hy' : L.Domain t y')
    (a b c : RefValue L r)
    (h1 : L.value s x = a.val) (h2 : L.value t y = a.val)
    (h3 : L.value s x' = b.val) (h4 : L.value t y' = c.val) (hbc : b < c)
    (hinj : Function.Injective (fun p : RefValue L r × RefValue L r => refOutput L f r p.1 p.2)) :
    L.value s (f s (two x x')) < L.value t (f t (two y y')) := by
  have hle := read_le L f hf hc hx hx' hy hy' (h1.trans h2.symm).le
    (h3.le.trans ((show b.val ≤ c.val from hbc.le).trans h4.ge))
  apply lt_of_le_of_ne hle
  intro he
  have hleft := refOutput_eq L f hf hc hx hx' a b h1 h3
  have hright := refOutput_eq L f hf hc hy hy' a c h2 h4
  have ep : (a,b) = (a,c) := hinj (hleft.symm.trans (he.trans hright))
  exact (ne_of_lt hbc) (congrArg Prod.snd ep)

/-- The selected first-axis intervals dominate the entire secondary axis. -/
theorem first_axis (hf : ListPreserving A f) (hc : FibreClosed L f) {r s t : S}
    {x x' : X s} {y y' : X t}
    (hx : L.Domain s x) (hx' : L.Domain s x') (hy : L.Domain t y) (hy' : L.Domain t y')
    {m : Nat} (G : Grid (refOutput L f r) (m+m)) (hG : G.priority = true)
    (i j : Fin m) (hij : i < j)
    (h1 : L.value s x ≤ (G.first (highIndex i)).val)
    (h2 : L.value s x' ≤ (G.second ⟨m+m-1,by omega⟩).val)
    (h3 : (G.first (lowIndex j)).val ≤ L.value t y)
    (h4 : (G.second ⟨0,by omega⟩).val ≤ L.value t y') :
    L.value s (f s (two x x')) < L.value t (f t (two y y')) := by
  have hidx : highIndex i < lowIndex j := by
    change 2*i.val+1 < 2*j.val; omega
  have hex : (⟨0,by omega⟩ : Fin (m+m)) < ⟨m+m-1,by omega⟩ := by
    change 0 < m+m-1; omega
  have h := G.opposite _ _ _ _ hidx hex
  rw [hG] at h
  exact corner_bound L f hf hc hx hx' hy hy' _ _ _ _ h1 h2 h3 h4 h

/-- If the Ramsey colour selects the second axis, use the same corner
    argument with the input witnesses transposed. -/
theorem second_axis (hf : ListPreserving A f) (hc : FibreClosed L f) {r s t : S}
    {x x' : X s} {y y' : X t}
    (hx : L.Domain s x) (hx' : L.Domain s x') (hy : L.Domain t y) (hy' : L.Domain t y')
    {m : Nat} (G : Grid (refOutput L f r) (m+m)) (hG : G.priority = false)
    (i j : Fin m) (hij : i < j)
    (h1 : L.value s x ≤ (G.first ⟨m+m-1,by omega⟩).val)
    (h2 : L.value s x' ≤ (G.second (highIndex i)).val)
    (h3 : (G.first ⟨0,by omega⟩).val ≤ L.value t y)
    (h4 : (G.second (lowIndex j)).val ≤ L.value t y') :
    L.value s (f s (two x x')) < L.value t (f t (two y y')) := by
  have hidx : highIndex i < lowIndex j := by
    change 2*i.val+1 < 2*j.val; omega
  have hex : (⟨0,by omega⟩ : Fin (m+m)) < ⟨m+m-1,by omega⟩ := by
    change 0 < m+m-1; omega
  have h := G.opposite _ _ _ _ hex hidx
  rw [hG] at h
  exact corner_bound L f hf hc hx hx' hy hy' _ _ _ _ h1 h2 h3 h4 h

end Actual
end NspFormalization.StandardNativeRowLexGrid
