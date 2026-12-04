import NspFormalization.ThreeLists
import NspFormalization.DiagramGlue

namespace NspFormalization.OrderPlacement.LocalOrder
universe u v a
variable {S : Type u} {X : S → Type v} {A : Palette S X}
variable {J : S → Type v} {g : Assignment J X} {α : Type a} [LinearOrder α]
variable (C : LocalOrder A g α) {ref : S}

/-- A forward fine colour actually occurring on the reference fibre. -/
def Forward (c : A.Colour ref ref) : Prop :=
  ∃ x y, C.Domain ref x ∧ C.Domain ref y ∧ C.value ref x < C.value ref y ∧ A.colour ref ref x y = c

def Fits (l r : α) (c : A.Colour ref ref) : Prop :=
  (l < r ∧ C.Forward c) ∨ (r < l ∧ C.Forward (A.converse ref ref c) ∧
    ∃ x y, A.colour ref ref x y = c)

theorem Forward.realized {c : A.Colour ref ref} (h : C.Forward c) : ∃ x y, A.colour ref ref x y = c := by
  obtain ⟨x,y,_,_,_,hc⟩ := h
  exact ⟨x,y,hc⟩

theorem Fits.realized {l r : α} {c : A.Colour ref ref} (h : C.Fits l r c) : ∃ x y, A.colour ref ref x y = c :=
  h.elim (fun h => h.2.realized C) (fun h => h.2.2)

theorem Fits.flip {l r : α} {c : A.Colour ref ref} (h : C.Fits l r c) : C.Fits r l (A.converse ref ref c) := by
  rcases h with ⟨h,hc⟩ | ⟨h,hc,hr⟩
  · refine Or.inr ⟨h,?_,?_⟩
    · rwa [DiagramGlue.converse_twice (hc.realized C)]
    · obtain ⟨x,y,hxy⟩ := hc.realized C
      exact ⟨y,x,(A.colour_converse _ _ _ _).trans (congrArg (A.converse ref ref) hxy)⟩
  · exact Or.inl ⟨h,hc⟩

theorem Fits.forward {l r : α} {c : A.Colour ref ref} (h : C.Fits l r c) (hlt : l < r) : C.Forward c :=
  h.elim (fun h => h.2) (fun h => (lt_asymm hlt h.1).elim)

theorem Fits.read {l r : α} {c : A.Colour ref ref} (h : C.Fits l r c)
    {x y : X ref} (hx : C.Domain ref x) (hy : C.Domain ref y) (hc : A.colour ref ref x y = c) :
    (C.value ref x < C.value ref y ↔ l < r) := by
  rcases h with ⟨hlt,ha⟩ | ⟨hgt,ha,_⟩
  · obtain ⟨a,b,ha,hb,hab,he⟩ := ha
    have hl := (C.reads ref ref a b ha hb).mp hab
    rw [he] at hl
    exact ⟨fun _ => hlt,fun _ => (C.reads ref ref x y hx hy).mpr (hc.symm ▸ hl)⟩
  · obtain ⟨a,b,ha,hb,hab,he⟩ := ha
    have hl := (C.reads ref ref a b ha hb).mp hab
    rw [he,← hc,← A.colour_converse] at hl
    exact ⟨fun h => (lt_asymm h ((C.reads ref ref y x hy hx).mpr hl)).elim,fun h => (lt_asymm h hgt).elim⟩

/-- Actual distinct reference points give a colour of the indicated sign. -/
theorem fits_actual {x y : X ref} (hx : C.Domain ref x) (hy : C.Domain ref y)
    {l r : α} (hne : l ≠ r) (ho : C.value ref x < C.value ref y ↔ l < r)
    (hrev : C.value ref y < C.value ref x ↔ r < l) : C.Fits l r (A.colour ref ref x y) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl ⟨h,x,y,hx,hy,ho.mpr h,rfl⟩
  · exact Or.inr ⟨h,⟨y,x,hy,hx,hrev.mpr h,A.colour_converse _ _ _ _⟩,x,y,rfl⟩

/-- Every increasing triple of realized forward colours is legal. -/
def TriangleFreedom (ref : S) : Prop := ∀ p q d : A.Colour ref ref,
  C.Forward p → C.Forward q → C.Forward d → Triangle A ref ref ref p q d

/-- The three-list lemma supplies the one-sort triangle input, assuming the
    strict spoke fibres are unbounded in the successful orientation. -/
theorem triangleFreedom_of_prepend [NoMaxOrder α] (ref : S)
    (hdense : ∀ a b : α, a < b → ∃ x, C.Domain ref x ∧ a < C.value ref x ∧ C.value ref x < b)
    (hJ : FiniteFamily J) (hplace : C.Places Three.{v} (threeTypes ref ref ref))
    (hpre : (C.reference ref hdense).PrependRule)
    (hspoke : ∀ z, C.Domain ref z → ∀ c : A.Colour ref ref, C.Forward c → C.AboveSpoke z c)
    (hcofinal : ∀ b : α, ∃ z, C.Domain ref z ∧ b < C.value ref z) : C.TriangleFreedom ref := by
  intro p q d hp hq hd
  obtain ⟨z,_,hz,_,_,_⟩ := show C.Forward p from hp
  obtain ⟨a,b,c,_,_,_,_,_,hab,hac,hbc⟩ := C.three_lists hdense hJ hplace hpre p d q z hz
    (hspoke z hz p hp) (hspoke z hz d hd) hq hcofinal
  exact ⟨a,b,c,hab,hbc,hac⟩

/-- Arbitrary consistent signs reduce to the increasing case. -/
theorem signed_triangle (h : C.TriangleFreedom ref) {l m r : α}
    {p q d : A.Colour ref ref} (hp : C.Fits l m p) (hq : C.Fits m r q) (hd : C.Fits l r d) :
    Triangle A ref ref ref p q d := by
  have p2 := DiagramGlue.converse_twice (hp.realized C)
  have q2 := DiagramGlue.converse_twice (hq.realized C)
  have d2 := DiagramGlue.converse_twice (hd.realized C)
  have hp' := hp.flip C
  have hq' := hq.flip C
  have hd' := hd.flip C
  have ne₁ : l ≠ m := hp.elim (fun h => ne_of_lt h.1) (fun h => ne_of_gt h.1)
  have ne₂ : m ≠ r := hq.elim (fun h => ne_of_lt h.1) (fun h => ne_of_gt h.1)
  have ne₃ : l ≠ r := hd.elim (fun h => ne_of_lt h.1) (fun h => ne_of_gt h.1)
  rcases lt_or_gt_of_ne ne₁ with hlm | hml
  · rcases lt_or_gt_of_ne ne₂ with hmr | hrm
    · exact h _ _ _ (hp.forward C hlm) (hq.forward C hmr) (hd.forward C (lt_trans hlm hmr))
    · rcases lt_or_gt_of_ne ne₃ with hlr | hrl
      · have ht := (h _ _ _ (hd.forward C hlr) (hq'.forward C hrm) (hp.forward C hlm)).swap23
        simpa only [q2] using ht
      · have ht := ((h _ _ _ (hd'.forward C hrl) (hp.forward C hlm) (hq'.forward C hrm)).swap12).swap23
        simpa only [d2,q2] using ht
  · rcases lt_or_gt_of_ne ne₃ with hlr | hrl
    · have ht := (h _ _ _ (hp'.forward C hml) (hd.forward C hlr) (hq.forward C (lt_trans hml hlr))).swap12
      simpa only [p2] using ht
    · rcases lt_or_gt_of_ne ne₂ with hmr | hrm
      · have ht := ((h _ _ _ (hq.forward C hmr) (hd'.forward C hrl) (hp'.forward C hml)).swap23).swap12
        simpa only [p2,d2] using ht
      · have ht := (((h _ _ _ (hq'.forward C hrm) (hp'.forward C hml) (hd'.forward C (lt_trans hrm hml))).swap12).swap23).swap12
        simpa only [p2,q2,d2] using ht

/-- An automorphism over the frame preserves membership of the fibre. -/
theorem domain_relabel (a : Relabelling A) (ha : ∀ t j, a.forward t (g t j) = g t j)
    (t : S) {x : X t} (hx : C.Domain t x) : C.Domain t (a.forward t x) := by
  intro r j
  rw [← ha r j,a.preserves]
  exact hx r j

/-- The parameter frame names the fibre. Membership can also be read from
    a pair with any actual reference representative of that parent. This
    permits moving the displayed points without fixing the naming point. -/
structure FibreLink (ref : S) where
  sameList : ∀ t, A.Colour t ref → Prop
  reads : ∀ t (x : X t) (y : X ref), C.Domain ref y →
    (C.Domain t x ↔ sameList t (A.colour t ref x y))

theorem Fits.fibre_realized {l r : α} {c : A.Colour ref ref} (h : C.Fits l r c) :
    ∃ x y, C.Domain ref x ∧ C.Domain ref y ∧ A.colour ref ref x y = c := by
  rcases h with ⟨_,h⟩ | ⟨_,h,hr⟩
  · obtain ⟨x,y,hx,hy,_,hc⟩ := h
    exact ⟨x,y,hx,hy,hc⟩
  · obtain ⟨x,y,hx,hy,_,hc⟩ := h
    refine ⟨y,x,hy,hx,?_⟩
    rw [A.colour_converse,hc,DiagramGlue.converse_twice hr]

theorem FibreLink.transfer (L : C.FibreLink ref) (a : Relabelling A)
    {t : S} {x : X t} {p : X ref} (hx : C.Domain t x) (hp : C.Domain ref p)
    (hm : C.Domain ref (a.forward ref p)) : C.Domain t (a.forward t x) := by
  apply (L.reads t _ _ hm).mpr
  rw [a.preserves]
  exact (L.reads t _ _ hp).mp hx

/-- A reference pivot and bound are both exterior to a frame point, or lie
    strictly on the same side of it in this component. -/
def SameSide (t : S) (z : X t) (x y : X ref) : Prop :=
  ¬ C.Domain t z ∨
    (C.value t z < C.value ref x ∧ C.value t z < C.value ref y) ∨
    (C.value ref x < C.value t z ∧ C.value ref y < C.value t z)

/-- The safe-menu condition in its exact two-spoke form. It is tested over
    all the real frame points and in both directions. -/
def SafeMenu (d : A.Colour ref ref) : Prop := ∀ (t : S) (z : X t) (x y : X ref),
  C.Domain ref x → C.Domain ref y → C.SameSide t z x y →
  Triangle A t ref ref (A.colour t ref z x) d (A.colour t ref z y) ∧
  Triangle A t ref ref (A.colour t ref z x) (A.converse ref ref d) (A.colour t ref z y)

def SafeMenuOver {E : S → Type v} (e : Assignment E X) (d : A.Colour ref ref) : Prop :=
  ∀ (t : S) (z : E t) (x y : X ref), C.Domain ref x → C.Domain ref y → C.SameSide t (e t z) x y →
    Triangle A t ref ref (A.colour t ref (e t z) x) d (A.colour t ref (e t z) y) ∧
    Triangle A t ref ref (A.colour t ref (e t z) x) (A.converse ref ref d) (A.colour t ref (e t z) y)

theorem SafeMenu.over {d : A.Colour ref ref} (h : C.SafeMenu d) {E : S → Type v} (e : Assignment E X) :
    C.SafeMenuOver e d := fun t z => h t (e t z)

/-- Cross edges use the safe colour in the increasing direction. -/
def safeCross (d : A.Colour ref ref) (l r : α) : A.Colour ref ref :=
  if l < r then d else A.converse ref ref d

theorem safe_fits {d : A.Colour ref ref} (hd : C.Forward d) {l r : α} (hne : l ≠ r) :
    C.Fits l r (safeCross d l r) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl ⟨h,by simpa [safeCross,h] using hd⟩
  · have hf : C.Fits r l d := Or.inl ⟨h,hd⟩
    simpa [safeCross,not_lt_of_ge (le_of_lt h)] using hf.flip C

/-- The actual pivot-moving argument. All comparisons with the fixed
    bounds hold after one real automorphism over the entire frame. -/
theorem move_reference {B D : Type v} [Finite B] [Finite D]
    {E : S → Type v} (e : Assignment E X) (hE : FiniteFamily E) (L : C.FibreLink ref)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (htri : C.TriangleFreedom ref) (d : A.Colour ref ref) (hd : C.Forward d) (hm : C.SafeMenuOver e d)
    (p : B → X ref) (q : D → X ref) (target : B → α)
    (hp : ∀ i, C.Domain ref (p i)) (hq : ∀ i, C.Domain ref (q i))
    (hpi : Function.Injective target) (hqi : Function.Injective (fun i => C.value ref (q i)))
    (horder : ∀ i j, C.value ref (p i) < C.value ref (p j) ↔ target i < target j)
    (hsep : ∀ i j, target i ≠ C.value ref (q j))
    (hside : ∀ t (x : E t) i k, C.SameSide t (e t x) (p i) (q k)) :
    ∃ a : Relabelling A, (∀ t j, a.forward t (e t j) = e t j) ∧
      ∀ i j, C.Domain ref (a.forward ref (p i)) ∧ (C.value ref (a.forward ref (p i)) < C.value ref (q j) ↔ target i < C.value ref (q j)) ∧
        (C.value ref (q j) < C.value ref (a.forward ref (p i)) ↔ C.value ref (q j) < target i) := by
  let P := Slot (fun _ : B => ref)
  let Q := Slot (fun _ : D => ref)
  let f : Assignment P X := pack (fun _ : B => ref) p
  let z : Assignment Q X := pack (fun _ : D => ref) q
  let cross (s t : S) (i : P s) (j : Q t) : A.Colour s t :=
    i.property ▸ j.property ▸ safeCross d (target i.val) (C.value ref (q j.val))
  have hx (i : B) (j : D) : C.Fits (target i) (C.value ref (q j)) (safeCross d (target i) (C.value ref (q j))) :=
    C.safe_fits hd (hsep i j)
  have real : ∀ s t i j, ∃ x y, A.colour s t x y = cross s t i j := by
    rintro s t ⟨i,hi⟩ ⟨j,hj⟩
    subst s; subst t
    exact (hx i j).realized C
  have triangles : DiagramGlue.MixedTriangles (A := A) e f z cross := by
    refine ⟨?_,?_,?_⟩
    · rintro s t r x ⟨i,hi⟩ ⟨j,hj⟩
      subst t; subst r
      have h := hm s x (p i) (q j) (hp i) (hq j) (hside _ _ _ _)
      change Triangle A s ref ref (A.colour s ref (e s x) (p i)) (safeCross d (target i) (C.value ref (q j))) (A.colour s ref (e s x) (q j))
      by_cases hlt : target i < C.value ref (q j)
      · simpa [safeCross,hlt] using h.1
      · simpa [safeCross,hlt] using h.2
    · rintro s t r ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩
      subst s; subst t; subst r
      change Triangle A ref ref ref (A.colour ref ref (p i) (p j)) (safeCross d (target j) (C.value ref (q k))) (safeCross d (target i) (C.value ref (q k)))
      by_cases he : i = j
      · subst j
        obtain ⟨a,b,hab⟩ := (hx i k).realized C
        exact ⟨a,a,b,((A.identity_iff _ _ _).mpr rfl).trans ((A.identity_iff _ _ _).mpr rfl).symm,hab,hab⟩
      · exact C.signed_triangle htri (C.fits_actual (hp i) (hp j) (fun h => he (hpi h)) (horder i j) (horder j i)) (hx j k) (hx i k)
    · rintro s t r ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩
      subst s; subst t; subst r
      change Triangle A ref ref ref (safeCross d (target i) (C.value ref (q j))) (A.colour ref ref (q j) (q k)) (safeCross d (target i) (C.value ref (q k)))
      by_cases he : j = k
      · subst k
        obtain ⟨a,b,hab⟩ := (hx i j).realized C
        exact ⟨a,b,b,hab,((A.identity_iff _ _ _).mpr rfl).trans ((A.identity_iff _ _ _).mpr rfl).symm,hab⟩
      · exact C.signed_triangle htri (hx i j) (C.fits_actual (hq j) (hq k) (fun h => he (hqi h)) Iff.rfl Iff.rfl) (hx i k)
  obtain ⟨a,ha,hc⟩ := DiagramGlue.move hE (slot_finite (fun _ : B => ref)) (slot_finite (fun _ : D => ref)) hn hh real triangles
  refine ⟨a,ha,fun i j => ?_⟩
  have he : A.colour ref ref (a.forward ref (p i)) (q j) = safeCross d (target i) (C.value ref (q j)) := hc ref ref (slot _ i) (slot _ j)
  obtain ⟨x,y,hxD,hyD,hxy⟩ := (hx i j).fibre_realized C
  have hdom : C.Domain ref (a.forward ref (p i)) := (L.reads ref _ _ (hq j)).mpr (by
    rw [he,← hxy]
    exact (L.reads ref x y hyD).mp hxD)
  refine ⟨hdom,(hx i j).read C hdom (hq j) he,?_⟩
  exact ((hx i j).flip C).read C (hq j) hdom ((A.colour_converse _ _ _ _).trans (congrArg (A.converse ref ref) he))

end NspFormalization.OrderPlacement.LocalOrder
