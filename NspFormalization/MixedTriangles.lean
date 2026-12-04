import NspFormalization.MultiGapPlacement

namespace NspFormalization.OrderPlacement.LocalOrder
universe u v a
variable {S : Type u} {X : S → Type v} {A : Palette S X}
variable {J : S → Type v} {g : Assignment J X} {α : Type a} [LinearOrder α] [DenselyOrdered α]
variable (C : LocalOrder A g α) {ref : S}

omit [DenselyOrdered α] in
private theorem finite_enclose [NoMinOrder α] [NoMaxOrder α] [Nonempty α] (xs : List α) :
    ∃ l r : α, ∀ x ∈ xs, l < x ∧ x < r := by
  induction xs with
  | nil => obtain ⟨a⟩ := ‹Nonempty α›; exact ⟨a,a,by simp⟩
  | cons x xs ih =>
    obtain ⟨l,r,h⟩ := ih
    obtain ⟨l',hl⟩ := exists_lt (min l x)
    obtain ⟨r',hr⟩ := exists_gt (max r x)
    refine ⟨l',r',?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨lt_of_lt_of_le hl (min_le_right _ _),lt_of_le_of_lt (le_max_right _ _) hr⟩
    · exact ⟨lt_of_lt_of_le hl (le_trans (min_le_left _ _) (le_of_lt (h y hy).1)),
        lt_of_le_of_lt (le_trans (le_of_lt (h y hy).2) (le_max_left _ _)) hr⟩

/-- With no physical frame inside the component, one-sort triangle freedom
    already gives placement of arbitrary strict mixed-sort diagrams.
    No safe-menu or mixed triangle-freedom premise is required here. -/
theorem places_unframed [NoMinOrder α] [NoMaxOrder α] {B : Type v} [Finite B]
    (typ : B → S) (L : C.FibreLink ref)
    (hn : ∀ F : S → Type v, TriangleNormal A F)
    (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (htri : C.TriangleFreedom ref) (d : A.Colour ref ref) (hd : C.Forward d)
    (hdense : ∀ l r : α, l < r → ∃ x, C.Domain ref x ∧ l < C.value ref x ∧ C.value ref x < r) :
    C.Places B typ := by
  classical
  intro w hw hi lo up hne hord
  by_cases hb : Nonempty B
  · let : Nonempty α := ⟨C.pos typ w (Classical.choice hb)⟩
    let : Fintype B := Fintype.ofFinite B
    let bs : List B := Finset.univ.toList
    let xs := bs.map (C.pos typ w) ++ bs.map lo ++ bs.map up
    obtain ⟨l,r,h⟩ := finite_enclose xs
    have hl (i : B) : l < C.pos typ w i ∧ C.pos typ w i < r := h _ (by simp [xs,bs])
    have hlo (i : B) : l < lo i ∧ lo i < r := h _ (by simp [xs,bs])
    have hhi (i : B) : l < up i ∧ up i < r := h _ (by simp [xs,bs])
    let E : S → Type v := fun _ => ULift.{v} Empty
    let e : Assignment E X := fun _ x => nomatch x.down
    have hE : FiniteFamily E := ⟨[],by rintro ⟨t,⟨x⟩⟩; cases x⟩
    have hm : C.SafeMenuOver e d := by intro t x; cases x.down
    obtain ⟨a,_,ha⟩ := C.place_in_gap e hE L hn hh htri d hd hm hdense typ (unpack typ w)
      (fun i => i) (C.pos typ w) hw (fun _ => rfl) hi l r lo up hl
      (fun i => ⟨le_of_lt (hlo i).1,hne i,le_of_lt (hhi i).2⟩) hord (by intro t x; cases x.down)
    refine ⟨fun s x => a.forward s (w s x),fun i => (ha i).1,?_,fun i => (ha i).2⟩
    funext s t x y
    exact a.preserves s t _ _
  · exact ⟨w,hw,rfl,fun i => (hb ⟨i⟩).elim⟩

/-- A fine colour actually realized in the forward direction between two
    possibly different images in the common ordered fibre. -/
def MixedForward (s t : S) (c : A.Colour s t) : Prop :=
  ∃ x y, C.Domain s x ∧ C.Domain t y ∧ C.value s x < C.value t y ∧ A.colour s t x y = c

/-- The non-circular mixed three-value theorem: use one-sort freedom for
    the reference brackets, then three lists on the resulting mixed test. -/
theorem mixed_triangles_of_reference [NoMinOrder α] [NoMaxOrder α]
    (L : C.FibreLink ref) (hn : ∀ F : S → Type v, TriangleNormal A F)
    (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (htri : C.TriangleFreedom ref) (d : A.Colour ref ref) (hd : C.Forward d)
    (hdense : ∀ l r : α, l < r → ∃ x, C.Domain ref x ∧ l < C.value ref x ∧ C.value ref x < r)
    (hJ : FiniteFamily J) (hpre : (C.reference ref hdense).PrependRule)
    (hspoke : ∀ s t (z : X s), C.Domain s z → ∀ c : A.Colour s t, C.MixedForward s t c → C.AboveSpoke z c)
    (hcofinal : ∀ s b, (∃ x, C.Domain s x) → ∃ z, C.Domain s z ∧ b < C.value s z)
    {s t r : S} {p : A.Colour s t} {q : A.Colour t r} {c : A.Colour s r}
    (hp : C.MixedForward s t p) (hq : C.MixedForward t r q) (hc : C.MixedForward s r c) :
    Triangle A s t r p q c := by
  obtain ⟨z,_,hz,_,_,_⟩ := show C.MixedForward s t p from hp
  obtain ⟨x,y,z',_,_,_,_,_,hxy,hxz,hyz⟩ := C.three_lists hdense hJ
    (C.places_unframed (threeTypes s t r) L hn hh htri d hd hdense) hpre p c q z hz
    (hspoke s t z hz p hp) (hspoke s r z hz c hc) hq (fun b => hcofinal s b ⟨z,hz⟩)
  exact ⟨x,y,z',hxy,hyz,hxz⟩

end NspFormalization.OrderPlacement.LocalOrder
