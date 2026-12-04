import NspFormalization.PrependObstruction

namespace NspFormalization.OrderPlacement
universe u v a
variable {S : Type u} {X : S → Type v} {A : Palette S X}
variable {J : S → Type v} {g : Assignment J X} {α : Type a} [LinearOrder α]

/-- The different real images of one ordered fibre, with exact lists for
    membership and comparisons. A parent pin is a list to a real frame. -/
structure LocalOrder (A : Palette S X) (g : Assignment J X) (α : Type a) [LinearOrder α] where
  value : ∀ t, X t → α
  domainList : ∀ t r, J t → A.Colour t r → Prop
  lessList : ∀ t r, A.Colour t r → Prop
  reads : ∀ t r x y,
    domainByLists A g t (fun q j => domainList q t j) x →
    domainByLists A g r (fun q j => domainList q r j) y →
    (value t x < value r y ↔ lessList t r (A.colour t r x y))

namespace LocalOrder
variable (C : LocalOrder A g α)
abbrev Domain (t : S) := domainByLists A g t (fun q j => C.domainList q t j)

/-- Any participating dense real image gives the reference interface. -/
def reference (s : S) (hdense : ∀ a b : α, a < b → ∃ x, C.Domain s x ∧ a < C.value s x ∧ C.value s x < b) :
    Reference A g s α where
  value := C.value s
  domainList := fun t j => C.domainList t s j
  lessList := C.lessList s s
  reads := C.reads s s
  dense := hdense

abbrev Slot {B : Type v} (typ : B → S) (t : S) := {i : B // typ i = t}

def slot {B : Type v} (typ : B → S) (i : B) : Slot typ (typ i) := ⟨i,rfl⟩

def unpack {B : Type v} (typ : B → S) (w : Assignment (Slot typ) X) (i : B) : X (typ i) :=
  w (typ i) (slot typ i)

def pack {B : Type v} (typ : B → S) (w : ∀ i, X (typ i)) : Assignment (Slot typ) X :=
  fun _ i => i.property ▸ w i.val

@[simp] theorem unpack_pack {B : Type v} (typ : B → S) (w : ∀ i, X (typ i)) (i : B) :
    unpack typ (pack typ w) i = w i := rfl

theorem slot_finite {B : Type v} [Finite B] (typ : B → S) : FiniteFamily (Slot typ) := by
  classical
  let : Fintype B := Fintype.ofFinite B
  refine ⟨Finset.univ.toList.map (fun i => ⟨typ i,slot typ i⟩),?_⟩
  rintro ⟨t,⟨i,h⟩⟩
  subst t
  exact List.mem_map.mpr ⟨i,by simp,rfl⟩

variable {B : Type v} (typ : B → S)

def pos (w : Assignment (Slot typ) X) (i : B) := C.value (typ i) (unpack typ w i)
def InFibre (w : Assignment (Slot typ) X) : Prop := ∀ i, C.Domain (typ i) (unpack typ w i)

/-- A strong placement statement: all fine labels on the displayed tuple
    survive, not only its strict order. This can later be obtained by moving
    a real diagram over its exterior using reference brackets. -/
def Places (B : Type v) (typ : B → S) : Prop :=
  ∀ w : Assignment (Slot typ) X, C.InFibre typ w → Function.Injective (C.pos typ w) →
    ∀ lo hi : B → α, (∀ i, lo i < hi i) →
    (∀ i j, C.pos typ w i < C.pos typ w j → hi i ≤ lo j) →
    ∃ z : Assignment (Slot typ) X, C.InFibre typ z ∧ diagram A z = diagram A w ∧
      ∀ i, lo i < C.pos typ z i ∧ C.pos typ z i < hi i

/-- The colour list for different ordered values includes both signs. -/
def differentList (t r : S) (c : A.Colour t r) : Prop :=
  C.lessList t r c ∨ C.lessList r t (A.converse t r c)

theorem different_iff {t r : S} {x : X t} {y : X r} (hx : C.Domain t x) (hy : C.Domain r y) :
    C.differentList t r (A.colour t r x y) ↔ C.value t x ≠ C.value r y := by
  unfold differentList
  rw [← A.colour_converse, ← C.reads t r x y hx hy, ← C.reads r t y x hy hx]
  exact ⟨fun h => h.elim ne_of_lt ne_of_gt, lt_or_gt_of_ne⟩

/-- The fine-list witness relation for a strict display. -/
def Valid (cs : List (BinaryConstraint A (Slot typ))) (w : Assignment (Slot typ) X) : Prop :=
  C.InFibre typ w ∧ Function.Injective (C.pos typ w) ∧ ∀ c ∈ cs, c.Holds w

/-- Compile domain, distinctness and the input lists into an actual finite
    pp definition with the original frame. -/
noncomputable def ppDisplay [Finite B] (hJ : FiniteFamily J)
    (cs : List (BinaryConstraint A (Slot typ))) : PPDefinition A g (C.Valid typ cs) := by
  classical
  let : Fintype B := Fintype.ofFinite B
  let bs : List B := Finset.univ.toList
  let js := Classical.choose hJ
  have covers (i : B) : i ∈ bs := by simp [bs]
  have frames (j : Sigma J) : j ∈ js := Classical.choose_spec hJ j
  let W := FrameAnd J (Slot typ)
  let dom (j : Sigma J) (i : B) : BinaryConstraint A W :=
    ⟨j.1,typ i,.inl j.2,.inr (slot typ i),C.domainList j.1 (typ i) j.2⟩
  let neq (i j : B) : BinaryConstraint A W :=
    ⟨typ i,typ j,.inr (slot typ i),.inr (slot typ j),C.differentList (typ i) (typ j)⟩
  let ds := js.flatMap (fun j => bs.map (dom j))
  let es := bs.flatMap (fun i => (bs.filter (· != i)).map (neq i))
  let ls : List (BinaryConstraint A W) := cs.map (fun c => c.reindex (fun _ x => Sum.inr x))
  refine { Var := W
           finite := hJ.sum (slot_finite typ)
           frameVar := fun _ => Sum.inl
           terminalVar := fun _ => Sum.inr
           constraints := ds ++ es ++ ls
           correct := ?_ }
  intro w
  constructor
  · rintro ⟨hf,hi,hcs⟩
    refine ⟨withFrame g w,fun _ _ => rfl,fun _ _ => rfl,?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hc
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
        exact hf i j.1 j.2
      · obtain ⟨i,_,hj⟩ := List.mem_flatMap.mp hc
        obtain ⟨j,hmem,he⟩ := List.mem_map.mp hj
        rw [← he]
        have hn : j ≠ i := by simpa using (List.mem_filter.mp hmem).2
        exact (C.different_iff (hf i) (hf j)).mpr (fun he => hn (hi he).symm)
    · obtain ⟨d,hd,he⟩ := List.mem_map.mp hc
      rw [← he]
      exact hcs d hd
  · rintro ⟨f,hp,ht,hcs⟩
    have he : f = withFrame g w := by
      funext t x
      cases x with
      | inl x => exact hp t x
      | inr x => exact ht t x
    subst f
    have hf : C.InFibre typ w := by
      intro i t j
      exact hcs (dom ⟨t,j⟩ i) (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
        (List.mem_flatMap.mpr ⟨⟨t,j⟩,frames _,List.mem_map.mpr ⟨i,covers i,rfl⟩⟩)))))
    refine ⟨hf,?_,?_⟩
    · intro i j h
      by_contra hn
      have hm : neq i j ∈ es := List.mem_flatMap.mpr ⟨i,covers i,List.mem_map.mpr
        ⟨j,List.mem_filter.mpr ⟨covers j,by simpa using Ne.symm hn⟩,rfl⟩⟩
      exact ((C.different_iff (hf i) (hf j)).mp (hcs _ (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hm)))))) h
    · intro c hc
      exact hcs _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨c,hc,rfl⟩)))

/-- All finite list tests on the fibre now have the concrete RealDisplay
    interface, with comparisons to the same reference fibre. -/
noncomputable def display [Finite B] {s : S}
    (hdense : ∀ a b : α, a < b → ∃ x, C.Domain s x ∧ a < C.value s x ∧ C.value s x < b)
    (hJ : FiniteFamily J) (hplace : C.Places B typ)
    (cs : List (BinaryConstraint A (Slot typ))) : RealDisplay (C.reference s hdense) B (Slot typ) where
  test := {
    valid := C.Valid typ cs
    pos := C.pos typ
    distinct := fun _ h => h.2.1
    place := by
      intro w hw lo hi hn hs
      obtain ⟨z,hz,he,hints⟩ := hplace w hw.1 hw.2.1 lo hi hn hs
      refine ⟨z,⟨hz,?_,?_⟩,hints⟩
      · intro i j h
        rcases lt_trichotomy (C.pos typ w i) (C.pos typ w j) with hh | hh | hh
        · exact ((ne_of_lt (lt_of_lt_of_le (hints i).2 (le_trans (hs _ _ hh) (le_of_lt (hints j).1)))) h).elim
        · exact hw.2.1 hh
        · exact ((ne_of_gt (lt_of_lt_of_le (hints j).2 (le_trans (hs _ _ hh) (le_of_lt (hints i).1)))) h).elim
      · intro c hc
        change c.allowed (diagram A z c.s c.t c.left c.right)
        rw [he]
        exact hw.2.2 c hc }
  node i := ⟨typ i,slot typ i⟩
  value i := C.value (typ i)
  pos_eq := fun _ _ => rfl
  pp := C.ppDisplay typ hJ cs
  betweenList i j := C.lessList (typ i) (typ j)
  leftList i := C.lessList s (typ i)
  rightList i := C.lessList (typ i) s
  reads_between w z hw hz i j := C.reads _ _ _ _ (hw.1 i) (hz.1 j)
  reads_left x w hw i := C.reads _ _ _ _ x.property (hw.1 i)
  reads_right w x hw i := C.reads _ _ _ _ (hw.1 i) x.property

end LocalOrder
end NspFormalization.OrderPlacement
