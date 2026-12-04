import NspFormalization.LocalOrder

namespace NspFormalization.OrderPlacement.LocalOrder
universe u v a
variable {S : Type u} {X : S → Type v} {A : Palette S X}
variable {J : S → Type v} {g : Assignment J X} {α : Type a} [LinearOrder α]
variable (C : LocalOrder A g α)

inductive Three : Type v where
  | z | x | y
  deriving DecidableEq

instance : Fintype Three.{v} := Fintype.ofList [.z,.x,.y] (by intro i; cases i <;> simp)

def threeTypes (s t r : S) : Three.{v} → S
  | .z => s
  | .x => t
  | .y => r

def threeTuple {s t r : S} (z : X s) (x : X t) (y : X r) : Assignment (Slot (threeTypes s t r)) X :=
  pack (threeTypes s t r) (fun i => match i with | .z => z | .x => x | .y => y)

theorem three_fibre {s t r : S} {z : X s} {x : X t} {y : X r}
    (hz : C.Domain s z) (hx : C.Domain t x) (hy : C.Domain r y) :
    C.InFibre (threeTypes s t r) (threeTuple z x y) := by
  intro i
  cases i <;> assumption

theorem three_distinct {s t r : S} {z : X s} {x : X t} {y : X r}
    (hzx : C.value s z ≠ C.value t x) (hzy : C.value s z ≠ C.value r y)
    (hxy : C.value t x ≠ C.value r y) :
    Function.Injective (C.pos (threeTypes s t r) (threeTuple z x y)) := by
  intro i j h
  cases i <;> cases j <;> first | rfl | exact (hzx h).elim | exact (hzy h).elim | exact (hxy h).elim | exact (hzx h.symm).elim | exact (hzy h.symm).elim | exact (hxy h.symm).elim

/-- Keep exactly the two fine colours supplied by the two witnesses. -/
def twoColours {B : Type v} {typ : B → S} (w z : Assignment (Slot typ) X) (i j : B) :
    BinaryConstraint A (Slot typ) :=
  ⟨typ i,typ j,slot typ i,slot typ j,fun c =>
    c = A.colour _ _ (unpack typ w i) (unpack typ w j) ∨ c = A.colour _ _ (unpack typ z i) (unpack typ z j)⟩

/-- One-sided spoke availability at a fixed real point. -/
def AboveSpoke {s t : S} (z : X s) (c : A.Colour s t) : Prop :=
  ∀ b : α, ∃ x : X t, C.Domain t x ∧ b < C.value t x ∧ A.colour s t z x = c

/-- The three-list triangle argument with actual typed representatives.
    Only the strict placement theorem, a common prepending orientation,
    unbounded spoke fibres and realizability of the last edge are used. -/
theorem three_lists [NoMaxOrder α] {ref s t r : S}
    (hdense : ∀ a b : α, a < b → ∃ x, C.Domain ref x ∧ a < C.value ref x ∧ C.value ref x < b)
    (hJ : FiniteFamily J) (hplace : C.Places Three.{v} (threeTypes s t r))
    (hpre : (C.reference ref hdense).PrependRule)
    (czx : A.Colour s t) (czy : A.Colour s r) (cxy : A.Colour t r)
    (z : X s) (hz : C.Domain s z) (hx : C.AboveSpoke z czx) (hy : C.AboveSpoke z czy)
    (hpair : ∃ x y, C.Domain t x ∧ C.Domain r y ∧ C.value t x < C.value r y ∧ A.colour t r x y = cxy)
    (hzray : ∀ b : α, ∃ z : X s, C.Domain s z ∧ b < C.value s z) :
    ∃ (z' : X s) (x' : X t) (y' : X r), C.Domain s z' ∧ C.Domain t x' ∧ C.Domain r y' ∧
      C.value s z' < C.value t x' ∧ C.value t x' < C.value r y' ∧
      A.colour s t z' x' = czx ∧ A.colour s r z' y' = czy ∧ A.colour t r x' y' = cxy := by
  obtain ⟨y,hyD,hzy,hczy⟩ := hy (C.value s z)
  obtain ⟨x,hxD,hyx,hczx⟩ := hx (C.value r y)
  obtain ⟨x₂,y₂,hx₂,hy₂,hxy₂,hcxy⟩ := hpair
  obtain ⟨z₂,hz₂,hyz₂⟩ := hzray (C.value r y₂)
  let typ := threeTypes.{u,v} s t r
  let w := threeTuple z x y
  let q := threeTuple z₂ x₂ y₂
  let cs : List (BinaryConstraint A (Slot typ)) := [twoColours w q .z .x,twoColours w q .z .y,twoColours w q .x .y]
  let D := C.display typ hdense hJ hplace cs
  have hw : D.test.valid w := by
    change C.Valid typ cs w
    refine ⟨C.three_fibre hz hxD hyD,C.three_distinct (ne_of_lt (lt_trans hzy hyx)) (ne_of_lt hzy) (ne_of_gt hyx),?_⟩
    intro c hc
    simp only [cs,List.mem_cons,List.mem_nil_iff,or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact Or.inl rfl
  have hq : D.test.valid q := by
    change C.Valid typ cs q
    refine ⟨C.three_fibre hz₂ hx₂ hy₂,C.three_distinct (ne_of_gt (lt_trans hxy₂ hyz₂)) (ne_of_gt hyz₂) (ne_of_lt hxy₂),?_⟩
    intro c hc
    simp only [cs,List.mem_cons,List.mem_nil_iff,or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact Or.inr rfl
  have hfirst : D.test.First w .z := by
    intro j hj
    cases j
    · exact (hj rfl).elim
    · exact lt_trans hzy hyx
    · exact hzy
  obtain ⟨a,ha,hza,hord⟩ := (C.reference ref hdense).prepend_order hpre D .z q hq ⟨w,hw,hfirst⟩
  have hzx : C.pos typ a .z < C.pos typ a .x := hza .x (by decide)
  have hzy' : C.pos typ a .z < C.pos typ a .y := hza .y (by decide)
  have hxy : C.pos typ a .x < C.pos typ a .y := (hord .x .y (by decide) (by decide)).mpr hxy₂
  change C.Valid typ cs a at ha
  let z' := unpack typ a .z
  let x' := unpack typ a .x
  let y' := unpack typ a .y
  have h1 := ha.2.2 (twoColours w q .z .x) (by simp [cs])
  have h2 := ha.2.2 (twoColours w q .z .y) (by simp [cs])
  have h3 := ha.2.2 (twoColours w q .x .y) (by simp [cs])
  change A.colour s t z' x' = A.colour s t z x ∨ A.colour s t z' x' = A.colour s t z₂ x₂ at h1
  change A.colour s r z' y' = A.colour s r z y ∨ A.colour s r z' y' = A.colour s r z₂ y₂ at h2
  change A.colour t r x' y' = A.colour t r x y ∨ A.colour t r x' y' = A.colour t r x₂ y₂ at h3
  refine ⟨z',x',y',ha.1 .z,ha.1 .x,ha.1 .y,hzx,hxy,?_,?_,?_⟩
  · rcases h1 with h | h
    · exact h.trans hczx
    · have hlt := (C.reads s t _ _ (ha.1 .z) (ha.1 .x)).mp hzx
      rw [h] at hlt
      exact (lt_asymm ((C.reads s t _ _ hz₂ hx₂).mpr hlt) (lt_trans hxy₂ hyz₂)).elim
  · rcases h2 with h | h
    · exact h.trans hczy
    · have hlt := (C.reads s r _ _ (ha.1 .z) (ha.1 .y)).mp hzy'
      rw [h] at hlt
      exact (lt_asymm ((C.reads s r _ _ hz₂ hy₂).mpr hlt) hyz₂).elim
  · rcases h3 with h | h
    · have hlt := (C.reads t r _ _ (ha.1 .x) (ha.1 .y)).mp hxy
      rw [h] at hlt
      exact (lt_asymm ((C.reads t r _ _ hxD hyD).mpr hlt) hyx).elim
    · exact h.trans hcxy

end NspFormalization.OrderPlacement.LocalOrder
