import NspFormalization.CoordinateCharts
import NspFormalization.BooleanTerms

namespace NspFormalization.ResetThreeTests

universe u v w k l
variable {S : Type u} {X : S → Type v} {A : Palette S X}
variable {s t : S}

/-- Three entries in their actual order. -/
def triple {α : Type k} (a b c : α) : Fin 3 → α :=
  Fin.cases a (Fin.cases b (fun _ => c))

@[simp] theorem triple_zero {α : Type k} (a b c : α) : triple a b c 0 = a := rfl
@[simp] theorem triple_one {α : Type k} (a b c : α) : triple a b c 1 = b := rfl
@[simp] theorem triple_two {α : Type k} (a b c : α) : triple a b c 2 = c := rfl

def Rotations {α : Type k} (a b : α) (word : Fin 3 → α) : Prop :=
  word = triple a a b ∨ word = triple a b a ∨ word = triple b a a

def Word (x y : Power X 3 s) : Fin 3 → A.Colour s s :=
  fun i => A.colour s s (x i) (y i)

def Inside (P : X s → Prop) (x : Power X 3 s) : Prop := ∀ i, P (x i)

def State (z : X t) (p : A.Colour s t) (x : Power X 3 s) : Prop :=
  ∀ i, A.colour s t (x i) z = p

/-- Each of the two covered colours can be followed in either direction
    with the same anchor, without leaving the selected class. -/
structure Steps (P : X s → Prop) (z : X t) (p : A.Colour s t)
    (a b : A.Colour s s) : Prop where
  forward : ∀ r, r = a ∨ r = b → ∀ x, P x → A.colour s t x z = p →
    ∃ y, P y ∧ A.colour s s x y = r ∧ A.colour s t y z = p
  backward : ∀ r, r = a ∨ r = b → ∀ x, P x → A.colour s t x z = p →
    ∃ y, P y ∧ A.colour s s y x = r ∧ A.colour s t y z = p

/-- The finite-test hypothesis for one relative operation. It requests a
    single ambient witness on the four tuples, not a globally canonical
    ambient operation. -/
def Simulation (P : X s → Prop) (a b d : A.Colour s s) : Prop :=
  ∀ x y v w : Power X 3 s,
    Inside P x → Inside P y → Inside P v → Inside P w →
    Rotations a b (Word (A := A) x y) → Rotations a b (Word (A := A) y v) →
    Rotations a b (Word (A := A) v w) →
    ∃ f : Operation X 3, ListPreserving A f ∧
      P (f s x) ∧ P (f s y) ∧ P (f s v) ∧ P (f s w) ∧
      A.colour s s (f s x) (f s y) = d ∧
      A.colour s s (f s y) (f s v) = d ∧ A.colour s s (f s v) (f s w) = d

/-- The actual local mixed menu in a fixed class, with unrestricted real
    anchors of the indicated sort. -/
def Menu (P : X s → Prop) (p q : A.Colour s t) (r : A.Colour s s) : Prop :=
  ∃ x y : X s, ∃ z : X t, P x ∧ P y ∧ A.colour s s x y = r ∧
    A.colour s t x z = p ∧ A.colour s t y z = q

private theorem word_triple (x₀ x₁ x₂ y₀ y₁ y₂ : X s) :
    Word (A := A) (triple x₀ x₁ x₂) (triple y₀ y₁ y₂) =
      triple (A.colour s s x₀ y₀) (A.colour s s x₁ y₁) (A.colour s s x₂ y₂) := by
  funext i
  rcases BooleanTerms.fin3_cases i with rfl | rfl | rfl <;> rfl

private theorem inside_triple {P : X s → Prop} {x y z : X s} (hx : P x) (hy : P y) (hz : P z) :
    Inside P (triple x y z) := by
  intro i
  rcases BooleanTerms.fin3_cases i with rfl | rfl | rfl
  · exact hx
  · exact hy
  · exact hz

private theorem state_triple {z : X t} {p : A.Colour s t} {x y v : X s}
    (hx : A.colour s t x z = p) (hy : A.colour s t y z = p) (hv : A.colour s t v z = p) :
    State (A := A) z p (triple x y v) := by
  intro i
  rcases BooleanTerms.fin3_cases i with rfl | rfl | rfl
  · exact hx
  · exact hy
  · exact hv

private theorem output_state {f : Operation X 3} (hf : ListPreserving A f)
    {z : X t} {x : Power X 3 s} {p q : A.Colour s t}
    (h : ∀ i, A.colour s t (x i) z = p ∨ A.colour s t (x i) z = q) :
    A.colour s t (f s x) (f t (diagonal z)) = p ∨
    A.colour s t (f s x) (f t (diagonal z)) = q := by
  obtain ⟨i,hi⟩ := hf (⟨s,x⟩,⟨t,diagonal z⟩)
  exact (h i).elim (fun h' => Or.inl (hi.trans h')) (fun h' => Or.inr (hi.trans h'))

private theorem output_uniform {f : Operation X 3} (hf : ListPreserving A f)
    {z : X t} {x : Power X 3 s} {p : A.Colour s t} (h : State (A := A) z p x) :
    A.colour s t (f s x) (f t (diagonal z)) = p := by
  obtain ⟨i,hi⟩ := hf (⟨s,x⟩,⟨t,diagonal z⟩)
  exact hi.trans (h i)

/-- A three-step path of ternary tuples uses a switching edge in exactly
    one coordinate at each step. The other coordinates use covered edges
    inside their current state. -/
theorem tests {P : X s → Prop} {a b r : A.Colour s s} {p q : A.Colour s t}
    {x y : X s} {z : X t} (hx : P x) (hy : P y)
    (hr : A.colour s s x y = r) (hp : A.colour s t x z = p) (hq : A.colour s t y z = q)
    (hab : r = a ∨ r = b) (sp : Steps P z p a b) (sq : Steps P z q a b) :
    ∃ x₀ x₁ x₂ x₃ : Power X 3 s,
      Inside P x₀ ∧ Inside P x₁ ∧ Inside P x₂ ∧ Inside P x₃ ∧
      Rotations a b (Word (A := A) x₀ x₁) ∧ Rotations a b (Word (A := A) x₁ x₂) ∧
      Rotations a b (Word (A := A) x₂ x₃) ∧ State (A := A) z p x₀ ∧ State (A := A) z q x₃ ∧
      (∀ i, A.colour s t (x₁ i) z = p ∨ A.colour s t (x₁ i) z = q) ∧
      (∀ i, A.colour s t (x₂ i) z = p ∨ A.colour s t (x₂ i) z = q) := by
  have hchoose : ∃ u v : A.Colour s s, (u = a ∨ u = b) ∧ (v = a ∨ v = b) ∧
      Rotations a b (triple r v u) ∧ Rotations a b (triple u r v) ∧
      Rotations a b (triple v u r) := by
    rcases hab with ha | hb
    · rw [ha]
      exact ⟨a,b,Or.inl rfl,Or.inr rfl,Or.inr (Or.inl rfl),Or.inl rfl,Or.inr (Or.inr rfl)⟩
    · rw [hb]
      exact ⟨a,a,Or.inl rfl,Or.inl rfl,Or.inr (Or.inr rfl),Or.inr (Or.inl rfl),Or.inl rfl⟩
  obtain ⟨u,v,hu,hv,rot₀,rot₁,rot₂⟩ := hchoose
  obtain ⟨y₁,hy₁,cy₁,sy₁⟩ := sq.forward u hu y hy hq
  obtain ⟨y₂,hy₂,cy₂,sy₂⟩ := sq.forward v hv y₁ hy₁ sy₁
  obtain ⟨x₁,hx₁,cx₁,sx₁⟩ := sp.backward v hv x hx hp
  obtain ⟨y₃,hy₃,cy₃,sy₃⟩ := sq.forward u hu y hy hq
  obtain ⟨x₂,hx₂,cx₂,sx₂⟩ := sp.backward v hv x hx hp
  obtain ⟨x₃,hx₃,cx₃,sx₃⟩ := sp.backward u hu x₂ hx₂ sx₂
  refine ⟨triple x x₁ x₃,triple y x x₂,triple y₁ y x,triple y₂ y₃ y,
    inside_triple hx hx₁ hx₃,inside_triple hy hx hx₂,inside_triple hy₁ hy hx,
    inside_triple hy₂ hy₃ hy,?_,?_,?_,state_triple hp sx₁ sx₃,state_triple sy₂ sy₃ hq,?_,?_⟩
  · rwa [word_triple,hr,cx₁,cx₃]
  · rwa [word_triple,cy₁,hr,cx₂]
  · rwa [word_triple,cy₂,cy₃,hr]
  · intro i
    rcases BooleanTerms.fin3_cases i with rfl | rfl | rfl
    · exact Or.inr hq
    · exact Or.inl hp
    · exact Or.inl sx₂
  · intro i
    rcases BooleanTerms.fin3_cases i with rfl | rfl | rfl
    · exact Or.inr sy₁
    · exact Or.inr hq
    · exact Or.inl hp

/-- The common output of the rotations belongs to every menu that meets
    the two input colours. The ambient witness can vary between menus. -/
theorem common_output {P : X s → Prop} {a b d r : A.Colour s s} {p q : A.Colour s t}
    (sim : Simulation (A := A) P a b d) (hr : r = a ∨ r = b)
    (hm : Menu P p q r) (step : ∀ z, Steps P z p a b ∧ Steps P z q a b) : Menu P p q d := by
  obtain ⟨x,y,z,hx,hy,hc,hp,hq⟩ := hm
  obtain ⟨u₀,u₁,u₂,u₃,h₀,h₁,h₂,h₃,r₀,r₁,r₂,start,finish,m₁,m₂⟩ :=
    tests hx hy hc hp hq hr (step z).1 (step z).2
  obtain ⟨f,hf,k₀,k₁,k₂,k₃,c₀,c₁,c₂⟩ := sim u₀ u₁ u₂ u₃ h₀ h₁ h₂ h₃ r₀ r₁ r₂
  have hstart := output_uniform hf start
  have hend := output_uniform hf finish
  rcases output_state hf m₁ with e₁ | e₁
  · rcases output_state hf m₂ with e₂ | e₂
    · exact ⟨f s u₂,f s u₃,f t (diagonal z),k₂,k₃,c₂,e₂,hend⟩
    · exact ⟨f s u₁,f s u₂,f t (diagonal z),k₁,k₂,c₁,e₁,e₂⟩
  · exact ⟨f s u₀,f s u₁,f t (diagonal z),k₀,k₁,c₀,hstart,e₁⟩

section Incidence
variable {I : Type k} {C : Type l} (M : I → C → Prop)

/-- A common output in the union of two incidences, chosen from those
    two colours, is exactly an inclusion comparison of the incidences. -/
theorem incidence_compare {a b d : C} (hd : d = a ∨ d = b)
    (h : ∀ i, M i a ∨ M i b → M i d) :
    (∀ i, M i b → M i a) ∨ (∀ i, M i a → M i b) := by
  rcases hd with rfl | rfl
  · exact Or.inl (fun i hi => h i (Or.inr hi))
  · exact Or.inr (fun i hi => h i (Or.inl hi))

/-- Finite colour palette suffices; the menu index need not itself be
    finite. A maximum incidence covers every menu meeting the list. -/
theorem maximum_incidence (L : List C) (hne : L ≠ [])
    (compare : ∀ a ∈ L, ∀ b ∈ L, (∀ i, M i b → M i a) ∨ (∀ i, M i a → M i b)) :
    ∃ d ∈ L, ∀ a ∈ L, ∀ i, M i a → M i d := by
  induction L with
  | nil => exact (hne rfl).elim
  | cons a L ih =>
    by_cases h : L = []
    · subst L
      refine ⟨a,by simp,?_⟩
      intro b hb i hM
      have he : b = a := by simpa using hb
      rwa [he] at hM
    · obtain ⟨b,hb,hmax⟩ := ih h (fun c hc d hd => compare c (List.mem_cons_of_mem _ hc) d (List.mem_cons_of_mem _ hd))
      rcases compare a (by simp) b (List.mem_cons_of_mem _ hb) with hl | hr
      · refine ⟨a,by simp,?_⟩
        intro c hc i hM
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hM
        · exact hl i (hmax c hc i hM)
      · refine ⟨b,List.mem_cons_of_mem _ hb,?_⟩
        intro c hc i hM
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hr i hM
        · exact hmax c hc i hM

end Incidence

/-- The selected common colour works simultaneously for menus with
    different anchor sorts. A separate finite ambient witness may be used
    on each menu, but the specified pair output is the same. -/
theorem common_colour {I : Type k} (P : X s → Prop) (T : I → S)
    (p q : (i : I) → A.Colour s (T i)) (L : List (A.Colour s s)) (hne : L ≠ [])
    (nonempty : ∀ i, ∃ r ∈ L, Menu P (p i) (q i) r)
    (steps : ∀ a ∈ L, ∀ b ∈ L, ∀ i (z : X (T i)),
      Steps P z (p i) a b ∧ Steps P z (q i) a b)
    (simulate : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∃ d, (d = a ∨ d = b) ∧ Simulation (A := A) P a b d) :
    ∃ d ∈ L, ∀ i, Menu P (p i) (q i) d := by
  let M : I → A.Colour s s → Prop := fun i r => Menu P (p i) (q i) r
  have compare : ∀ a ∈ L, ∀ b ∈ L, (∀ i, M i b → M i a) ∨ (∀ i, M i a → M i b) := by
    intro a ha b hb
    by_cases he : a = b
    · exact Or.inl (fun i hi => he.symm ▸ hi)
    obtain ⟨d,hd,hsim⟩ := simulate a ha b hb he
    apply incidence_compare M hd
    intro i hi
    rcases hi with hi | hi
    · exact common_output hsim (Or.inl rfl) hi (steps a ha b hb i)
    · exact common_output hsim (Or.inr rfl) hi (steps a ha b hb i)
  obtain ⟨d,hd,hmax⟩ := maximum_incidence M L hne compare
  refine ⟨d,hd,?_⟩
  intro i
  obtain ⟨r,hr,hm⟩ := nonempty i
  exact hmax r hr i hm

section ChartSimulation
open RelativeOperations CoordinateCharts CutGeometry
universe y
variable {α : Type y} {B : Palette Unit (fun _ => α)}

private theorem rotations_read {C : Type k} {D : Type l} (read : C → D) {a b : C}
    {w : Fin 3 → C} (h : Rotations a b w) : Rotations (read a) (read b) (fun i => read (w i)) := by
  have map_triple (x y z : C) : (fun i => read (triple x y z i)) = triple (read x) (read y) (read z) := by
    funext i
    rcases BooleanTerms.fin3_cases i with rfl | rfl | rfl <;> rfl
  rcases h with h | h | h
  · exact Or.inl (h ▸ map_triple a a b)
  · exact Or.inr (Or.inl (h ▸ map_triple a b a))
  · exact Or.inr (Or.inr (h ▸ map_triple b a a))

private theorem rotations_member {C : Type k} {a b : C} {w : Fin 3 → C}
    (h : Rotations a b w) (i : Fin 3) : w i = a ∨ w i = b := by
  rcases h with h | h | h <;> rw [h] <;> rcases BooleanTerms.fin3_cases i with rfl | rfl | rfl <;> simp

private theorem read_pair_inj {C : Type k} {D : Type l} {read : C → D} {a b c d : C}
    (hinj : read a = read b → a = b) (hc : c = a ∨ c = b) (hd : d = a ∨ d = b)
    (he : read c = read d) : c = d := by
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  · rfl
  · exact hinj he
  · exact (hinj he.symm).symm
  · rfl

/-- A relative operation on the actual owner class supplies the finite
    ambient simulation. Only distinguishability of the two tested colours
    in the owner readout is needed to recover the fine output. -/
theorem simulation_of_local (Q : Coordinate A s B) (E : Setoid α) (o : α)
    (C : AmbientClone A) {h : Operation (fun _ : Unit => CutClass E o) 3}
    (hloc : (Q.classChart E o).Local C h) {a b d : A.Colour s s}
    (hd : d = a ∨ d = b) (hinj : Q.read a = Q.read b → a = b)
    (hrot : ∀ x y : Fin 3 → CutClass E o,
      Rotations (Q.read a) (Q.read b) (fun i => B.colour () () (x i).val (y i).val) →
      B.colour () () (h () x).val (h () y).val = Q.read d) :
    Simulation (A := A) (fun x => E.r o (Q.value x)) a b d := by
  intro x y v w hx hy hv hw rxy ryv rvw
  let pack (u : Power X 3 s) (hu : Inside (fun x => E.r o (Q.value x)) u) : (Q.classChart E o).Input 3 :=
    ⟨(),fun i => ⟨u i,hu i⟩⟩
  let px := pack x hx
  let py := pack y hy
  let pv := pack v hv
  let pw := pack w hw
  obtain ⟨f,hf,ha⟩ := hloc [px,py,pv,pw]
  have ax := ha px (by simp)
  have ay := ha py (by simp)
  have av := ha pv (by simp)
  have aw := ha pw (by simp)
  have hpres := C.preserves 3 f hf
  have output {u u' : Power X 3 s} {hu : Inside (fun x => E.r o (Q.value x)) u}
      {hu' : Inside (fun x => E.r o (Q.value x)) u'}
      (au : (Q.classChart E o).Agrees (pack u hu) f h)
      (au' : (Q.classChart E o).Agrees (pack u' hu') f h)
      (rr : Rotations a b (Word (A := A) u u')) : A.colour s s (f s u) (f s u') = d := by
    have hc : Rotations (Q.read a) (Q.read b)
        (fun i => B.colour () () ((Q.classChart E o).values (pack u hu) i).val
          ((Q.classChart E o).values (pack u' hu') i).val) := by
      have he : (fun i => B.colour () () ((Q.classChart E o).values (pack u hu) i).val
          ((Q.classChart E o).values (pack u' hu') i).val) = fun i => Q.read (Word (A := A) u u' i) := by
        funext i
        exact Q.reads (u i) (u' i)
      rw [he]
      exact rotations_read Q.read rr
    have out := hrot ((Q.classChart E o).values (pack u hu)) ((Q.classChart E o).values (pack u' hu')) hc
    have e₁ : Q.value (f s u) = (h () ((Q.classChart E o).values (pack u hu))).val :=
      congrArg Subtype.val au.value_eq
    have e₂ : Q.value (f s u') = (h () ((Q.classChart E o).values (pack u' hu'))).val :=
      congrArg Subtype.val au'.value_eq
    have hread : Q.read (A.colour s s (f s u) (f s u')) = Q.read d := by
      rw [← Q.reads,e₁,e₂]
      exact out
    obtain ⟨i,hi⟩ := hpres (⟨s,u⟩,⟨s,u'⟩)
    exact read_pair_inj hinj (by rw [show A.colour s s (f s u) (f s u') = Word (A := A) u u' i from hi]; exact rotations_member rr i) hd hread
  exact ⟨f,hpres,ax.in_domain,ay.in_domain,av.in_domain,aw.in_domain,output ax ay rxy,output ay av ryv,output av aw rvw⟩

end ChartSimulation
end NspFormalization.ResetThreeTests
