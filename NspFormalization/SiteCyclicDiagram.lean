import NspFormalization.ReversalMoves

namespace NspFormalization.SiteCyclicDiagram
open ReversalMoves
universe v w
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,w} S X}

/-- The two roles may have the same underlying real sort. -/
abbrev Site (X : S → Type v) (σ : Bool → S) := (r : Bool) → X (σ r)

abbrev Read (A : Palette S X) {σ : Bool → S} (x y : Site X σ) (a b : Bool) :=
  A.colour (σ a) (σ b) (x a) (y b)

variable {σ : Bool → S}

/-- Actual within-site diagrams and all three forward pair diagrams agree. -/
structure ForwardData (A : Palette S X) (z : Fin 3 → Site X σ) : Prop where
  within : ∀ i a b, Read A (z i) (z i) a b = Read A (z 0) (z 0) a b
  across : ∀ i j : Fin 3, i < j → ∀ a b, Read A (z i) (z j) a b = Read A (z 0) (z 1) a b

theorem ForwardData.back {z : Fin 3 → Site X σ} (h : ForwardData A z)
    {i j : Fin 3} (hij : i < j) (a b : Bool) :
    Read A (z j) (z i) a b = Read A (z 1) (z 0) a b :=
  (A.colour_converse _ _ _ _).trans
    ((congrArg (A.converse _ _) (h.across i j hij b a)).trans (A.colour_converse _ _ _ _).symm)

/-- Cyclically permuting the three roles of a forward-cycle triangle is
    valid using the actual converse, even with repeated or coinciding roles. -/
theorem rotate {u v' : Site X σ} {a b c : Bool}
    (h : Triangle A (σ a) (σ b) (σ c) (Read A u v' a b) (Read A u v' b c) (Read A v' u a c)) :
    Triangle A (σ b) (σ c) (σ a) (Read A u v' b c) (Read A u v' c a) (Read A v' u b a) := by
  obtain ⟨x,y,z,hxy,hyz,hxz⟩ := h
  exact ⟨y,z,x,hyz,
    (A.colour_converse _ _ _ _).trans ((congrArg (A.converse _ _) hxz).trans (A.colour_converse _ _ _ _).symm),
    (A.colour_converse _ _ _ _).trans ((congrArg (A.converse _ _) hxy).trans (A.colour_converse _ _ _ _).symm)⟩

/-- The repeated-role triangle comes from the three actual forward
    diagrams and the balanced reversal of their mixed menu. -/
theorem repeated_role {z : Fin 3 → Site X σ} (h : ForwardData A z) (a b : Bool)
    (rev : Menu (Read A (z 0) (z 1) a b) (Read A (z 0) (z 1) a b) (Read A (z 0) (z 1) a a) →
      Menu (Read A (z 1) (z 0) a b) (Read A (z 1) (z 0) a b) (Read A (z 0) (z 1) a a) →
      Menu (Read A (z 0) (z 1) a b) (Read A (z 1) (z 0) a b) (Read A (z 0) (z 1) a a) →
      Menu (Read A (z 1) (z 0) a b) (Read A (z 0) (z 1) a b) (Read A (z 0) (z 1) a a)) :
    Triangle A (σ a) (σ a) (σ b) (Read A (z 0) (z 1) a a)
      (Read A (z 0) (z 1) a b) (Read A (z 1) (z 0) a b) := by
  apply rev
  · exact ⟨z 0 a,z 1 a,z 2 b,rfl,h.across 1 2 (by decide) a b,h.across 0 2 (by decide) a b⟩
  · exact ⟨z 1 a,z 2 a,z 0 b,h.across 1 2 (by decide) a a,h.back (by decide : (0 : Fin 3) < 2) a b,rfl⟩
  · exact ⟨z 0 a,z 2 a,z 1 b,h.across 0 2 (by decide) a a,h.back (by decide : (1 : Fin 3) < 2) a b,rfl⟩

/-- Monochromatic cyclic triangles and mixed menu reversal suffice for
    every role pattern in a triple of sites. -/
theorem cycle_triangles {z : Fin 3 → Site X σ} (h : ForwardData A z)
    (mono : ∀ a, Triangle A (σ a) (σ a) (σ a) (Read A (z 0) (z 1) a a)
      (Read A (z 0) (z 1) a a) (Read A (z 1) (z 0) a a))
    (rev : ∀ a b, a ≠ b →
      Menu (Read A (z 0) (z 1) a b) (Read A (z 0) (z 1) a b) (Read A (z 0) (z 1) a a) →
      Menu (Read A (z 1) (z 0) a b) (Read A (z 1) (z 0) a b) (Read A (z 0) (z 1) a a) →
      Menu (Read A (z 0) (z 1) a b) (Read A (z 1) (z 0) a b) (Read A (z 0) (z 1) a a) →
      Menu (Read A (z 1) (z 0) a b) (Read A (z 0) (z 1) a b) (Read A (z 0) (z 1) a a)) :
    ∀ a b c, Triangle A (σ a) (σ b) (σ c) (Read A (z 0) (z 1) a b)
      (Read A (z 0) (z 1) b c) (Read A (z 1) (z 0) a c) := by
  have two (a b : Bool) : Triangle A (σ a) (σ a) (σ b) (Read A (z 0) (z 1) a a)
      (Read A (z 0) (z 1) a b) (Read A (z 1) (z 0) a b) := by
    by_cases hab : a = b
    · subst b; exact mono a
    · exact repeated_role h a b (rev a b hab)
  intro a b c
  by_cases hab : a = b
  · subst b; exact two a c
  by_cases hbc : b = c
  · subst c; exact rotate (rotate (two b a))
  have hca : c = a := by cases a <;> cases b <;> cases c <;> simp_all
  subst c
  exact rotate (two a b)

/-- Label three cyclically arranged copies of the same two-site diagram.
    These are labels on positions, not an assertion that positions differ. -/
def cyclicLabel (A : Palette S X) (u v' : Site X σ) (i j : Fin 3) (a b : Bool) : A.Colour (σ a) (σ b) :=
  if i = j then Read A u u a b
  else if (i.val+1)%3 = j.val then Read A u v' a b else Read A v' u a b

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

theorem cyclicLabel_conv (u v' : Site X σ) (i j : Fin 3) (a b : Bool) :
    cyclicLabel A u v' j i b a = A.converse (σ a) (σ b) (cyclicLabel A u v' i j a b) := by
  rcases fin3_cases i with rfl|rfl|rfl <;> rcases fin3_cases j with rfl|rfl|rfl <;> exact A.colour_converse _ _ _ _

/-- Every labelled triangle is either an actual triangle from the two-site
    diagram or one of the checked cyclic triangles. The within-site
    comparison makes the two copies consistent when indices repeat. -/
theorem cyclicLabel_triangle (u v' : Site X σ)
    (hw : ∀ a b, Read A v' v' a b = Read A u u a b)
    (hc : ∀ a b c, Triangle A (σ a) (σ b) (σ c) (Read A u v' a b) (Read A u v' b c) (Read A v' u a c))
    (i j k : Fin 3) (a b c : Bool) : Triangle A (σ a) (σ b) (σ c)
      (cyclicLabel A u v' i j a b) (cyclicLabel A u v' j k b c) (cyclicLabel A u v' i k a c) := by
  have anti : Triangle A (σ a) (σ b) (σ c) (Read A v' u a b) (Read A v' u b c) (Read A u v' a c) := by
    obtain ⟨x,z,y,hxz,hzy,hxy⟩ := hc a c b
    exact ⟨x,y,z,hxy,(A.colour_converse _ _ _ _).trans
      ((congrArg (A.converse _ _) hzy).trans (A.colour_converse _ _ _ _).symm),hxz⟩
  have aaa : Triangle A (σ a) (σ b) (σ c) (Read A u u a b) (Read A u u b c) (Read A u u a c) := ⟨u a,u b,u c,rfl,rfl,rfl⟩
  have aab : Triangle A (σ a) (σ b) (σ c) (Read A u u a b) (Read A u v' b c) (Read A u v' a c) := ⟨u a,u b,v' c,rfl,rfl,rfl⟩
  have aba : Triangle A (σ a) (σ b) (σ c) (Read A u v' a b) (Read A v' u b c) (Read A u u a c) := ⟨u a,v' b,u c,rfl,rfl,rfl⟩
  have abb : Triangle A (σ a) (σ b) (σ c) (Read A u v' a b) (Read A u u b c) (Read A u v' a c) := ⟨u a,v' b,v' c,rfl,hw b c,rfl⟩
  have baa : Triangle A (σ a) (σ b) (σ c) (Read A v' u a b) (Read A u u b c) (Read A v' u a c) := ⟨v' a,u b,u c,rfl,rfl,rfl⟩
  have bab : Triangle A (σ a) (σ b) (σ c) (Read A v' u a b) (Read A u v' b c) (Read A u u a c) := ⟨v' a,u b,v' c,rfl,rfl,hw a c⟩
  have bba : Triangle A (σ a) (σ b) (σ c) (Read A u u a b) (Read A v' u b c) (Read A v' u a c) := ⟨v' a,v' b,u c,hw a b,rfl,rfl⟩
  rcases fin3_cases i with rfl|rfl|rfl <;> rcases fin3_cases j with rfl|rfl|rfl <;> rcases fin3_cases k with rfl|rfl|rfl
  all_goals first | exact aaa | exact aab | exact aba | exact abb | exact baa | exact bab | exact bba | exact hc a b c | exact anti

/-- Actual original-sort indices, keeping distinct formal role names even
    when the two roles belong to the same sort. -/
abbrev Slots (σ : Bool → S) (n : Nat) (s : S) := ULift.{v} {ir : Fin n × Bool // σ ir.2 = s}

def slot (σ : Bool → S) {n : Nat} (i : Fin n) (r : Bool) : Slots.{v} σ n (σ r) := ⟨⟨(i,r),rfl⟩⟩

theorem slots_finite (σ : Bool → S) (n : Nat) : FiniteFamily (Slots.{v} σ n) := by
  classical
  let f (ir : Fin n × Bool) : Sigma (Slots.{v} σ n) := ⟨σ ir.2,slot σ ir.1 ir.2⟩
  refine ⟨Finset.univ.toList.map f,?_⟩
  rintro ⟨s,⟨⟨⟨i,r⟩,he⟩⟩⟩
  subst s
  exact List.mem_map.mpr ⟨(i,r),by simp,rfl⟩

def labels (A : Palette S X) (u v' : Site X σ) : Labels A (Slots.{v} σ 3) := by
  intro s t x y
  rcases x with ⟨⟨⟨i,a⟩,ha⟩⟩; rcases y with ⟨⟨⟨j,b⟩,hb⟩⟩
  subst s; subst t
  exact cyclicLabel A u v' i j a b

theorem admissible (u v' : Site X σ) (hw : ∀ a b, Read A v' v' a b = Read A u u a b)
    (hc : ∀ a b c, Triangle A (σ a) (σ b) (σ c) (Read A u v' a b) (Read A u v' b c) (Read A v' u a c)) :
    Admissible A (labels A u v') := by
  constructor
  · rintro s ⟨⟨⟨i,a⟩,ha⟩⟩; subst s
    change cyclicLabel A u v' i i a a = A.identity (σ a)
    simp [cyclicLabel,A.identity_iff]
  · rintro s t ⟨⟨⟨i,a⟩,ha⟩⟩ ⟨⟨⟨j,b⟩,hb⟩⟩; subst s; subst t
    exact cyclicLabel_conv u v' i j a b
  · rintro s t r ⟨⟨⟨i,a⟩,ha⟩⟩ ⟨⟨⟨j,b⟩,hb⟩⟩ ⟨⟨⟨k,c⟩,hc'⟩⟩; subst s; subst t; subst r
    exact cyclicLabel_triangle u v' hw hc i j k a b c

/-- Realize the actual cyclic diagram, quotienting identity labels in the
    original real sorts. No distinctness or normality on copied roles is assumed. -/
theorem realize_cycle (hn : ∀ I : S → Type v, TriangleNormal A I)
    (u v' : Site X σ) (hw : ∀ a b, Read A v' v' a b = Read A u u a b)
    (hc : ∀ a b c, Triangle A (σ a) (σ b) (σ c) (Read A u v' a b) (Read A u v' b c) (Read A v' u a c)) :
    ∃ z : Fin 3 → Site X σ, ∀ i j a b, Read A (z i) (z j) a b = cyclicLabel A u v' i j a b := by
  obtain ⟨f,hf⟩ := (admissible u v' hw hc).realize (slots_finite σ 3) (hn _)
  exact ⟨fun i a => f (σ a) (slot σ i a),fun i j a b => hf (σ a) (σ b) (slot σ i a) (slot σ j b)⟩

/-- The forward pair record can be repeated around a three-cycle. -/
theorem close_sites (hn : ∀ I : S → Type v, TriangleNormal A I)
    {z : Fin 3 → Site X σ} (h : ForwardData A z)
    (mono : ∀ a, Triangle A (σ a) (σ a) (σ a) (Read A (z 0) (z 1) a a)
      (Read A (z 0) (z 1) a a) (Read A (z 1) (z 0) a a))
    (rev : ∀ a b, a ≠ b →
      Menu (Read A (z 0) (z 1) a b) (Read A (z 0) (z 1) a b) (Read A (z 0) (z 1) a a) →
      Menu (Read A (z 1) (z 0) a b) (Read A (z 1) (z 0) a b) (Read A (z 0) (z 1) a a) →
      Menu (Read A (z 0) (z 1) a b) (Read A (z 1) (z 0) a b) (Read A (z 0) (z 1) a a) →
      Menu (Read A (z 1) (z 0) a b) (Read A (z 0) (z 1) a b) (Read A (z 0) (z 1) a a)) :
    ∃ w : Fin 3 → Site X σ,
      (∀ i a b, Read A (w i) (w i) a b = Read A (z 0) (z 0) a b) ∧
      (∀ a b, Read A (w 0) (w 1) a b = Read A (z 0) (z 1) a b) ∧
      (∀ a b, Read A (w 1) (w 2) a b = Read A (z 0) (z 1) a b) ∧
      (∀ a b, Read A (w 2) (w 0) a b = Read A (z 0) (z 1) a b) := by
  obtain ⟨w,hw⟩ := realize_cycle hn (z 0) (z 1) (h.within 1) (cycle_triangles h mono rev)
  refine ⟨w,?_,fun a b => hw 0 1 a b,fun a b => hw 1 2 a b,fun a b => hw 2 0 a b⟩
  intro i a b
  simpa [cyclicLabel] using hw i i a b

end NspFormalization.SiteCyclicDiagram
