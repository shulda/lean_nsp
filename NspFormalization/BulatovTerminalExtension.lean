import NspFormalization.BulatovQuotientPaths

namespace NspFormalization.BulatovComponents

open DirectedWalks
open TransportReturns (Reach reach_refl reach_trans)

universe i u

/-- On a finite scalar domain every vertex reaches a terminal component.
    Minimize the size of the forward reach set among reachable vertices. -/
theorem exists_reachable_terminal {A : Type u} [Finite A] (w : A → A → A → A) (a : A) :
    ∃ C : Set A, IsTerminalComponent w C ∧ ∃ b ∈ C, Reach (Step w) a b := by
  classical
  let _ := Fintype.ofFinite A
  let forward (a' : A) : Finset A := Finset.univ.filter (Reach (Step w) a')
  have mem_forward (a' b : A) : b ∈ forward a' ↔ Reach (Step w) a' b := by
    simp [forward]
  have hne : (forward a).Nonempty := ⟨a,(mem_forward a a).mpr (reach_refl a)⟩
  obtain ⟨b,hab,hmin⟩ := Finset.exists_min_image (forward a) (fun c => (forward c).card) hne
  have hab' := (mem_forward a b).mp hab
  have heq {c : A} (hbc : Reach (Step w) b c) : forward c = forward b := by
    refine Finset.eq_of_subset_of_card_le ?_ (hmin c ((mem_forward a c).mpr (reach_trans hab' hbc)))
    intro d hd
    exact (mem_forward b d).mpr (reach_trans hbc ((mem_forward c d).mp hd))
  refine ⟨{c | Reach (Step w) b c},⟨⟨b,reach_refl b⟩,?_,?_⟩,b,reach_refl b,hab'⟩
  · intro c d hbc hbd
    exact (mem_forward c d).mp ((heq hbc).symm ▸ (mem_forward b d).mpr hbd)
  · intro c d hbc hcd
    exact reach_trans hbc ⟨1,Directed.edge hcd⟩

theorem IsTerminalComponent.reach_closed {A : Type u} {w : A → A → A → A} {C : Set A}
    (hC : IsTerminalComponent w C) {a b : A} (ha : a ∈ C) (h : Reach (Step w) a b) : b ∈ C := by
  obtain ⟨n,path⟩ := h
  induction path with
  | nil => exact ha
  | cons h _ ih => exact ih (hC.forward_closed ha h)

variable {I : Type i} {A : I → Type u}
variable {w : ∀ j, A j → A j → A j → A j}

/-- A selector step in a product holds exactly when it holds coordinatewise. -/
theorem step_pi_iff (a b : ∀ j, A j) :
    Step (fun a' b' c' j => w j (a' j) (b' j) (c' j)) a b ↔
      ∀ j, Step (w j) (a j) (b j) := by
  exact ⟨fun h j => congrFun h j,fun h => funext h⟩

variable {R : Set (∀ j, A j)}
variable (hR : Closed (fun a b c j => w j (a j) (b j) (c j)) R)

/-- Project any lifted selector walk onto one scalar coordinate. -/
theorem reach_coordinate {a b : R} (h : Reach (Step (restrictOp hR)) a b) (j : I) :
    Reach (Step (w j)) (a.val j) (b.val j) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,hn.map (fun x : R => x.val j) (fun x y hxy =>
    (step_pi_iff x.val y.val).mp ((step_restrict hR x y).mp hxy) j)⟩

/-- Lift a reachable scalar value from a prescribed row. -/
theorem lift_coordinate_reach (hw : ∀ j, Laws (w j))
    (j : I) (hproj : ∀ b : A j, ∃ x ∈ R, x j = b) (a : R) {b : A j}
    (h : Reach (Step (w j)) (a.val j) b) :
    ∃ y : R, y.val j = b ∧ Reach (Step (restrictOp hR)) a y := by
  let p (x : R) := x.val j
  have hp : ∀ x y z, p (restrictOp hR x y z) = w j (p x) (p y) (p z) := fun _ _ _ => rfl
  have hs : Function.Surjective p := by
    intro d
    obtain ⟨x,hx,he⟩ := hproj d
    exact ⟨⟨x,hx⟩,he⟩
  obtain ⟨n,hn⟩ := h
  obtain ⟨y,hy,hyw⟩ := lift_image_walk p hp ((Laws.pi hw).restrict hR) hs hn rfl
  exact ⟨y,hy,n,hyw⟩

/-- Every row of a finite subdirect product reaches a row all of whose
    coordinates belong to scalar terminal components. Coordinates already
    in a given terminal component remain in it during the walk. -/
theorem reaches_terminal_coordinates [Finite I] [∀ j, Finite (A j)]
    (hw : ∀ j, Laws (w j))
    (hproj : ∀ j (b : A j), ∃ x ∈ R, x j = b) (a : R) :
    ∃ y : R, Reach (Step (restrictOp hR)) a y ∧
      ∀ j, ∃ C : Set (A j), IsTerminalComponent (w j) C ∧ y.val j ∈ C := by
  classical
  let _ := Fintype.ofFinite I
  have on (s : Finset I) : ∃ y : R, Reach (Step (restrictOp hR)) a y ∧
      ∀ j ∈ s, ∃ C : Set (A j), IsTerminalComponent (w j) C ∧ y.val j ∈ C := by
    induction s using Finset.induction_on with
    | empty => exact ⟨a,reach_refl a,by simp⟩
    | @insert j s hj ih =>
      obtain ⟨y,hay,hy⟩ := ih
      obtain ⟨C,hC,b,hb,hreach⟩ := exists_reachable_terminal (w j) (y.val j)
      obtain ⟨z,hz,hyz⟩ := lift_coordinate_reach hR hw j (hproj j) y hreach
      refine ⟨z,reach_trans hay hyz,?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact ⟨C,hC,hz.symm ▸ hb⟩
      · obtain ⟨D,hD,hyD⟩ := hy k hk
        exact ⟨D,hD,hD.reach_closed hyD (reach_coordinate hR hyz k)⟩
  obtain ⟨y,hy,hC⟩ := on Finset.univ
  exact ⟨y,hy,fun j => hC j (Finset.mem_univ j)⟩

section Projection

variable (J : Set I)

/-- Restrict the coordinate list of each row to the prescribed indices. -/
def projectRows (R : Set (∀ j, A j)) : Set (∀ j : J, A j.val) :=
  (fun t (j : J) => t j.val) '' R

include hR in
theorem projectRows_closed :
    Closed (fun a b c (j : J) => w j.val (a j) (b j) (c j)) (projectRows J R) := by
  rintro _ _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩
  exact ⟨fun j => w j (a j) (b j) (c j),hR ha hb hc,rfl⟩

theorem projectRows_subdirect (hproj : ∀ j (b : A j), ∃ x ∈ R, x j = b) :
    ∀ (j : J) (b : A j.val), ∃ x ∈ projectRows J R, x j = b := by
  intro j b
  obtain ⟨x,hx,he⟩ := hproj j.val b
  exact ⟨fun i => x i.val,⟨x,hx,rfl⟩,he⟩

/-- The extension step of Bulatov 4.3 from connectivity of the chosen
    components in the projected product. First walk to any row of terminal
    values, then lift a projected return to the prescribed coordinates. -/
theorem extends_terminal_coordinates [Finite I] [∀ j, Finite (A j)]
    (hw : ∀ j, Laws (w j)) (hproj : ∀ j (b : A j), ∃ x ∈ R, x j = b)
    (chosen : ∀ j : J, Set (A j.val))
    (hchosen : ∀ j : J, IsTerminalComponent (w j.val) (chosen j))
    (hconnect : ∀ x y : projectRows J R,
      (∀ j, x.val j ∈ chosen j) → (∀ j, y.val j ∈ chosen j) →
        Reach (Step (restrictOp (projectRows_closed hR J))) x y)
    (a : R) (ha : ∀ j : J, a.val j.val ∈ chosen j) :
    ∃ z : R, (∀ j : J, z.val j.val = a.val j.val) ∧
      ∀ j, ∃ C : Set (A j), IsTerminalComponent (w j) C ∧ z.val j ∈ C := by
  let project (x : R) : projectRows J R := ⟨fun j => x.val j.val,x.val,x.property,rfl⟩
  have hmap (x y z : R) : project (restrictOp hR x y z) =
      restrictOp (projectRows_closed hR J) (project x) (project y) (project z) := rfl
  have hsurj : Function.Surjective project := by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  obtain ⟨b,hab,hb⟩ := reaches_terminal_coordinates hR hw hproj a
  have hbc (j : J) : (project b).val j ∈ chosen j :=
    (hchosen j).reach_closed (ha j) (reach_coordinate hR hab j.val)
  obtain ⟨n,path⟩ := hconnect (project b) (project a) hbc ha
  obtain ⟨z,hz,hbz⟩ := lift_image_walk project hmap ((Laws.pi hw).restrict hR) hsurj path rfl
  refine ⟨z,fun j => congrArg (fun x : projectRows J R => x.val j) hz,?_⟩
  intro j
  obtain ⟨C,hC,hbC⟩ := hb j
  exact ⟨C,hC,hC.reach_closed hbC (reach_coordinate hR ⟨n,hbz⟩ j)⟩

end Projection

end NspFormalization.BulatovComponents
