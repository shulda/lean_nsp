import NspFormalization.AlternatingWalks

namespace NspFormalization.OrbitalRecurrenceTransfer
open AlternatingWalks DirectedWalks
universe u v w t z
variable {L : Type u} {R : Type v} {G : Type w}

/-- Recurrence descends through a surjective equivariant map, using the
    same action witnesses on the actual source and target pairs. -/
theorem image (act : G → L → L) (act' : G → R → R) (f : L → R)
    (hf : Function.Surjective f) (he : ∀ g x, f (act g x) = act' g (f x))
    (hr : PointRecurrence act) : PointRecurrence act' := by
  intro a b
  obtain ⟨x,rfl⟩ := hf a
  obtain ⟨y,rfl⟩ := hf b
  obtain ⟨n,h⟩ := hr x y
  refine ⟨n,h.map f ?_⟩
  rintro p q ⟨g,hp,hq⟩
  exact ⟨g,(he g x).symm.trans (congrArg f hp),(he g y).symm.trans (congrArg f hq)⟩

abbrev Fibre (f : L → R) (d : R) := {x : L // f x = d}
abbrev Stabilizer (act' : G → R → R) (d : R) := {g : G // act' g d = d}

/-- The actual stabilizer of a fibre value acts on its preimage. -/
def fibreAct (act : G → L → L) (act' : G → R → R) (f : L → R)
    (he : ∀ g x, f (act g x) = act' g (f x)) (d : R)
    (g : Stabilizer act' d) (x : Fibre f d) : Fibre f d :=
  ⟨act g.val x.val,by rw [he,x.property,g.property]⟩

/-- An ambient walk in an orbital with both reference points in one fibre
    stays in that fibre and each edge has a witness in the stabilizer. -/
theorem fibre_walk (act : G → L → L) (act' : G → R → R) (f : L → R)
    (he : ∀ g x, f (act g x) = act' g (f x)) (d : R) (a b : Fibre f d)
    {x y : L} {n : Nat} (h : Directed (PairOrbit act a.val b.val) x n y)
    (hx : f x = d) : ∃ hy : f y = d,
      Directed (PairOrbit (fibreAct act act' f he d) a b) ⟨x,hx⟩ n ⟨y,hy⟩ := by
  induction h with
  | nil x => exact ⟨hx,.nil _⟩
  | @cons x z y n hed _ ih =>
    obtain ⟨g,hgx,hgz⟩ := hed
    have hg : act' g d = d := by
      calc
        _ = act' g (f a.val) := congrArg (act' g) a.property.symm
        _ = f (act g a.val) := (he g a.val).symm
        _ = f x := congrArg f hgx
        _ = d := hx
    have hz : f z = d := by rw [← hgz,he,b.property,hg]
    obtain ⟨hy,hwalk⟩ := ih hz
    have hstep : PairOrbit (fibreAct act act' f he d) a b ⟨x,hx⟩ ⟨z,hz⟩ :=
      ⟨⟨g,hg⟩,Subtype.ext hgx,Subtype.ext hgz⟩
    exact ⟨hy,.cons hstep hwalk⟩

theorem fibre (act : G → L → L) (act' : G → R → R) (f : L → R)
    (he : ∀ g x, f (act g x) = act' g (f x)) (d : R)
    (hr : PointRecurrence act) : PointRecurrence (fibreAct act act' f he d) := by
  intro a b
  obtain ⟨n,h⟩ := hr a.val b.val
  obtain ⟨_,hw⟩ := fibre_walk act act' f he d a b h b.property
  exact ⟨n,hw⟩

section Products
variable {I : Type t} {P : I → Type u} {H : I → Type w}

/-- Independent actions, with a separate action witness for each factor. -/
def piAct (act : (i : I) → H i → P i → P i) (g : (i : I) → H i)
    (x : (i : I) → P i) : (i : I) → P i := fun i => act i (g i) (x i)

theorem pi_orbit_iff (act : (i : I) → H i → P i → P i) (a b x y : (i : I) → P i) :
    PairOrbit (piAct act) a b x y ↔ ∀ i, PairOrbit (act i) (a i) (b i) (x i) (y i) := by
  constructor
  · rintro ⟨g,hx,hy⟩ i
    exact ⟨g i,congrFun hx i,congrFun hy i⟩
  · intro h
    classical
    let g (i : I) := Classical.choose (h i)
    exact ⟨g,funext fun i => (Classical.choose_spec (h i)).1,
      funext fun i => (Classical.choose_spec (h i)).2⟩

/-- Combine walks with a common length, even for dependent factors. -/
theorem pi_walk (rel : (i : I) → P i → P i → Prop) {n : Nat}
    {x y : (i : I) → P i} (h : ∀ i, Directed (rel i) (x i) n (y i)) :
    Directed (fun a b : (i : I) → P i => ∀ i, rel i (a i) (b i)) x n y := by
  induction n generalizing x y with
  | zero =>
    have he : x = y := funext fun i => (h i).nil_eq
    subst y
    exact .nil _
  | succ n ih =>
    have ex (i : I) : ∃ z, rel i (x i) z ∧ Directed (rel i) z n (y i) := by
      cases h i with | cons he ht => exact ⟨_,he,ht⟩
    classical
    let z (i : I) := Classical.choose (ex i)
    have hz (i : I) := Classical.choose_spec (ex i)
    exact .cons (fun i => (hz i).1) (ih (fun i => (hz i).2))

/-- A finite family of positive lengths has a positive common multiple,
    including the empty family (where one is a witness). -/
theorem common_multiple [Finite I] (len : I → Nat) (hp : ∀ i, 0 < len i) :
    ∃ k : Nat, 0 < k ∧ ∀ i, len i ∣ k := by
  classical
  let : Fintype I := Fintype.ofFinite I
  have aux (is : List I) : ∃ k : Nat, 0 < k ∧ ∀ i ∈ is, len i ∣ k := by
    induction is with
    | nil => exact ⟨1,by decide,by simp⟩
    | cons i is ih =>
      obtain ⟨k,hk,hd⟩ := ih
      refine ⟨len i*k,Nat.mul_pos (hp i) hk,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact ⟨k,rfl⟩
      · obtain ⟨m,hm⟩ := hd j hj
        exact ⟨len i*m,by rw [hm,Nat.mul_left_comm]⟩
  obtain ⟨k,hk,hd⟩ := aux (Finset.univ : Finset I).toList
  exact ⟨k,hk,fun i => hd i (by simp)⟩

/-- Recurrence of finite independent products. The explicit diagonal
    witnesses are supplied by the identity of each actual action. No claim
    is made for a diagonal action on the same product. -/
theorem pi_recurrence [Finite I] (act : (i : I) → H i → P i → P i)
    (hid : ∀ i (x y : P i), PairOrbit (act i) x y x y)
    (hr : ∀ i, PointRecurrence (act i)) : PointRecurrence (piAct act) := by
  intro x y
  classical
  let n (i : I) := Classical.choose (hr i (x i) (y i))
  have hw (i : I) : Directed (PairOrbit (act i) (x i) (y i)) (y i) (n i) (x i) :=
    Classical.choose_spec (hr i (x i) (y i))
  obtain ⟨k,hk,hd⟩ := common_multiple (fun i => n i+1) (fun _ => Nat.zero_lt_succ _)
  have back (i : I) : Directed (PairOrbit (act i) (x i) (y i)) (y i) (k-1) (x i) := by
    obtain ⟨m,hm⟩ := hd i
    cases m with
    | zero => simp at hm; omega
    | succ m =>
      have eq : k-1 = n i + m*(n i+1) := by
        rw [hm,Nat.mul_succ,Nat.mul_comm (n i+1) m]
        omega
      rw [eq]
      exact repeat_return (hid i (x i) (y i)) (hw i) m
  refine ⟨k-1,(pi_walk (fun i => PairOrbit (act i) (x i) (y i)) back).map id ?_⟩
  exact fun a b h => (pi_orbit_iff act x y a b).mpr h

end Products
end NspFormalization.OrbitalRecurrenceTransfer
