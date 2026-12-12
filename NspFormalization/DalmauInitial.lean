import NspFormalization.DalmauCompactRepresentation

namespace NspFormalization.FiniteGMM.DalmauInitial

universe u v
variable {A : Type u} {Row : Type v}

/-- All rows with zero, one or two coordinate updates from a fixed row. -/
def seedRows {I : Type*} (coords : List I) (alphabet : List A) (base : Row)
    (put : Row → I → A → Row) : List Row :=
  let updates := coords.flatMap fun i => alphabet.map fun a => (i, a)
  base :: (updates.map (fun p => put base p.1 p.2) ++
    updates.flatMap (fun p => updates.map fun q => put (put base p.1 p.2) q.1 q.2))

theorem seedRows_length {I : Type*} (coords : List I) (alphabet : List A) (base : Row)
    (put : Row → I → A → Row) :
    (seedRows coords alphabet base put).length =
      1 + coords.length * alphabet.length + (coords.length * alphabet.length)^2 := by
  let updates := coords.flatMap fun i => alphabet.map fun a => (i, a)
  have hlen : updates.length = coords.length * alphabet.length := by
    simp [updates, List.length_flatMap]
  change (base :: (updates.map _ ++ updates.flatMap _)).length = _
  simp [List.length_flatMap, hlen, pow_two]
  omega

section Initial

variable {n : Nat} (alphabet : List A) (d : A)

def initial : List (Fin n → A) :=
  seedRows (List.finRange n) alphabet (fun _ => d) Function.update

private theorem update_mem {i : Fin n} {a : A} (ha : a ∈ alphabet) :
    Function.update (fun _ : Fin n => d) i a ∈ initial alphabet d := by
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  apply List.mem_map.mpr
  refine ⟨(i, a), ?_, rfl⟩
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_map.mpr ⟨a, ha, rfl⟩⟩

private theorem update_twice_mem {i j : Fin n} {a b : A} (ha : a ∈ alphabet) (hb : b ∈ alphabet) :
    Function.update (Function.update (fun _ : Fin n => d) i a) j b ∈ initial alphabet d := by
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  have hm (i : Fin n) (a : A) (ha : a ∈ alphabet) :
      (i, a) ∈ (List.finRange n).flatMap (fun s => alphabet.map fun b => (s, b)) := by
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_map.mpr ⟨a, ha, rfl⟩⟩
  exact ⟨(i, a), hm i a ha, List.mem_map.mpr ⟨(j, b), hm j b hb, rfl⟩⟩

/-- A compact representation for the unrestricted relation on the variables. -/
theorem initial_represents (w : A → A → A → A) (covers : ∀ a, a ∈ alphabet) :
    Represents w (Set.univ : Set (Fin n → A)) {r | r ∈ initial alphabet d} := by
  refine ⟨fun _ _ => Set.mem_univ _, ?_, ?_⟩
  · intro a _ S hs
    have hc : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases hc with h0 | h1 | h2
    · obtain rfl := Finset.card_eq_zero.mp h0
      exact ⟨fun _ => d, List.mem_cons_self, by simp⟩
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      refine ⟨Function.update (fun _ => d) i (a i), update_mem alphabet d (covers _), ?_⟩
      intro j hj
      rw [Finset.mem_singleton.mp hj, Function.update_self]
    · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2
      refine ⟨Function.update (Function.update (fun _ => d) i (a i)) j (a j),
        update_twice_mem alphabet d (covers _) (covers _), ?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [Function.update_of_ne hij, Function.update_self]
      · rw [Finset.mem_singleton.mp hk, Function.update_self]
  · intro i a b _ _ _
    let x := Function.update (fun _ : Fin n => d) i a
    let y := Function.update (fun _ : Fin n => d) i b
    refine ⟨x, update_mem alphabet d (covers a), y, update_mem alphabet d (covers b),
      Function.update_self .., Function.update_self .., ?_⟩
    intro j hj
    simp [x, y, Function.update_of_ne (ne_of_lt hj)]

def denseInitial (alphabet : List A) (d : A) (n : Nat) : List (List A) :=
  seedRows (List.range n) alphabet (List.replicate n d) List.set

private theorem seedRows_map {I J Row' : Type*} (coords : List I) (alphabet : List A)
    (base : Row) (put : Row → I → A → Row) (put' : Row' → J → A → Row')
    (idx : I → J) (repr : Row → Row')
    (hput : ∀ r i a, put' (repr r) (idx i) a = repr (put r i a)) :
    seedRows (coords.map idx) alphabet (repr base) put' =
      (seedRows coords alphabet base put).map repr := by
  let U := coords.flatMap fun i => alphabet.map fun a => (i, a)
  let V := (coords.map idx).flatMap fun i => alphabet.map fun a => (i, a)
  have he : V = U.map (fun p => (idx p.1, p.2)) := by
    simp [V, U, List.map_flatMap, List.map_map, List.flatMap_map, Function.comp_def]
  change repr base :: (V.map _ ++ V.flatMap _) = (base :: (U.map _ ++ U.flatMap _)).map repr
  rw [he]
  simp only [List.map_cons, List.map_append, List.map_map, List.map_flatMap, List.flatMap_map,
    Function.comp_def, hput]

private theorem map_finRange (n : Nat) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_get
  · simp
  · intro j h₁ h₂
    simp [List.get_eq_getElem]

private theorem list_set_update {n : Nat} (r : Fin n → A) (i : Fin n) (a : A) :
    (List.ofFn r).set i.val a = List.ofFn (Function.update r i a) := by
  apply List.ext_get
  · simp
  · intro j h₁ h₂
    have hj : j < n := by simpa using h₂
    by_cases h : i.val = j
    · have he : (⟨j, hj⟩ : Fin n) = i := Fin.ext h.symm
      simp only [List.get_eq_getElem, List.getElem_set, h, ↓reduceIte, List.getElem_ofFn]
      rw [he, Function.update_self]
    · have he : (⟨j, hj⟩ : Fin n) ≠ i := fun e => h (congrArg Fin.val e).symm
      simp only [List.get_eq_getElem, List.getElem_set, h, ↓reduceIte, List.getElem_ofFn]
      rw [Function.update_of_ne he]

theorem denseInitial_eq (n : Nat) (alphabet : List A) (d : A) :
    denseInitial alphabet d n = (initial (n := n) alphabet d).map List.ofFn := by
  have h := seedRows_map (List.finRange n) alphabet (fun _ => d) Function.update List.set Fin.val
    List.ofFn list_set_update
  rwa [map_finRange, List.ofFn_const] at h

end Initial

end NspFormalization.FiniteGMM.DalmauInitial
