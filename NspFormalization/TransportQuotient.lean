import NspFormalization.TransportReturns

namespace NspFormalization.TransportQuotient
open TransportReturns DirectedWalks AlternatingWalks
universe u v w
variable {D : Type u} {G : Type v}

structure Eligible (act : G → D → D) (ops : OpFamily D) (s : D → Bool)
    (K : Setoid D) : Prop where
  invariant : Invariant act K.r
  preserved : Preserved ops K.r
  same_state : ∀ x y, K.r x y → s x = s y

def Edge (act : G → D → D) (ops : OpFamily D) (s : D → Bool) (x y : D) : Prop :=
  ∃ K : Setoid D, Eligible act ops s K ∧ K.r x y

variable {act : G → D → D} {ops : OpFamily D} {s : D → Bool}

theorem edge_symm {x y : D} (h : Edge act ops s x y) : Edge act ops s y x := by
  obtain ⟨K,hK,he⟩ := h
  exact ⟨K,hK,K.iseqv.symm he⟩

theorem reach_symm {x y : D} (h : Reach (Edge act ops s) x y) : Reach (Edge act ops s) y x := by
  obtain ⟨n,hn⟩ := h
  induction hn with
  | nil x => exact reach_refl x
  | cons h _ ih => exact reach_trans ih ⟨1,Directed.edge (edge_symm h)⟩

def largest (act : G → D → D) (ops : OpFamily D) (s : D → Bool) : Setoid D where
  r := Reach (Edge act ops s)
  iseqv := ⟨reach_refl,reach_symm,reach_trans⟩

theorem le_largest {K : Setoid D} (hK : Eligible act ops s K) {x y : D} (h : K.r x y) :
    (largest act ops s).r x y := ⟨1,Directed.edge ⟨K,hK,h⟩⟩

theorem largest_invariant : Invariant act (largest act ops s).r := by
  apply reach_invariant
  rintro g x y ⟨K,hK,h⟩
  exact ⟨K,hK,hK.invariant g x y h⟩

theorem largest_same_state (x y : D) (h : (largest act ops s).r x y) : s x = s y := by
  obtain ⟨n,hn⟩ := h
  induction hn with
  | nil _ => rfl
  | cons h _ ih =>
    obtain ⟨K,hK,he⟩ := h
    exact (hK.same_state _ _ he).trans ih

/-- Along a path of eligible edges, replace one argument at a time. -/
theorem replace_argument {n : Nat} {f : (Fin n → D) → D} (hf : ops n f)
    (i : Fin n) (x : Fin n → D) {a b : D} (h : (largest act ops s).r a b) :
    (largest act ops s).r (f (Function.update x i a)) (f (Function.update x i b)) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,hk.map (fun v => f (Function.update x i v)) ?_⟩
  rintro a b ⟨K,hK,he⟩
  refine ⟨K,hK,hK.preserved n f hf _ _ ?_⟩
  intro j
  by_cases e : j = i
  · subst j
    simpa only [Function.update_self] using he
  · rw [Function.update_of_ne e,Function.update_of_ne e]
    exact K.iseqv.refl _

/-- The join of all eligible equivalences is compatible with every finitary
    operation, without assuming compatibility of state equality. -/
theorem largest_preserved : Preserved ops (largest act ops s).r := by
  intro n f hf x y h
  let tuple (I : Finset (Fin n)) (i : Fin n) := if i ∈ I then y i else x i
  have aux (I : Finset (Fin n)) : (largest act ops s).r (f x) (f (tuple I)) := by
    induction I using Finset.induction_on with
    | empty =>
      have eq : tuple ∅ = x := by funext j; simp [tuple]
      rw [eq]
      exact reach_refl _
    | @insert i I hi ih =>
      have ha : Function.update (tuple I) i (x i) = tuple I := by
        funext j
        by_cases e : j = i
        · subst j; simp [tuple,hi]
        · rw [Function.update_of_ne e]
      have hb : Function.update (tuple I) i (y i) = tuple (insert i I) := by
        funext j
        by_cases e : j = i
        · subst j; simp [tuple]
        · rw [Function.update_of_ne e]
          simp [tuple,Finset.mem_insert,e]
      have step := replace_argument (act := act) (s := s) hf i (tuple I) (h i)
      rw [ha,hb] at step
      exact reach_trans ih step
  have eq : tuple Finset.univ = y := by funext j; simp [tuple]
  simpa only [eq] using aux Finset.univ

theorem largest_eligible : Eligible act ops s (largest act ops s) :=
  ⟨largest_invariant,largest_preserved,largest_same_state⟩

section Quotient
variable (K : Setoid D)

def qAction (h : Invariant act K.r) (g : G) : Quotient K → Quotient K :=
  Quotient.lift (fun x => Quotient.mk K (act g x)) (fun x y e => Quotient.sound (h g x y e))

def qState (h : ∀ x y, K.r x y → s x = s y) : Quotient K → Bool :=
  Quotient.lift s h

noncomputable def qOp {n : Nat} (f : (Fin n → D) → D) (x : Fin n → Quotient K) : Quotient K :=
  Quotient.mk K (f (fun i => (x i).out))

theorem qOp_mk {n : Nat} {f : (Fin n → D) → D}
    (hf : ∀ x y, (∀ i, K.r (x i) (y i)) → K.r (f x) (f y)) (x : Fin n → D) :
    qOp K f (fun i => Quotient.mk K (x i)) = Quotient.mk K (f x) := by
  apply Quotient.sound
  exact hf _ _ (fun i => Quotient.exact (Quotient.out_eq (Quotient.mk K (x i))))

noncomputable def qOps (ops : OpFamily D) : OpFamily (Quotient K) :=
  fun n f => ∃ g, ops n g ∧ f = qOp K g

theorem maximal_quotient (hK : Eligible act ops s K)
    (greatest : ∀ T : Setoid D, Eligible act ops s T → ∀ x y, T.r x y → K.r x y)
    (T : Setoid (Quotient K)) (hT : Eligible (qAction K hK.invariant) (qOps K ops) (qState K hK.same_state) T)
    (x y : Quotient K) (hxy : T.r x y) : x = y := by
  let pull : Setoid D := {
    r := fun a b => T.r (Quotient.mk K a) (Quotient.mk K b)
    iseqv := ⟨fun _ => T.iseqv.refl _,fun h => T.iseqv.symm h,fun h g => T.iseqv.trans h g⟩ }
  have eligible : Eligible act ops s pull := by
    constructor
    · intro g a b h
      exact hT.invariant g (Quotient.mk K a) (Quotient.mk K b) h
    · intro n f hf a b hab
      have hp := hT.preserved n (qOp K f) ⟨f,hf,rfl⟩
        (fun i => Quotient.mk K (a i)) (fun i => Quotient.mk K (b i)) hab
      rw [qOp_mk K (hK.preserved n f hf),qOp_mk K (hK.preserved n f hf)] at hp
      exact hp
    · intro a b h
      exact hT.same_state (Quotient.mk K a) (Quotient.mk K b) h
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Quotient.mk_surjective y
  exact Quotient.sound (greatest pull eligible a b hxy)

/-- The actual quotient has all the return inputs, with maximality derived
    from the largest eligible equivalence, not an extra premise. -/
theorem return_inputs (state_move : ∀ g x, s (act g x) = s x)
    (trans : ∀ x y, s x = s y → ∃ g, act g x = y)
    (recur : ∀ x y, s x = s y → ∃ n, Directed (PairOrbit act x y) y n x)
    (onto : Function.Surjective s) :
    ReturnInputs (qAction (largest act ops s) largest_invariant)
      (qOps (largest act ops s) ops) (qState (largest act ops s) largest_same_state) := by
  let K := largest act ops s
  constructor
  · intro g x
    obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
    exact state_move g a
  · intro x y he
    obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Quotient.mk_surjective y
    obtain ⟨g,hg⟩ := trans a b he
    exact ⟨g,congrArg (Quotient.mk K) hg⟩
  · intro x y he
    obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Quotient.mk_surjective y
    obtain ⟨n,hn⟩ := recur a b he
    refine ⟨n,hn.map (Quotient.mk K) ?_⟩
    rintro u v ⟨g,hu,hv⟩
    exact ⟨g,congrArg (Quotient.mk K) hu,congrArg (Quotient.mk K) hv⟩
  · intro b
    obtain ⟨a,ha⟩ := onto b
    exact ⟨Quotient.mk K a,ha⟩
  · intro T hi hp hs
    exact maximal_quotient K largest_eligible (fun U hU _ _ he => le_largest hU he) T ⟨hi,hp,hs⟩

end Quotient
end NspFormalization.TransportQuotient
