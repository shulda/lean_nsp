import NspFormalization.FiniteGMMBaseRelabel

namespace NspFormalization.FiniteCSPPackedDriver

open FiniteCSPPackedLists FiniteCSPSolverTime FiniteCSPNativeEndpoint
open FiniteTermTheorem (Term)
open StandardLeafTable (WNU3)

/-- The answer bit is independent of labels. A proposed domain list is
    relabelled in the same order as the input state. -/
def relabelReaction {A V W : Type} (f : V → W)
    (r : Reaction (DomainList V A)) : Reaction (DomainList W A) :=
  (r.1, r.2.map (Prod.map f id))

def AdvanceRelabelInvariant {A : Type} (advance : Advance A) : Prop :=
  ∀ lower, RelabelInvariant lower → ∀ (V W : Type) [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) (s : State V A),
    advance lower W (relabelState f s) = relabelReaction f (advance lower V s)

variable {A V W : Type} [DecidableEq A] [DecidableEq V] [DecidableEq W]

theorem cap_relabel (f : V ↪ W) (previous proposed : DomainList V A) :
    cap (previous.map (Prod.map f id)) (proposed.map (Prod.map f id)) =
      (cap previous proposed).map (Prod.map f id) := by
  simp only [cap, List.map_map]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply, id_eq, Prod.map]
  apply congrArg (Prod.mk (f e.1))
  apply List.filter_congr
  intro a _
  exact relabel_allows f proposed (e.1, a)

theorem capped_relabel (f : V ↪ W) (previous : DomainList V A) (next : Reaction (DomainList V A)) :
    capped (previous.map (Prod.map f id)) (relabelReaction f next) =
      relabelReaction f (capped previous next) := by
  simp only [capped, relabelReaction, cap_relabel]

omit [DecidableEq A] [DecidableEq V] [DecidableEq W] in
theorem run_relabel (f : V → W) (a : DomainList V A → Reaction (DomainList V A))
    (b : DomainList W A → Reaction (DomainList W A))
    (h : ∀ ds, b (ds.map (Prod.map f id)) = relabelReaction f (a ds))
    (fuel : Nat) (ds : DomainList V A) : run b fuel (ds.map (Prod.map f id)) = run a fuel ds := by
  induction fuel generalizing ds with
  | zero => rfl
  | succ n ih =>
    rcases he : a ds with ⟨status, next⟩
    have hb := h ds
    rw [he] at hb
    cases status with
    | none =>
      rw [run_narrowed n (next := next.map (Prod.map f id)) hb, run_narrowed n he]
      exact ih next
    | some answer => rw [run_decided n hb, run_decided n he]

omit [DecidableEq V] [DecidableEq W] in
/-- A fixed-depth driver is representation independent whenever its concrete
    local strategy commutes with injective renaming. -/
theorem solveRank_relabelInvariant (alphabet : List A) (advance : Advance A)
    (hadvance : AdvanceRelabelInvariant advance) :
    ∀ depth, RelabelInvariant (solveRank alphabet advance depth) := by
  intro depth
  induction depth with
  | zero => intro V W _ _ f s; rfl
  | succ depth ih =>
    intro V W _ _ f s
    let lower := solveRank alphabet advance depth
    let a (ds : DomainList V A) := capped ds (advance lower V (ds, s.2))
    let b (ds : DomainList W A) := capped ds (advance lower W (ds, (relabelState f s).2))
    change run b (nodeFuel alphabet (relabelState f s).1) (relabelState f s).1 =
      run a (nodeFuel alphabet s.1) s.1
    have he : nodeFuel alphabet (relabelState f s).1 = nodeFuel alphabet s.1 := by
      simp [nodeFuel, relabelState]
    rw [he]
    apply run_relabel f a b
    intro ds
    have ha := hadvance lower ih V W f (ds, s.2)
    change capped (ds.map (Prod.map f id)) (advance lower W (relabelState f (ds, s.2))) =
      relabelReaction f (capped ds (advance lower V (ds, s.2)))
    rw [ha, capped_relabel]

omit [DecidableEq A] [DecidableEq V] [DecidableEq W] in
/-- The production path from a concrete local strategy to the finite
    tractability input of the asymmetric dichotomy. -/
theorem finiteWNUTractability_of_advance
    (provide : ∀ (B : Type) [Fintype B] [DecidableEq B] [Inhabited B]
      (w : B → B → B → B), Term.Conservative w → WNU3 w →
      ∀ (alphabet : List B), (∀ a, a ∈ alphabet) →
      ∀ (eB : B ↪ List Bool) (bound : Nat), 3 ≤ bound →
        ∃ advance : Advance B,
          AdvanceCorrect w bound advance ∧ AdvancePolynomial eB advance ∧ AdvanceRelabelInvariant advance) :
    FineWNUCertificate.FiniteWNUTractability := by
  apply finiteWNUTractability_of_oracles
  intro B _ _ _ w hc hw eB bound hbound
  let alphabet := (Finset.univ : Finset B).toList
  have hA (a : B) : a ∈ alphabet := by simp [alphabet]
  obtain ⟨advance, hcorrect, htime, hrename⟩ := provide B w hc hw alphabet hA eB bound hbound
  let depth := 2 * Fintype.card B + 2
  exact ⟨solveRank alphabet advance depth, solveRank_correct alphabet hA w bound advance hcorrect depth,
    solveRank_time eB alphabet advance htime depth, solveRank_relabelInvariant alphabet advance hrename depth⟩

end NspFormalization.FiniteCSPPackedDriver
