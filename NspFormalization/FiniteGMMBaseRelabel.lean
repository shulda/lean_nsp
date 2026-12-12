import NspFormalization.FiniteGMMBaseState
import NspFormalization.FiniteCSPNativeEndpoint
import NspFormalization.FiniteCSPPackedNaturality

namespace NspFormalization.FiniteCSPPackedLists

variable {A U V W : Type}

@[simp] theorem relabelEntry_comp (g : V → W) (f : U → V) (e : Entry U A) :
    relabelEntry g (relabelEntry f e) = relabelEntry (g ∘ f) e := by
  simp [relabelEntry, List.map_map, Function.comp_def]

@[simp] theorem relabelState_comp (g : V → W) (f : U → V) (s : State U A) :
    relabelState g (relabelState f s) = relabelState (g ∘ f) s := by
  simp [relabelState, List.map_map, Function.comp_def]

theorem relabel_attachDomains (f : V → W) (domains : DomainList V A) (bank : Bank V A) :
    (attachDomains domains bank).map (relabelEntry f) =
      attachDomains (domains.map (Prod.map f id)) (bank.map (relabelEntry f)) := by
  simp [attachDomains, List.map_append, List.map_map, relabelEntry, unaryEntry, Function.comp_def]

variable [DecidableEq A] [DecidableEq V] [DecidableEq W]

theorem relabel_allows (f : V ↪ W) (domains : DomainList V A) (p : V × A) :
    allows (domains.map (Prod.map f id)) (Prod.map f id p) = allows domains p :=
  allows_relabel f.injective domains p

theorem relabel_restrictBank (f : V ↪ W) (domains : DomainList V A) (bank : Bank V A) :
    (restrictBank domains bank).map (relabelEntry f) =
      restrictBank (domains.map (Prod.map f id)) (bank.map (relabelEntry f)) :=
  (restrictBank_relabel f.injective domains bank).symm

end NspFormalization.FiniteCSPPackedLists

namespace NspFormalization.FiniteGMMBaseState

open FiniteCSPPackedLists
open FiniteTermTheorem (Term)
open StandardLeafTable (WNU3)

variable {A V W : Type} [DecidableEq A] [DecidableEq V] [DecidableEq W]

omit [DecidableEq A] in
private theorem idxOf_relabel (f : V ↪ W) (xs : List V) (x : V) :
    (xs.map f).idxOf (f x) = xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp [List.idxOf_cons, ih]

omit [DecidableEq A] in
theorem denseBank_relabel (f : V ↪ W) (vars : List V) (bank : Bank V A) :
    denseBank (vars.map f) (bank.map (relabelEntry f)) = denseBank vars bank := by
  simp only [denseBank, List.map_map]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply, relabelEntry_comp]
  have he : (fun v => (vars.map f).idxOf v) ∘ f = fun x => vars.idxOf x := funext (idxOf_relabel f vars)
  rw [he]

theorem baseBank_relabel (f : V ↪ W) (s : State V A) :
    baseBank (relabelState f s) = baseBank s := by
  have hv : (s.1.map (Prod.map f id)).map Prod.fst = (s.1.map Prod.fst).map f := by
    simp [List.map_map, Function.comp_def]
  unfold baseBank relabelState
  dsimp only
  rw [← relabel_restrictBank, ← relabel_attachDomains, hv, denseBank_relabel]

/-- The actual GMM base Boolean oracle is representation independent even on
    raw packed inputs. The ordered numerical bank is identical after renaming. -/
theorem solve_relabel [Fintype A] [Inhabited A] (eA : A ↪ List Bool) {w : A → A → A → A}
    (hc : Term.Conservative w) (hw : WNU3 w) (bound : Nat) (f : V ↪ W) (s : State V A) :
    solve eA hc hw bound (relabelState f s) = solve eA hc hw bound s := by
  simp only [solve, baseBank_relabel]

omit [DecidableEq V] [DecidableEq W] in
theorem solve_relabelInvariant [Fintype A] [Inhabited A] (eA : A ↪ List Bool) {w : A → A → A → A}
    (hc : Term.Conservative w) (hw : WNU3 w) (bound : Nat) :
    FiniteCSPNativeEndpoint.RelabelInvariant (fun V _ => solve (V := V) eA hc hw bound) := by
  intro V W _ _ f s
  exact solve_relabel eA hc hw bound f s

end NspFormalization.FiniteGMMBaseState
