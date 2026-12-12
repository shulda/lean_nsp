import NspFormalization.StandardStrictChildController
import NspFormalization.StandardProtectedOracle

namespace NspFormalization.StandardProtectedStrictOracle

open StandardRowQueries (Packet)
open StandardProtectedOracle (Agrees HardOK)
open StandardStrictChildController (test scan solve)
open StandardChildController (State)

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X}
variable [DecidableEq S]
variable {P : StandardNetwork.Rel A → Prop} {f g : Packet A → Bool}

theorem test_agree (h : Agrees P f g) (n : Nat) (I : Packet A) (hI : HardOK P I)
    (d : Nat) : test n f I d = test n g I d := by
  funext x T
  exact StandardProtectedOracle.weak_query_agree h n (((d,x,true,T),[]),I) hI

theorem scan_agree (h : Agrees P f g) (n : Nat) (I : Packet A) (hI : HardOK P I)
    (ds : List Nat) : scan n f I ds = scan n g I ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [scan, test_agree h n I hI d, ih]

theorem round_agree (h : Agrees P f g) (n : Nat) (I : Packet A) (hI : HardOK P I) :
    StandardStrictChildController.round n f I = StandardStrictChildController.round n g I := by
  unfold StandardStrictChildController.round
  rw [scan_agree h n I hI]

private theorem keeps (n : Nat) (f : Packet A → Bool) (R : Packet A → StandardChildController.RoundResult A)
    (s : State A) (hs : HardOK P s.2.2) :
    HardOK P (StandardChildController.step n f R s).2.2 := by
  unfold StandardChildController.step
  split
  · split
    · unfold StandardChildController.dispatch
      split
      · exact hs
      · split
        · exact (StandardProtectedOracle.hard_child_merge _ _ _).mpr hs
        · exact hs
    · exact hs
  · exact hs

private theorem step_agree (h : Agrees P f g) (n : Nat) (s : State A) (hs : HardOK P s.2.2) :
    StandardChildController.step n f (StandardStrictChildController.round n f) s =
      StandardChildController.step n g (StandardStrictChildController.round n g) s := by
  unfold StandardChildController.step
  rw [StandardProtectedOracle.base_test_agree h n s.2.2 hs, round_agree h n s.2.2 hs,
    StandardProtectedOracle.dispatch_agree h n s.2.2 hs]

/-- Every next-level query of the strict controller preserves its
    admissible protected relations. -/
theorem solve_agree (h : Agrees P f g) (n : Nat) (J : Packet A) (hJ : HardOK P J) :
    solve n f J = solve n g J := by
  unfold solve StandardChildController.solve StandardChildController.run
  have he := StandardProtectedOracle.iterate_agree (Q := fun s : State A => HardOK P s.2.2)
    _ _ (step_agree h n) (keeps n f (StandardStrictChildController.round n f))
    ((StandardRowQueries.occurrences J).length+1) (StandardChildController.start J)
    ((StandardProtectedOracle.hard_child_initial J).mpr hJ)
  rw [he]

end NspFormalization.StandardProtectedStrictOracle
