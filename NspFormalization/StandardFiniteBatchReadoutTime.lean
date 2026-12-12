import NspFormalization.StandardFiniteBatchSchedule
import NspFormalization.StandardParentBatchControllerTime
import NspFormalization.StandardStrictChildTime

namespace NspFormalization.StandardFiniteBatchReadoutTime

open StandardFiniteBatchReadout (Readout grammar scope rank)
open StandardParentQueries (Packet encPacket)
open StandardNativeOrientedQueries (orientedNext orientedNext_time)
open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)]

set_option maxHeartbeats 4000000 in
/-- The guarded query at one rank can be evaluated from its fixed readout alone. -/
theorem answer_time (C : Readout A) (n : Nat) (next : Packet A → Bool)
    (hn : ComputableInPolyTime next encPacket encBool) :
    ComputableInPolyTime (fun x : Packet A × StandardParentBatch.Tests S =>
      let raw := StandardParentBatch.compile (scope C) C.component x.1 x.2
      StandardStrictChildController.solve (A := A) n
        (orientedNext (A := A) C.direction raw next) raw)
      (encProd encPacket (StandardParentBatchCompilerTime.encTests (grammar A))) encBool := by
  let saved := fun raw => orientedNext (A := A) C.direction raw next
  have horacle : ComputableInPolyTime (fun x : Packet A × Packet A => saved x.1 x.2)
      (encProd encPacket encPacket) encBool := orientedNext_time C.direction next hn
  have hc := StandardStrictChildTime.solve_saved_time saved horacle n
  have hcompile := StandardParentBatchCompilerTime.compile_time (scope C) C.component
  have hpair : ComputableInPolyTime (fun raw : Packet A => (raw,raw))
      encPacket (encProd encPacket encPacket) := id'.prod id'
  exact (hc.comp (hpair.comp hcompile)).of_enc_eq (fun _ => rfl)

/-- No geometric correctness of the readout is needed for the polynomial bound. -/
theorem rank_time (C : Readout A) (n : Nat) (next : Packet A → Bool)
    (hn : ComputableInPolyTime next encPacket encBool) :
    ComputableInPolyTime (fun J => (rank C n next J).1) encPacket encBool :=
  StandardParentBatchControllerTime.solve_time (scope C)
    (fun I E =>
      let raw := StandardParentBatch.compile (scope C) C.component I E
      StandardStrictChildController.solve (A := A) n
        (orientedNext (A := A) C.direction raw next) raw)
    (answer_time C n next hn) n

/-- Evaluate any fixed candidate schedule using a polynomial leaf oracle. -/
theorem schedule_time (leaf : Packet A → Bool)
    (hl : ComputableInPolyTime leaf encPacket encBool) (L : List (Readout A)) (n : Nat) :
    ComputableInPolyTime (StandardFiniteBatchSchedule.solve leaf n L) encPacket encBool := by
  induction L generalizing n with
  | nil => exact hl
  | cons r rs ih => exact rank_time r n _ (ih (n+1))

end NspFormalization.StandardFiniteBatchReadoutTime
