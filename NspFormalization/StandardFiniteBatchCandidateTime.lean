import NspFormalization.StandardFiniteBatchCandidate
import NspFormalization.StandardFiniteBatchLeafTime
import NspFormalization.StandardFiniteBatchReadoutTime

namespace NspFormalization.StandardFiniteBatchCandidateTime

open StandardFiniteBatchEnumeration (Candidate)
open StandardParentQueries (Packet encPacket)
open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Logic.PL (CSP)
open BinaryExtraction

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)]

/-- Every fixed candidate has polynomial overhead on ordinary network inputs. -/
theorem solve_time (Q : Candidate A)
    (query : CSP (StandardIndexedCertificate.Rel A Q.rankCount) Nat → Bool)
    (hquery : ComputableInPolyTime query (StandardIndexedCertificate.encoding A Q.rankCount) encBool) :
    ComputableInPolyTime (StandardFiniteBatchCandidate.solve Q query) (StandardNetwork.encoding A) encBool := by
  have hleaf := StandardFiniteBatchLeafTime.leaf_time Q.slot query hquery
  have hs := StandardFiniteBatchReadoutTime.schedule_time _ hleaf Q.levels 0
  exact hs.comp (StandardSearchRecursion.inputPacket_time.comp StandardSearchRecursion.rootInput_time)

/-- A fixed finite family of polynomial candidate procedures can be combined
    by disjunction. This applies also after certificate validation. -/
theorem any_time {F : Type} {enc : F ↪ List Bool} (procedures : List (F → Bool))
    (ht : ∀ f ∈ procedures, ComputableInPolyTime f enc encBool) :
    ComputableInPolyTime (fun x => procedures.any fun f => f x) enc encBool := by
  induction procedures with
  | nil => exact const false
  | cons f fs ih =>
    exact bool_or.comp ((ht f List.mem_cons_self).prod
      (ih (fun g hg => ht g (List.mem_cons_of_mem _ hg))))

/-- Give each member of a fixed candidate list its own finite leaf oracle.
    Membership carries the restriction that only retained candidates need an oracle. -/
theorem candidate_family_time (Qs : List (Candidate A))
    (query : (Q : {q // q ∈ Qs}) → CSP (StandardIndexedCertificate.Rel A Q.val.rankCount) Nat → Bool)
    (hquery : ∀ Q : {q // q ∈ Qs}, ComputableInPolyTime (query Q)
      (StandardIndexedCertificate.encoding A Q.val.rankCount) encBool) :
    ComputableInPolyTime
      (fun F => Qs.attach.any fun Q => StandardFiniteBatchCandidate.solve Q.val (query Q) F)
      (StandardNetwork.encoding A) encBool := by
  let eval (Q : {q // q ∈ Qs}) := StandardFiniteBatchCandidate.solve Q.val (query Q)
  have ht (f : StandardCertificateTime.Input A → Bool) (hf : f ∈ Qs.attach.map eval) :
      ComputableInPolyTime f (StandardNetwork.encoding A) encBool := by
    obtain ⟨Q,_,rfl⟩ := List.mem_map.mp hf
    exact solve_time Q.val (query Q) (hquery Q)
  simpa only [List.any_map,Function.comp_def,eval] using any_time (Qs.attach.map eval) ht

end NspFormalization.StandardFiniteBatchCandidateTime
