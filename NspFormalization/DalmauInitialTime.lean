import NspFormalization.DalmauInitial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

namespace NspFormalization.FiniteGMM.DalmauInitial

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {A : Type} (eA : A ↪ List Bool)

/-- Updating a dense row scans its actual entries with their unary indices. -/
theorem listSet_time : ComputableInPolyTime
    (fun p : List A × (Nat × A) => p.1.set p.2.1 p.2.2)
    (encProd (encList eA) (encProd encUnary eA)) (encList eA) := by
  let er := encList eA
  let e := encProd er (encProd encUnary eA)
  let ei := encProd eA encUnary
  have hrows := (zipIdx eA).comp (fst er (encProd encUnary eA))
  have hp := (fst e ei).snd'
  have hx := snd e ei
  have hentry : ComputableInPolyTime
      (fun p : (List A × (Nat × A)) × (A × Nat) => if p.1.2.1 = p.2.2 then p.1.2.2 else p.2.1)
      (encProd e ei) eA := by
    simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite (decide_eq' hp.fst' hx.snd') hp.snd' hx.fst'
  apply (mapWithInput (f := fun (p : List A × (Nat × A)) (x : A × Nat) =>
    if p.2.1 = x.2 then p.2.2 else x.1) hrows hentry).of_enc_eq
  rintro ⟨xs,i,a⟩
  apply congrArg er
  apply List.ext_getElem (by simp)
  intro j hj₁ hj₂
  simp [List.getElem_set,List.getElem_zipIdx]

/-- The unrestricted dense seed is polynomial in the unary variable count. -/
theorem denseInitial_time (alphabet : List A) (d : A) :
    ComputableInPolyTime (denseInitial alphabet d) encUnary (encList (encList eA)) := by
  let er := encList eA
  let eu := encProd encUnary eA
  let ei := encProd encUnary eu
  let updates (n : Nat) := (List.range n).flatMap fun i => alphabet.map fun a => (i,a)
  let base (n : Nat) := List.replicate n d
  have hup : ComputableInPolyTime updates encUnary (encList eu) := by
    unfold updates
    apply flatMapWithInput ComputableInPolyTime.range
    have halphabet : ComputableInPolyTime (fun _ : Nat × Nat => alphabet)
        (encProd encUnary encUnary) er := const alphabet
    apply mapWithInput halphabet
    exact (fst (encProd encUnary encUnary) eA).snd'.prod (snd (encProd encUnary encUnary) eA)
  have hb : ComputableInPolyTime base encUnary er := replicate id' (const d)
  have hs : ComputableInPolyTime (fun p : Nat × (Nat × A) => (base p.1).set p.2.1 p.2.2) ei er :=
    (listSet_time eA).comp ((hb.comp (fst encUnary eu)).prod (snd encUnary eu))
  have hone := mapWithInput (f := fun n (p : Nat × A) => (base n).set p.1 p.2) hup hs
  have htwo : ComputableInPolyTime (fun n => (updates n).flatMap fun p =>
      (updates n).map fun q => ((base n).set p.1 p.2).set q.1 q.2) encUnary (encList er) := by
    apply flatMapWithInput hup
    apply mapWithInput (hup.comp (fst encUnary eu))
    exact (listSet_time eA).comp ((hs.comp (fst ei eu)).prod (snd ei eu))
  exact (cons er).comp (hb.prod (listAppend' hone htwo))

end NspFormalization.FiniteGMM.DalmauInitial
