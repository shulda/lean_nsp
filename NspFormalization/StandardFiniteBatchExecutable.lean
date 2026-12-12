import NspFormalization.StandardFiniteBatchCandidate

namespace NspFormalization.StandardFiniteBatchExecutable

open StandardIndexEncoding StandardParentQueries
open StandardFiniteBatchReadout (Readout grammar scope rank eqMask_scope)
open StandardFiniteBatchEnumeration (Candidate)
open StandardNativeOrientedQueries (orientedNext)
open Cslib.Logic.PL (CSP)

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X}

private def parentMask (C : Readout A) (s t : S) (c : A.Colour s t) : Bool :=
  C.active s && C.active t && C.equal s t c

private theorem parentMask_eq (C : Readout A) (s t : S) (c : A.Colour s t) :
    parentMask C s t c = eqMask (scope C) s t c := (eqMask_scope C s t c).symm

private def relax (C : Readout A) (c : InConstraint (grammar A)) : InConstraint (grammar A) :=
  let first := c.scope.headD (0,[])
  let second := c.scope.tail.headD (0,[])
  let rel := if block first = block second then c.rel else
    match c.rel with
    | .inl s => .inl s
    | .inr ⟨s,t,L⟩ => .inr ⟨s,t,fun z => L z || parentMask C s t z⟩
  ⟨rel,c.scope.map strip⟩

private theorem relax_eq (C : Readout A) (c : InConstraint (grammar A)) :
    relax C c = relaxC (scope C) c := by
  rcases c with ⟨r,xs⟩
  cases r with
  | inl s => simp [relax,relaxC,chooseRel,relaxRel]
  | inr r =>
    obtain ⟨s,t,L⟩ := r
    simp [relax,relaxC,chooseRel,relaxRel,parentMask_eq]

private def colourTest (C : Readout A) (same : Bool) (a b : Tag S) : InConstraint (grammar A) :=
  ⟨.inr ⟨a.1,b.1,fun c => if same then parentMask C a.1 b.1 c else !(parentMask C a.1 b.1 c)⟩,
    [strip a.2,strip b.2]⟩

private theorem colourTest_eq (C : Readout A) (same : Bool) (a b : Tag S) :
    colourTest C same a b = testC (scope C) same a b := by
  unfold colourTest testC eqRel
  simp only [parentMask_eq]

/-- Compile a packet by using the supplied Boolean masks in each generated
    constraint. No decision procedure on geometric predicates is needed. -/
def compile (C : Readout A) (I : Packet (grammar A)) (E : StandardParentBatch.Tests S) : Packet (grammar A) :=
  let ts := occurrences (A := grammar A) I
  let eqs := ts.flatMap fun a => ts.flatMap fun b =>
    if imposed (scope C) a b then [colourTest C true a b] else []
  let hard := I.2.map stripC ++ eqs ++ E.map fun q => colourTest C false q.1 q.2
  StandardParentPartitionState.relabel (StandardDisplayPacket.addHeader (StandardDisplayPacket.table C.component ts))
    (I.1.map (relax C),hard)

theorem compile_eq (C : Readout A) (I : Packet (grammar A)) (E : StandardParentBatch.Tests S) :
    compile C I E = StandardParentBatch.compile (scope C) C.component I E := by
  have hrelax : relax C = relaxC (scope C) := funext (relax_eq C)
  simp only [compile,StandardParentBatch.compile,StandardParentBatch.extra,StandardDisplayPacket.compile,
    StandardDisplayPacket.splitPacket,hrelax,colourTest_eq,equalities,pairQuery]

variable [DecidableEq S]

/-- Run one comparison rank with the explicit finite packet compiler. -/
def runRank (C : Readout A) (n : Nat) (next : Packet A → Bool) (J : Packet A) : Bool × Nat :=
  StandardParentBatchController.solve (scope C) n (fun I E =>
    let raw := compile C I E
    StandardStrictChildController.solve (A := A) n (orientedNext (A := A) C.direction raw next) raw) J

theorem runRank_eq (C : Readout A) (n : Nat) (next : Packet A → Bool) (J : Packet A) :
    runRank C n next J = rank C n next J := by
  simp only [runRank,rank,compile_eq]

/-- Recursion over the finite schedule with any finite leaf oracle. -/
def runSchedule (leaf : Packet A → Bool) : Nat → List (Readout A) → Packet A → Bool
  | _, [] => leaf
  | n, r :: rs => fun I => (runRank r n (runSchedule leaf (n+1) rs) I).1

theorem runSchedule_eq (leaf : Packet A → Bool) (n : Nat) (L : List (Readout A)) :
    runSchedule leaf n L = StandardFiniteBatchSchedule.solve leaf n L := by
  induction L generalizing n with
  | nil => rfl
  | cons r rs ih =>
    funext I
    change (runRank r n (runSchedule leaf (n+1) rs) I).1 =
      (rank r n (StandardFiniteBatchSchedule.solve leaf (n+1) rs) I).1
    rw [runRank_eq,ih]

/-- The uniform candidate procedure is executable from just its readout. -/
def runCandidate (Q : Candidate A) (query : CSP (StandardIndexedCertificate.Rel A Q.rankCount) Nat → Bool)
    (F : StandardCertificateTime.Input A) : Bool :=
  runSchedule (StandardFiniteBatchLeaf.leaf Q.slot query) 0 Q.levels
    (StandardSearchRecursion.inputPacket (StandardSearchRecursion.rootInput F))

theorem runCandidate_eq (Q : Candidate A)
    (query : CSP (StandardIndexedCertificate.Rel A Q.rankCount) Nat → Bool)
    (F : StandardCertificateTime.Input A) : runCandidate Q query F = StandardFiniteBatchCandidate.solve Q query F := by
  simp only [runCandidate,StandardFiniteBatchCandidate.solve,runSchedule_eq]

end NspFormalization.StandardFiniteBatchExecutable
