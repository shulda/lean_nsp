import NspFormalization.StandardFiniteBatchCandidateTime
import NspFormalization.StandardFiniteBatchExecutable
import NspFormalization.StandardTaggedTemplates
import NspFormalization.FineTableCandidateValidationTime
import NspFormalization.FiniteCSPPackedFinal

namespace NspFormalization.StandardFiniteBatchPromise

open StandardFiniteBatchCandidate (Certified certificate_some survivors survivors_coverage solve)
open StandardIndexedTableReadout (Domain sem domainFintype relationFintype)
open Cslib.Complexity Cslib.Encoding Cslib.Logic.PL Turing.MultiTapeTM
open BinaryExtraction

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X}
variable [Fintype S] [DecidableEq S] [∀ s t, Fintype (A.Colour s t)]
variable [∀ s t, DecidableEq (A.Colour s t)]
variable (sorts : List S) (C : PaletteEnumeration A) (hs : ∀ s, s ∈ sorts)
variable (triangle : FineTableEffective.Triangles A)

/-- The surviving data supply a single tagged finite table with an explicit WNU. -/
def family (i : Fin (survivors sorts C hs triangle).length) : StandardTaggedTemplates.Template :=
  let q := (survivors sorts C hs triangle).get i
  let valid := certificate_some sorts C hs q.data q.checked
  { Domain := Domain q.data.leaf
    Rel := StandardIndexedCertificate.Rel A q.data.rankCount
    domainFinite := domainFintype q.data.leaf sorts C hs
    relFinite := relationFintype
    default := ⟨none,rfl⟩
    arity := StandardIndexedCertificate.arity
    sem := sem q.data.leaf
    op := q.operation
    conservative := valid.1
    wnu := valid.2.1
    polymorphism := valid.2.2 }

local notation "tables" => family sorts C hs triangle
local notation "Index" => Fin (survivors sorts C hs triangle).length

/-- This finite template depends only on the supplied tables. If no candidate
    survives, there is one dummy value and no relation symbol. -/
def oracleTable : StandardTaggedTemplates.Template := StandardTaggedTemplates.aggregate tables

abbrev Oracle (T : StandardTaggedTemplates.Template) := CSP T.Rel Nat → Bool

abbrev OracleExact (T : StandardTaggedTemplates.Template) (oracle : Oracle T) :=
  ∀ F, oracle F = true ↔ F ∈ ExactCSPSAT T.Domain T.arity T.sem

/-- Dispatch to a survivor's leaf through the shared tagged oracle. -/
def candidate (oracle : Oracle (oracleTable sorts C hs triangle)) (i : Index) :
    StandardCertificateTime.Input A → Bool :=
  StandardFiniteBatchExecutable.runCandidate ((survivors sorts C hs triangle).get i).data
    (fun F => oracle (StandardTaggedTemplates.tagInstance tables i F))

/-- Run every verifier on the same input. A candidate must produce a valid
    fine diagram before any positive answer is reported. -/
def procedure (hasPoint : Bool) (oracle : Oracle (oracleTable sorts C hs triangle))
    (F : StandardCertificateTime.Input A) : Bool :=
  FineTableCandidateValidation.validateFamilyRaw triangle sorts C hasPoint F
    ((List.finRange (survivors sorts C hs triangle).length).map (candidate sorts C hs triangle oracle))

theorem sound (hTable : FineTableEffective.Exact triangle) (hasPoint : Bool)
    (hPoint : hasPoint = true ↔ Nonempty (Sigma X))
    (normal : ∀ J : S → Type v, TriangleNormal A J)
    (oracle : Oracle (oracleTable sorts C hs triangle))
    {F : StandardCertificateTime.Input A} (h : procedure sorts C hs triangle hasPoint oracle F = true) :
    F ∈ StandardNetwork.problem A :=
  FineTableCandidateValidation.validateFamilyRaw_sound triangle sorts C hasPoint hTable hPoint normal F _ h

variable [∀ s, Countable (X s)] [∀ s, Nonempty (X s)]

/-- Exact answers to the shared finite template make the procedure complete
    whenever the input table presents a nonhard native problem. -/
theorem complete (hTable : FineTableEffective.Exact triangle) (hasPoint : Bool)
    (hPoint : hasPoint = true ↔ Nonempty (Sigma X))
    (hom : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (normal : ∀ J : S → Type v, TriangleNormal A J)
    (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (oracle : Oracle (oracleTable sorts C hs triangle)) (hexact : OracleExact (oracleTable sorts C hs triangle) oracle)
    {F : StandardCertificateTime.Input A} (hF : F ∈ StandardNetwork.problem A) :
    procedure sorts C hs triangle hasPoint oracle F = true := by
  have hp : Nonempty (Sigma X) := by
    by_contra he
    rw [StandardNetwork.empty_problem he] at hF
    exact hF
  obtain ⟨q,hq,hspec⟩ := survivors_coverage hom normal nonhard hp sorts C hs triangle hTable
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hq
  let j : Index := ⟨i,hi⟩
  have he' : (survivors sorts C hs triangle).get j = q := he
  subst q
  refine (FineTableCandidateValidation.validateFamilyRaw_iff triangle sorts C hasPoint
    hTable hs hPoint normal _ ?_ F).mpr hF
  refine ⟨candidate sorts C hs triangle oracle j,List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩,?_⟩
  intro F'
  rw [candidate,StandardFiniteBatchExecutable.runCandidate_eq]
  exact hspec _ (fun G => (hexact _).trans (StandardTaggedTemplates.tag_exact tables j G)) F'

/-- A false negative with the exact finite oracle is a hardness witness. -/
theorem np_complete_of_missed (hTable : FineTableEffective.Exact triangle) (hasPoint : Bool)
    (hPoint : hasPoint = true ↔ Nonempty (Sigma X))
    (hom : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (normal : ∀ J : S → Type v, TriangleNormal A J)
    (oracle : Oracle (oracleTable sorts C hs triangle)) (hexact : OracleExact (oracleTable sorts C hs triangle) oracle)
    {F : StandardCertificateTime.Input A} (hF : F ∈ StandardNetwork.problem A)
    (hMiss : procedure sorts C hs triangle hasPoint oracle F = false) :
    NPComplete (StandardNetwork.encoding A) (StandardNetwork.problem A) := by
  refine ⟨StandardCertificateTime.mem_NP A normal,?_⟩
  by_contra no
  exact Bool.false_ne_true (hMiss.symm.trans (complete sorts C hs triangle hTable hasPoint hPoint hom normal no oracle hexact hF))

omit [Fintype S] [DecidableEq S] [∀ s t, Fintype (A.Colour s t)]
    [∀ s t, DecidableEq (A.Colour s t)] [∀ s, Countable (X s)] in
include hs in
/-- The palette has a point precisely when its covering list has a named sort. -/
theorem hasPoint_iff : (!sorts.isEmpty) = true ↔ Nonempty (Sigma X) := by
  cases sorts with
  | nil =>
    constructor
    · intro h
      cases h
    · rintro ⟨⟨s,_⟩⟩
      simpa using hs s
  | cons s rest =>
    constructor
    · intro _
      exact ⟨⟨s,Classical.choice (inferInstance : Nonempty (X s))⟩⟩
    · intro _
      rfl

omit [∀ s, Countable (X s)] [∀ s, Nonempty (X s)] in
/-- The procedure with the empty-carrier flag read directly from the data. -/
def fromTable (oracle : Oracle (oracleTable sorts C hs triangle)) :=
  procedure sorts C hs triangle (!sorts.isEmpty) oracle

/-- The finite table gives a sound algorithm, and the promise yields equivalence. -/
theorem fromTable_correct (hTable : FineTableEffective.Exact triangle)
    (hom : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (normal : ∀ J : S → Type v, TriangleNormal A J)
    (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (oracle : Oracle (oracleTable sorts C hs triangle)) (hexact : OracleExact (oracleTable sorts C hs triangle) oracle)
    (F : StandardCertificateTime.Input A) :
    fromTable sorts C hs triangle oracle F = true ↔ F ∈ StandardNetwork.problem A :=
  ⟨sound sorts C hs triangle hTable (!sorts.isEmpty) (hasPoint_iff (X := X) sorts hs) normal oracle,
   complete sorts C hs triangle hTable (!sorts.isEmpty) (hasPoint_iff (X := X) sorts hs)
      hom normal nonhard oracle hexact⟩

omit [∀ s, Countable (X s)] [∀ s, Nonempty (X s)]

/-- Fix an encoding of the combined relation alphabet with the finite table. -/
noncomputable def encodeRelation (T : StandardTaggedTemplates.Template) : T.Rel ↪ List Bool := by
  letI : Fintype T.Rel := T.relFinite
  exact (Fintype.equivFin T.Rel).toEmbedding.trans
    ((show Fin (Fintype.card T.Rel) ↪ Nat from ⟨Fin.val,Fin.val_injective⟩).trans encNat)

abbrev oracleEncoding (T : StandardTaggedTemplates.Template) := encCSP (encodeRelation T) encNat

/-- All syntactically valid candidates and the full independent validation
    have polynomial overhead for the fixed table. -/
theorem procedure_time (hasPoint : Bool) (oracle : Oracle (oracleTable sorts C hs triangle))
    (ht : ComputableInPolyTime oracle (oracleEncoding (oracleTable sorts C hs triangle)) encBool) :
    ComputableInPolyTime (procedure sorts C hs triangle hasPoint oracle) (StandardNetwork.encoding A) encBool := by
  unfold procedure
  apply FineTableCandidateValidation.validateCandidateFamily_time
  intro q hq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
  unfold candidate
  apply ComputableInPolyTime.of_enc_eq
    (StandardFiniteBatchCandidateTime.solve_time _ _ (ht.comp
      (StandardTaggedTemplates.tag_time tables i (StandardIndexedCertificate.encRel A _)
        (encodeRelation (oracleTable sorts C hs triangle)))))
  intro F
  exact congrArg encBool (StandardFiniteBatchExecutable.runCandidate_eq _ _ F).symm

/-- The tagged table has an exact polynomial solver, and substituting it
    in the validated oracle procedure gives a polynomial Boolean procedure. -/
theorem exists_polynomial_procedure (hasPoint : Bool) :
    ∃ oracle : Oracle (oracleTable sorts C hs triangle),
      OracleExact (oracleTable sorts C hs triangle) oracle ∧
      ComputableInPolyTime (procedure sorts C hs triangle hasPoint oracle) (StandardNetwork.encoding A) encBool := by
  let T := oracleTable sorts C hs triangle
  letI : Fintype T.Domain := T.domainFinite
  letI : Fintype T.Rel := T.relFinite
  letI : Nonempty T.Domain := ⟨T.default⟩
  obtain ⟨oracle,ht,hexact⟩ := FiniteCSPPackedSolver.finiteWNUTractability T.Domain T.Rel T.arity T.sem
    (encodeRelation T) ⟨T.op,T.conservative,T.wnu,T.polymorphism⟩
  exact ⟨oracle,fun F => (hexact F).symm,procedure_time sorts C hs triangle hasPoint oracle ht⟩

/-- Testing positive instances against the checked algorithm detects every
    native problem outside P. -/
theorem exists_missed_of_not_mem_P (hTable : FineTableEffective.Exact triangle) (hasPoint : Bool)
    (hPoint : hasPoint = true ↔ Nonempty (Sigma X)) (normal : ∀ J : S → Type v, TriangleNormal A J)
    (oracle : Oracle (oracleTable sorts C hs triangle))
    (ht : ComputableInPolyTime oracle (oracleEncoding (oracleTable sorts C hs triangle)) encBool)
    (hP : ¬ StandardNetwork.problem A ∈ P (StandardNetwork.encoding A)) :
    ∃ F, F ∈ StandardNetwork.problem A ∧ procedure sorts C hs triangle hasPoint oracle F = false := by
  by_contra hm
  apply hP
  refine ⟨procedure sorts C hs triangle hasPoint oracle,procedure_time sorts C hs triangle hasPoint oracle ht,?_⟩
  intro F
  constructor
  · intro hF
    cases h : procedure sorts C hs triangle hasPoint oracle F with
    | false => exact (hm ⟨F,hF,h⟩).elim
    | true => rfl
  · exact sound sorts C hs triangle hTable hasPoint hPoint normal oracle

/-- The uniform table construction with sound acceptance and decision under
    the nonhardness promise, on the original native bit encoding. -/
theorem effective_promise (hTable : FineTableEffective.Exact triangle)
    (countable : ∀ s, Countable (X s)) (nonempty : ∀ s, Nonempty (X s))
    (hom : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (normal : ∀ J : S → Type v, TriangleNormal A J) :
    ∃ oracle : Oracle (oracleTable sorts C hs triangle),
      OracleExact (oracleTable sorts C hs triangle) oracle ∧
      ComputableInPolyTime (fromTable sorts C hs triangle oracle) (StandardNetwork.encoding A) encBool ∧
      (∀ F, fromTable sorts C hs triangle oracle F = true → F ∈ StandardNetwork.problem A) ∧
      (¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A) →
        ∀ F, fromTable sorts C hs triangle oracle F = true ↔ F ∈ StandardNetwork.problem A) := by
  letI : ∀ s, Countable (X s) := countable
  letI : ∀ s, Nonempty (X s) := nonempty
  obtain ⟨oracle,hexact,ht⟩ := exists_polynomial_procedure sorts C hs triangle (!sorts.isEmpty)
  exact ⟨oracle,hexact,ht,
    fun _ => sound sorts C hs triangle hTable (!sorts.isEmpty) (hasPoint_iff (X := X) sorts hs) normal oracle,
    fun promise => fromTable_correct sorts C hs triangle hTable hom normal promise oracle hexact⟩

end NspFormalization.StandardFiniteBatchPromise
