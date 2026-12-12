import NspFormalization.StandardFiniteBatchPromise
import NspFormalization.StandardFiniteBatchCandidateTime
import NspFormalization.FineTableCandidateValidationTime
import NspFormalization.FiniteCSPPackedFinal

namespace NspFormalization.StandardFiniteBatchPromise

open StandardFiniteBatchCandidate (survivors)
open Cslib.Complexity Cslib.Encoding Cslib.Logic.PL Turing.MultiTapeTM
open BinaryExtraction

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X}
variable [Fintype S] [DecidableEq S] [∀ s t, Fintype (A.Colour s t)]
variable [∀ s t, DecidableEq (A.Colour s t)]
variable (sorts : List S) (C : PaletteEnumeration A) (hs : ∀ s, s ∈ sorts)
variable (triangle : FineTableEffective.Triangles A)

local notation "tables" => family sorts C hs triangle


/-- Fix an encoding of the combined relation alphabet with the finite table. -/
noncomputable def encodeRelation (T : StandardTaggedTemplates.Template) : T.Rel ↪ List Bool := by
  letI : Fintype T.Rel := T.relFinite
  exact (Fintype.equivFin T.Rel).toEmbedding.trans
    ((show Fin (Fintype.card T.Rel) ↪ Nat from ⟨Fin.val,Fin.val_injective⟩).trans encNat)

noncomputable abbrev oracleEncoding (T : StandardTaggedTemplates.Template) := encCSP (encodeRelation T) encNat

/-- All syntactically valid candidates and the full independent validation
    have polynomial overhead for the fixed table. -/
theorem procedure_time (hasPoint : Bool) (oracle : Oracle (oracleTable sorts C hs triangle))
    (ht : ComputableInPolyTime oracle (oracleEncoding (oracleTable sorts C hs triangle)) encBool) :
    ComputableInPolyTime (procedure sorts C hs triangle hasPoint oracle) (StandardNetwork.encoding A) encBool := by
  unfold procedure
  apply FineTableCandidateValidation.validateFamilyRaw_time
  intro q hq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
  let Q := ((survivors sorts C hs triangle).get i).data
  let query (F : CSP (StandardIndexedCertificate.Rel A Q.rankCount) Nat) :=
    oracle (StandardTaggedTemplates.tagInstance tables i F)
  have hquery : ComputableInPolyTime query (StandardIndexedCertificate.encoding A Q.rankCount) encBool :=
    ht.comp (StandardTaggedTemplates.tag_time tables i (StandardIndexedCertificate.encRel A Q.rankCount)
      (encodeRelation (oracleTable sorts C hs triangle)))
  exact (StandardFiniteBatchCandidateTime.solve_time Q query hquery).of_enc_eq
    (fun F => congrArg encBool (StandardFiniteBatchExecutable.runCandidate_eq Q query F))

/-- The tagged table has an exact polynomial solver, and substituting it
    in the validated oracle procedure gives a polynomial Boolean procedure. -/
theorem exists_polynomial_procedure (hasPoint : Bool) :
    ∃ oracle : Oracle (oracleTable sorts C hs triangle),
      OracleExact (oracleTable sorts C hs triangle) oracle ∧
      ComputableInPolyTime (procedure sorts C hs triangle hasPoint oracle) (StandardNetwork.encoding A) encBool := by
  let T := oracleTable sorts C hs triangle
  let : Fintype T.Domain := T.domainFinite
  let : Fintype T.Rel := T.relFinite
  let : Nonempty T.Domain := ⟨T.default⟩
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
  let : ∀ s, Countable (X s) := countable
  let : ∀ s, Nonempty (X s) := nonempty
  obtain ⟨oracle,hexact,ht⟩ := exists_polynomial_procedure sorts C hs triangle (!sorts.isEmpty)
  exact ⟨oracle,hexact,ht,
    fun _ => sound sorts C hs triangle hTable (!sorts.isEmpty) (hasPoint_iff (X := X) sorts hs) normal oracle,
    fun promise => fromTable_correct sorts C hs triangle hTable hom normal promise oracle hexact⟩

end NspFormalization.StandardFiniteBatchPromise
