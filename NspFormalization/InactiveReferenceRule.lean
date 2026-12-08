import NspFormalization.InactiveOrbitCode
import NspFormalization.SupportFibreTransport

namespace NspFormalization.InactiveReferenceRule
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open InactiveSupportReadout RelativeSupportOrbits InactiveOrbitCode
open BooleanTerms Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {p : Word A} {Q : Projection p} {D : Cuts Q}
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
variable (L : Pattern Q D)
local notation "K" => unrestrictedClone A
local notation "W" => OwnerSiteCoarsening.action ht hf
local notation "pts" => supportPoint L ht hf

/-- An automorphism carrying one support tuple to its exact reversal
    exchanges the two ordered tuples. It need not square to the identity
    on real points or even on the whole owner domain. -/
theorem reverse_swap (x y : Q.Sites) (hrev : ∀ i, pts x i = pts y (reverseIndex i))
    (horb : Ordered L ht hf x y) :
    ∃ g : Relabelling A, Agrees L (move Q g x) y ∧ Agrees L (move Q g y) x := by
  obtain ⟨g,hpts⟩ := horb
  refine ⟨g,(agrees_iff_points L ht hf _ _).mpr ?_,(agrees_iff_points L ht hf _ _).mpr ?_⟩
  · intro i
    rw [supportPoint_move]
    exact hpts i
  · intro i
    rw [supportPoint_move]
    have he := hrev (reverseIndex i)
    rw [reverseIndex_involutive] at he
    rw [← he,hpts,hrev]

variable [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)] [∀ t, Countable (X t)]
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (horb : ∀ x y : Q.Sites, Ordered L ht hf x y)
variable (common : ∀ x y : Q.Sites, (Q.siteKernel K).r x y ↔ Q.siteState K x = Q.siteState K y ∧ Agrees L x y)
local notation "C" => realSupport ht hf L

include hh hno common horb in
/-- When both ordered orientations occur in the common orbit, use the
    checked joint Boolean term construction on their actual real codes. -/
theorem local_simultaneous (a b : Domain p) (hA : (C a).Both) (hB : (C b).Both)
    (hrev : ∀ i, pts (Q.project a) i = pts (Q.project b) (reverseIndex i)) :
    ∃ (f : Operation X 3) (r : Op (Fin 3)), ListPreserving A f ∧
      Induces ((C a).code hA) f r ∧ Induces ((C b).code hB) f r ∧
      Idempotent r ∧ Cyclic r ∧ (C a).Fixes f ∧ (C b).Fixes f := by
  obtain ⟨g,ha,hb⟩ := reverse_swap ht hf L (Q.project a) (Q.project b) hrev (horb _ _)
  let ga := FinitarySiteTransport.act K p ⟨g,trivial⟩ a
  let gb := FinitarySiteTransport.act K p ⟨g,trivial⟩ b
  have ha' : (C b).domain (mapEdge g a.val) :=
    (real_domain ht hf L b ga).mpr (fun i => (ha i).symm)
  have hb' : (C a).domain (mapEdge g b.val) :=
    (real_domain ht hf L a gb).mpr (fun i => (hb i).symm)
  have hCD := SupportFibreTransport.code_transport (C a) (C b) hA hB g rfl rfl ha'
  have hDC := SupportFibreTransport.code_transport (C b) (C a) hB hA g rfl rfl hb'
  exact SupportFibreTransport.simultaneous (C a) (C b) hA hB g hCD hDC hh hno
    (fun _ _ hp => real_uniform ht hf L a common hp) (fun _ _ hp => real_uniform ht hf L b common hp)

end
end NspFormalization.InactiveReferenceRule

namespace NspFormalization.InactiveReferenceRule
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open InactiveSupportReadout RelativeSupportOrbits InactiveOrbitCode
open BooleanTerms Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {p : Word A} {Q : Projection p} {D : Cuts Q}
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
variable (L : Pattern Q D)
local notation "K" => unrestrictedClone A
local notation "pts" => supportPoint L ht hf
local notation "C" => realSupport ht hf L

/-- Read the induced Boolean rule directly on real two-colour test words. -/
theorem code_rule (a : Domain p) (h : (C a).Both) {f : Operation X 3} (hpres : ListPreserving A f)
    {b : Op (Fin 3)} (hr : Induces ((C a).code h) f b) (xs : Fin 3 → Domain p)
    (hx : ∀ i, Agrees L (Q.project a) (Q.project (xs i))) :
    state (FinitarySiteTransport.op K p f hpres xs) = b (fun i => state (xs i)) := by
  let ts (i : Fin 3) := pairAssignment.{0,v,v} (xs i).val
  have hd (i : Fin 3) : ((C a).code h).domain (ts i) := by
    change (C a).domain (SupportBooleanCode.Support.read (ts i))
    rw [show ts i = pairAssignment (xs i).val from rfl,SupportBooleanCode.Support.read_write]
    exact (real_domain ht hf L a (xs i)).mpr (hx i)
  have he := (hr ts hd).2
  change SupportBooleanCode.Support.bit (SupportBooleanCode.Support.read (evaluate (columns ts) f)) =
    b (fun i => SupportBooleanCode.Support.bit (SupportBooleanCode.Support.read (ts i))) at he
  simp only [SupportBooleanCode.Support.read_evaluate,ts,SupportBooleanCode.Support.read_write] at he
  exact he

variable [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)] [∀ t, Countable (X t)]
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (honto : ∀ b : Bool, ∃ x : Q.Sites, Q.siteState K x = b)
variable (horb : ∀ x y : Q.Sites, Ordered L ht hf x y)
variable (common : ∀ x y : Q.Sites, (Q.siteKernel K).r x y ↔ Q.siteState K x = Q.siteState K y ∧ Agrees L x y)

/-- Equality or one full reversal of a reference tuple. In the zero- and
    one-position cases only equality is needed. -/
def AtReference (a y : Q.Sites) : Prop := Agrees L a y ∨
    (L.size = 2 ∧ ∀ i, pts a i = pts y (reverseIndex i))

include hh hno common in
/-- Choose a single cyclic rule before the finite pin family is supplied.
    If a reversed tuple exists, the same genuine operation works on both
    ordered versions. All tests may use arbitrary fine representatives. -/
theorem reference_rule (a : Domain p) :
    ∃ (f : Operation X 3) (b : Op (Fin 3)) (hp : ListPreserving A f), Idempotent b ∧ Cyclic b ∧
      ∀ y : Q.Sites, AtReference ht hf L (Q.project a) y →
        ∀ xs : Fin 3 → Domain p, (∀ i, Agrees L y (Q.project (xs i))) →
          state (FinitarySiteTransport.op K p f hp xs) = b (fun i => state (xs i)) := by
  classical
  by_cases rev : ∃ y : Q.Sites, L.size = 2 ∧ ∀ i, pts (Q.project a) i = pts y (reverseIndex i)
  · obtain ⟨y,hn,he⟩ := rev
    obtain ⟨d,rfl⟩ := Quotient.mk_surjective y
    obtain ⟨f,b,hp,ha,hd,hi,hcy,_,_⟩ := local_simultaneous ht hf L hh hno horb common a d (real_both ht hf L a honto horb) (real_both ht hf L d honto horb) he
    refine ⟨f,b,hp,hi,hcy,?_⟩
    intro z hz xs hx
    rcases hz with hsame | ⟨_,hrev⟩
    · exact code_rule ht hf L a _ hp ha xs (fun i j => (hsame j).trans (hx i j))
    · have hdz : Agrees L (Q.project d) z := (agrees_iff_points L ht hf _ _).mpr (fun i => by
        have e := (he (reverseIndex i)).symm.trans (hrev (reverseIndex i))
        rwa [reverseIndex_involutive] at e)
      exact code_rule ht hf L d _ hp hd xs (fun i j => (hdz j).trans (hx i j))
  · let g : Assignment (fun _ : S => PEmpty.{v+1}) X := fun _ i => PEmpty.elim i
    have hJ : FiniteFamily (fun _ : S => PEmpty.{v+1}) := ⟨[],fun ⟨_,i⟩ => PEmpty.elim i⟩
    obtain ⟨f,b,_,hp,ha,hi,hcy⟩ := local_cyclic ht hf L hh hno a honto horb common g hJ
    refine ⟨f,b,hp,hi,hcy,?_⟩
    intro z hz xs hx
    rcases hz with hsame | hrev
    · exact code_rule ht hf L a _ hp ha xs (fun i j => (hsame j).trans (hx i j))
    · exact (rev ⟨z,hrev⟩).elim

end
end NspFormalization.InactiveReferenceRule
