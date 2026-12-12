import NspFormalization.StandardNativeStrictBatchRank

namespace NspFormalization.StandardFiniteBatchReadout

open StandardIndexEncoding StandardParentQueries
open StandardParentPartitionState (selected count initial)
open StandardStrictChildController (solve)
open StandardNativeOrientedQueries (orientedNext)

universe v p
variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X}

/-- The comparisons supplied to one rank, without any real points. -/
structure Readout (A : Palette.{0, v, 0} S X) where
  active : S → Bool
  equal : (s t : S) → A.Colour s t → Bool
  component : S → Nat
  direction : S → Bool

/-- Encoded queries depend on the palette grammar alone. Empty carriers
    let us assemble the same grammar from candidate data of any validity. -/
abbrev grammar (A : Palette.{0, v, 0} S X) : Palette S (fun _ => PEmpty.{v+1}) where
  Colour := A.Colour
  colour := fun _ _ x _ => nomatch x
  identity := A.identity
  identity_iff := fun _ x _ => nomatch x
  converse := A.converse
  colour_converse := fun _ _ x _ => nomatch x


private theorem tags_same (F : Input A) : tags (A := grammar A) F = tags (A := A) F := by
  have he : (tagsC (A := grammar A)) = tagsC (A := A) := by
    funext c
    obtain ⟨r,xs⟩ := c
    cases r <;> rfl
  exact congrArg (fun f => F.flatMap f) he

private theorem occurrences_same (I : Packet A) :
    occurrences (A := grammar A) I = occurrences (A := A) I :=
  tags_same (I.1 ++ I.2)

variable (C : Readout A)

def scope : ParentSearch.Scope (grammar A) Unit where
  active := C.active
  value := fun _ _ _ => ()
  equalList := fun s t _ _ c => C.equal s t c = true
  reads := fun _ _ _ _ x _ => nomatch x

theorem eqMask_scope (s t : S) (c : A.Colour s t) :
    eqMask (scope C) s t c = (C.active s && C.active t && C.equal s t c) := by
  cases hs : C.active s <;> cases ht : C.active t <;>
    cases hc : C.equal s t c <;> simp [eqMask, scope, hs, ht, hc]

variable {P : Type p} (R : ParentSearch.Scope A P)

/-- A real interpretation of a candidate supplies just its finite readout. -/
structure Matches : Prop where
  active : C.active = R.active
  equal : ∀ s t c, (C.active s && C.active t && C.equal s t c) = eqMask R s t c


/-- Read the literal finite data used by an interpreted rank. -/
noncomputable def ofScope (component : S → Nat) (direction : S → Bool) : Readout A :=
  ⟨R.active, eqMask R, component, direction⟩

theorem ofScope_matches (component : S → Nat) (direction : S → Bool) :
    Matches (ofScope R component direction) R := by
  refine ⟨rfl, ?_⟩
  intro s t c
  cases hs : R.active s <;> cases ht : R.active t <;> simp [ofScope, eqMask, hs, ht]

private theorem eqMask_matches (h : Matches C R) (s t : S) (c : A.Colour s t) :
    eqMask (scope C) s t c = eqMask R s t c :=
  (eqMask_scope C s t c).trans (h.equal s t c)

private theorem relaxC_matches (h : Matches C R) (c : InConstraint A) :
    relaxC (scope C) c = relaxC R c := by
  cases c with
  | mk r xs =>
    cases r with
    | inl s => rfl
    | inr r =>
      obtain ⟨s,t,L⟩ := r
      have hmask : (fun z : A.Colour s t => L z || eqMask (scope C) s t z) =
          fun z : A.Colour s t => L z || eqMask R s t z :=
        funext fun z => congrArg (fun b => L z || b) (eqMask_matches C R h s t z)
      simp only [relaxC, chooseRel, relaxRel]
      rw [hmask]

private theorem testC_matches (h : Matches C R) (same : Bool) (a b : Tag S) :
    testC (scope C) same a b = testC R same a b := by
  let mask₁ (z : A.Colour a.1 b.1) := if same then eqMask (scope C) a.1 b.1 z else !(eqMask (scope C) a.1 b.1 z)
  let mask₂ (z : A.Colour a.1 b.1) := if same then eqMask R a.1 b.1 z else !(eqMask R a.1 b.1 z)
  have he : mask₁ = mask₂ := by
    funext z
    unfold mask₁ mask₂
    rw [eqMask_matches C R h a.1 b.1 z]
  change (⟨.inr ⟨a.1,b.1,mask₁⟩,[strip a.2,strip b.2]⟩ : InConstraint A) =
    ⟨.inr ⟨a.1,b.1,mask₂⟩,[strip a.2,strip b.2]⟩
  rw [he]

private theorem equalities_matches (h : Matches C R) (I : Packet A) :
    equalities (scope C) I = equalities R I := by
  have hpair (a b : Tag S) : pairQuery (scope C) a b = pairQuery R a b := by
    have himp : imposed (scope C) a b = imposed R a b := by
      simp only [imposed, scope, h.active]
    unfold pairQuery
    rw [himp, testC_matches C R h true a b]
  simp only [equalities, hpair, occurrences_same]

/-- The real batched display compiler can be evaluated from the candidate
    masks and component readouts. Both sides use the same packet grammar. -/
theorem compile_matches (h : Matches C R) (I : Packet A) (E : StandardParentBatch.Tests S) :
    StandardParentBatch.compile (scope C) C.component I E =
      StandardParentBatch.compile R C.component I E := by
  have hrelax : I.1.map (relaxC (scope C)) = I.1.map (relaxC R) :=
    List.map_congr_left (fun c _ => relaxC_matches C R h c)
  have htest : (fun q : Tag S × Tag S => testC (scope C) false q.1 q.2) =
      fun q => testC R false q.1 q.2 :=
    funext fun q => testC_matches C R h false q.1 q.2
  unfold StandardParentBatch.compile StandardDisplayPacket.compile
  unfold StandardDisplayPacket.splitPacket StandardParentBatch.extra
  rw [hrelax, htest, equalities_matches C R h I, occurrences_same I]
  with_unfolding_all rfl

variable [DecidableEq S]

/-- Run one candidate rank on the common grammar, with any next-level oracle. -/
noncomputable def rank (n : Nat) (next : Packet A → Bool) (J : Packet A) : Bool × Nat :=
  StandardParentBatchController.solve (scope C) n (fun I E =>
    let raw := StandardParentBatch.compile (scope C) C.component I E
    solve (A := A) n (orientedNext (A := A) C.direction raw next) raw) J

set_option maxHeartbeats 2500000 in
/-- Extraction of a matching readout preserves the literal rank computation. -/
theorem rank_matches (h : Matches C R) (n : Nat) (next : Packet A → Bool) (J : Packet A) :
    rank C n next J = StandardParentBatchController.solve R n (fun I E =>
      let raw := StandardParentBatch.compile R C.component I E
      solve (A := A) n (orientedNext (A := A) C.direction raw next) raw) J := by
  let oracle (I : Packet A) (E : StandardParentBatch.Tests S) : Bool :=
    let raw := StandardParentBatch.compile R C.component I E
    solve (A := A) n (orientedNext (A := A) C.direction raw next) raw
  have hfun : (fun (I : Packet A) (E : StandardParentBatch.Tests S) =>
      let raw := StandardParentBatch.compile (scope C) C.component I E
      solve (A := A) n (orientedNext (A := A) C.direction raw next) raw) = oracle := by
    funext I E
    dsimp only [oracle]
    rw [compile_matches C R h I E]
  have hselected (I : Packet A) : selected (scope C) I = selected R I := by
    have hactive : (fun a : Tag S => (scope C).active a.1) = fun a => R.active a.1 :=
      funext fun a => congrFun h.active a.1
    unfold selected
    rw [hactive, occurrences_same I]
  have htests (I : Packet A) : StandardParentBatch.tests (scope C) I = StandardParentBatch.tests R I := by
    unfold StandardParentBatch.tests
    rw [hselected I]
  have hr (probe fuel : Nat) (I : Packet A) :
      StandardParentBatchController.run (scope C) oracle probe fuel I =
      StandardParentBatchController.run R oracle probe fuel I := by
    induction fuel generalizing I with
    | zero => rfl
    | succ fuel ih =>
      simp only [StandardParentBatchController.run, htests I, ih, StandardParentBatchController.merge,
        StandardParentPartitionState.relabel]
  unfold rank
  change StandardParentBatchController.solve (scope C) n _ J =
    StandardParentBatchController.solve R n oracle J
  rw [hfun]
  have hcount : count (scope C) (initial J) = count R (initial J) := by
    let q (a b : Tag S) := decide (block a.2 = block b.2)
    exact congrArg (ParentSearch.classCount q) (hselected (initial J))
  unfold StandardParentBatchController.solve
  have hv : valid (A := grammar A) n (J.1 ++ J.2) = valid (A := A) n (J.1 ++ J.2) := by
    have ha : StandardNetwork.arity (grammar A) = StandardNetwork.arity A := by
      funext a
      cases a <;> rfl
    simp only [valid, ha, tags_same]
  simp only [hv, hcount, hr]
  with_unfolding_all rfl


section Native

open BinaryExtraction Cslib.Complexity StandardHierarchyPrefix
open StandardNativeDisplayUniformOrientation (sortDirection)

variable [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

local notation "H" => HierarchicalRankCoverage.allHierarchy hom normal nonhard
local instance rootFinite : Finite (H).RootType :=
  HierarchicalRankCoverage.all_root_finite hom normal nonhard
local instance properFinite (k : ActualCutForest.CutIndex.Kind A) : Finite ((H).ProperType k) :=
  HierarchicalRankCoverage.all_proper_finite hom normal nonhard k

/-- The order and parent data selected by the actual hierarchy are one
    readout of the table-only rank implementation. -/
theorem native_rank (p : Level (A := A)) (n : Nat) (next : Packet A → Bool) (J : Packet A) :
    rank (ofScope (levelScope H p) (levelComponent H p) (sortDirection H p)) n next J =
      StandardNativeStrictBatchRank.rankRun hom normal nonhard p n next J :=
  rank_matches _ _ (ofScope_matches _ _ _) n next J

end Native

end NspFormalization.StandardFiniteBatchReadout
