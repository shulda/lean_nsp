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
def grammar (A : Palette.{0, v, 0} S X) : Palette S (fun _ => Empty) where
  Colour := A.Colour
  colour := fun _ _ x _ => nomatch x
  identity := A.identity
  identity_iff := fun _ x _ => nomatch x
  converse := A.converse
  colour_converse := fun _ _ x _ => nomatch x

variable (C : Readout A)

def scope : ParentSearch.Scope (grammar A) Unit where
  active := C.active
  value := fun _ _ _ => ()
  equalList := fun s t _ _ c => C.equal s t c = true
  reads := fun _ _ _ _ x _ => nomatch x

theorem eqMask_scope (s t : S) (c : A.Colour s t) :
    eqMask C.scope s t c = (C.active s && C.active t && C.equal s t c) := by
  cases hs : C.active s <;> cases ht : C.active t <;> simp [eqMask, scope, hs, ht]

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
    eqMask C.scope s t c = eqMask R s t c :=
  (eqMask_scope C s t c).trans (h.equal s t c)

private theorem relaxC_matches (h : Matches C R) (c : InConstraint A) :
    relaxC C.scope c = relaxC R c := by
  cases c with
  | mk r xs =>
    cases r with
    | inl s => rfl
    | inr r =>
      obtain ⟨s,t,L⟩ := r
      simp only [relaxC, chooseRel, relaxRel, eqMask_matches C R h]

private theorem testC_matches (h : Matches C R) (same : Bool) (a b : Tag S) :
    testC C.scope same a b = testC R same a b := by
  simp only [testC, eqRel, eqMask_matches C R h]

private theorem equalities_matches (h : Matches C R) (I : Packet A) :
    equalities C.scope I = equalities R I := by
  have hpair (a b : Tag S) : pairQuery C.scope a b = pairQuery R a b := by
    simp only [pairQuery, imposed, scope, h.active, testC_matches C R h]
  simp only [equalities, hpair]

/-- The real batched display compiler can be evaluated from the candidate
    masks and component readouts. Both sides use the same packet grammar. -/
theorem compile_matches (h : Matches C R) (I : Packet A) (E : StandardParentBatch.Tests S) :
    StandardParentBatch.compile C.scope C.component I E =
      StandardParentBatch.compile R C.component I E := by
  simp only [StandardParentBatch.compile, StandardDisplayPacket.compile,
    StandardDisplayPacket.splitPacket, StandardParentBatch.extra, equalities_matches C R h,
    testC_matches C R h, relaxC_matches C R h]

variable [DecidableEq S]

/-- Run one candidate rank on the common grammar, with any next-level oracle. -/
noncomputable def rank (n : Nat) (next : Packet A → Bool) (J : Packet A) : Bool × Nat :=
  StandardParentBatchController.solve C.scope n (fun I E =>
    let raw := StandardParentBatch.compile C.scope C.component I E
    solve n (orientedNext C.direction raw next) raw) J

/-- Extraction of a matching readout preserves the literal rank computation. -/
theorem rank_matches (h : Matches C R) (n : Nat) (next : Packet A → Bool) (J : Packet A) :
    rank C n next J = StandardParentBatchController.solve R n (fun I E =>
      let raw := StandardParentBatch.compile R C.component I E
      solve n (orientedNext C.direction raw next) raw) J := by
  let oracle (I : Packet A) (E : StandardParentBatch.Tests S) : Bool :=
    let raw := StandardParentBatch.compile R C.component I E
    solve n (orientedNext C.direction raw next) raw
  have hfun : (fun (I : Packet A) (E : StandardParentBatch.Tests S) =>
      let raw := StandardParentBatch.compile C.scope C.component I E
      solve n (orientedNext C.direction raw next) raw) = oracle := by
    funext I E
    simp only [compile_matches C R h, oracle]
  have hselected (I : Packet A) : selected C.scope I = selected R I := by
    simp only [selected, scope, h.active]
  have hr (probe fuel : Nat) (I : Packet A) :
      StandardParentBatchController.run C.scope oracle probe fuel I =
      StandardParentBatchController.run R oracle probe fuel I := by
    induction fuel generalizing I with
    | zero => rfl
    | succ fuel ih =>
      simp only [StandardParentBatchController.run, StandardParentBatch.tests, hselected, ih]
  simp only [rank, hfun, StandardParentBatchController.solve, count, hselected, hr]

end NspFormalization.StandardFiniteBatchReadout
