import NspFormalization.DalmauFixedSolver
import NspFormalization.DalmauDenseNextBetaTime
import NspFormalization.DalmauInitialTime

namespace NspFormalization.DalmauSolver

open Cslib.Complexity Cslib.Encoding Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open DalmauDenseUpdate
open FiniteGMM (IsGMM)
open FiniteGMM.DalmauNonempty (denseSearch)
open StandardLeafTable (indexed)

variable {A R : Type} [Inhabited A] [DecidableEq A] [Fintype A] [Finite R]

private def arityCheck (arity : R → Nat) (F : CSP R Nat) : Bool :=
  F.all fun c => decide (c.scope.length = arity c.rel)

omit [Finite R] in
private theorem arityCheck_iff (arity : R → Nat) (F : CSP R Nat) :
    arityCheck arity F = true ↔ CSP.WellFormed arity F := by
  simp [arityCheck, CSP.WellFormed, List.all_eq_true]

private def ready (arity : R → Nat) (F : CSP R Nat) : CSP R Nat :=
  if arityCheck arity F then F.denseRelabel else []

private def width (F : CSP R Nat) : Nat := F.distinctVars.length + 1

omit [Finite R] in
private theorem ready_take (arity : R → Nat) (bound : Nat)
    (hbound : ∀ r, max 3 (arity r + 2) ≤ bound) (F : CSP R Nat) (i : Nat) :
    ∃ G : CSP R (Fin (width F)), (ready arity F).take i = CSP.relabel Fin.val G ∧
      ∀ c ∈ CSP.relabel Fin.val G, max 3 (c.scope.length + 2) ≤ bound := by
  by_cases hf : arityCheck arity F = true
  · have hwf := (finRelabel_wellFormed arity F).mpr ((arityCheck_iff arity F).mp hf)
    refine ⟨(finRelabel F).take i, ?_, ?_⟩
    · change (ready arity F).take i = ((finRelabel F).take i).map (Constraint.relabel Fin.val)
      rw [List.map_take]
      change (ready arity F).take i = (CSP.relabel Fin.val (finRelabel F)).take i
      rw [finRelabel_val]
      simp [ready, hf]
    · intro c hc
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      have hlen := hwf c' (List.mem_of_mem_take hc')
      change c'.scope.length = arity c'.rel at hlen
      change max 3 ((c'.scope.map Fin.val).length + 2) ≤ bound
      rw [List.length_map, hlen]
      exact hbound c'.rel
  · exact ⟨[], by simp [ready, hf, CSP.relabel]⟩

private theorem arityCheck_time (eR : R ↪ List Bool) (arity : R → Nat) :
    ComputableInPolyTime (arityCheck arity) (encCSP eR encNat) encBool := by
  let eC := encConstraint eR encNat
  let eF := encCSP eR encNat
  have hc : ComputableInPolyTime (fun c : Constraint R Nat => decide (c.scope.length = arity c.rel))
      eC encBool := decide_eq'
    (length_list' (encConstraint_scope_polyTime (id' (encIn := eC))))
    ((of_finite (encIn := eR) (encOut := encUnary) arity).comp (encConstraint_rel_polyTime (id' (encIn := eC))))
  exact allWithInput (test := fun (_ : CSP R Nat) (c : Constraint R Nat) => decide (c.scope.length = arity c.rel))
    (id' (encIn := eF)) (hc.comp (snd eF eC))

omit [Finite R] in
private theorem width_time (eR : R ↪ List Bool) :
    ComputableInPolyTime (width (R := R)) (encCSP eR encNat) encUnary :=
  unary_add' (length_list' (CSP.computableInPolyTime_distinctVars eR encNat)) (const 1)

private theorem ready_time (eR : R ↪ List Bool) (arity : R → Nat) :
    ComputableInPolyTime (ready arity) (encCSP eR encNat) (encCSP eR encNat) :=
  ComputableInPolyTime.ite (arityCheck_time eR arity)
    (CSP.computableInPolyTime_denseRelabel eR encNat) (const [])

private theorem next_on_constraint_time (eA : A ↪ List Bool) (eR : R ↪ List Bool)
    (arity : R → Nat) (sem : R → List A → Bool) (w : A → A → A → A)
    (fuel : Nat) (alphabet : List A) : ComputableInPolyTime
    (fun p : (Nat × List (List A)) × Constraint R Nat =>
      denseNextBeta p.1.1 w (denseSearch w fuel) alphabet p.1.2 p.2.scope
        (FiniteCSPRelationTable.accepts arity sem p.2.rel))
    (encProd (encProd encUnary (encList (encList eA))) (encConstraint eR encNat))
    (encList (encList eA)) := by
  let eP := encProd encUnary (encList (encList eA))
  let eC := encConstraint eR encNat
  have hc := snd eP eC
  exact (denseNextBeta_time eA eR (FiniteCSPRelationTable.accepts_time eR eA arity sem)
    w fuel alphabet).comp
      ((fst eP eC).prod ((encConstraint_rel_polyTime hc).prod (encConstraint_scope_polyTime hc)))

/-- The native dense solver runs in polynomial time for any fixed finite
relation language with the indicated bound on the width of its queries. -/
theorem solveFixed_time (eA : A ↪ List Bool) (eR : R ↪ List Bool)
    (arity : R → Nat) (sem : R → List A → Bool) (w : A → A → A → A)
    (alphabet : List A) (d : A) (bound : Nat) (hbound : ∀ r, max 3 (arity r + 2) ≤ bound) :
    ComputableInPolyTime (solveFixed bound w alphabet d arity (FiniteCSPRelationTable.accepts arity sem))
      (encCSP eR encNat) encBool := by
  let eRows := encList (encList eA)
  let eF := encCSP eR encNat
  let test := FiniteCSPRelationTable.accepts arity sem
  let fuel := (Fintype.card A) ^ bound
  let step (n : Nat) (rows : List (List A)) (c : Constraint R Nat) :=
    denseNextBeta n w (denseSearch w fuel) alphabet rows c.scope (test c.rel)
  let init (F : CSP R Nat) := FiniteGMM.DalmauInitial.denseInitial alphabet d (width F)
  let m := (Finset.univ : Finset A).sup (fun a => (eA a).length)
  have hm (a : A) : (eA a).length ≤ m := Finset.le_sup (f := fun a => (eA a).length) (Finset.mem_univ _)
  let B (F : CSP R Nat) := rowBudget (width F) alphabet.length * (2 * (width F * (2 * m + 1)) + 1)
  have hWidth := width_time eR
  have hB : PolyBounded (fun F => (eF F).length) B :=
    (rowBudget_polyBounded hWidth.polyBounded alphabet.length).mul
      (((PolyBounded.const 2).mul (hWidth.polyBounded.mul (PolyBounded.const (2 * m + 1)))).add
        (PolyBounded.const 1))
  have hstates (F : CSP R Nat) (i : Nat) (_ : i ≤ (ready arity F).length) :
      (eRows (((ready arity F).take i).foldl (step (width F)) (init F))).length ≤ B F := by
    obtain ⟨G, hG, hlen⟩ := ready_take arity bound hbound F i
    rw [hG]
    change (eRows (denseCompact (width F) w (denseSearch w ((Fintype.card A) ^ bound)) alphabet d test
      (CSP.relabel Fin.val G))).length ≤ B F
    rw [denseCompact_fixed_eq _ _ _ _ _ _ _ hlen]
    obtain ⟨hcount, hlen⟩ := denseCompact_row_bounds w alphabet d test G
    exact denseState_encoding_length eA _ _ hm _ hcount hlen
  have hi := (FiniteGMM.DalmauInitial.denseInitial_time eA alphabet d).comp hWidth
  have hf := foldlWith hWidth (ready_time eR arity) hi
    (next_on_constraint_time eA eR arity sem w fuel alphabet) hB hstates
  let decideRows (F : CSP R Nat) := !(((ready arity F).foldl (step (width F)) (init F)).isEmpty)
  have hnot : ComputableInPolyTime (fun b : Bool => !b) encBool encBool := of_finite _
  have hr : ComputableInPolyTime decideRows eF encBool :=
    hnot.comp ((listIsEmpty (encA := encList eA) (encL := eRows)).comp hf)
  apply (ComputableInPolyTime.ite (arityCheck_time eR arity) hr (const false)).of_enc_eq
  intro F
  by_cases hf : arityCheck arity F = true
  · have hf' : F.all (fun c => decide (c.scope.length = arity c.rel)) = true := hf
    simp [solveFixed, hf, hf', decideRows, ready, step, init, width, denseCompact]
    rfl
  · have hf' : F.all (fun c => decide (c.scope.length = arity c.rel)) = false := by
      simpa [arityCheck] using hf
    simp [solveFixed, hf, hf']

/-- The positive finite CSP theorem for ternary GMM operations and
a fixed finite template, with the native exact-arity encoding. -/
theorem gmm_mem_P (eA : A ↪ List Bool) (eR : R ↪ List Bool)
    (arity : R → Nat) (sem : R → List A → Bool) {w : A → A → A → A} (hw : IsGMM w)
    (hpoly : CSP.HasPolymorphism arity sem (indexed w)) :
    ExactCSPSAT A arity sem ∈ Cslib.Complexity.P (encCSP eR encNat) := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let bound := max 3 ((Finset.univ : Finset R).sup arity + 2)
  have hbound (r : R) : max 3 (arity r + 2) ≤ bound :=
    max_le_max le_rfl (Nat.add_le_add_right (Finset.le_sup (f := arity) (Finset.mem_univ r)) _)
  let alphabet := (Finset.univ : Finset A).toList
  have hall (a : A) : a ∈ alphabet := by simp [alphabet]
  refine ⟨solveFixed bound w alphabet default arity (FiniteCSPRelationTable.accepts arity sem),
    solveFixed_time eA eR arity sem w alphabet default bound hbound, ?_⟩
  intro F
  exact (solveFixed_correct hw alphabet hall default arity sem hpoly bound hbound F).symm

end NspFormalization.DalmauSolver
