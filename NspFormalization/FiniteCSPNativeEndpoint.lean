import NspFormalization.FiniteCSPNativeEntry
import NspFormalization.FiniteCSPPackedDriver
import NspFormalization.FineWNUCertificate
import NspFormalization.StandardIndexEncoding

namespace NspFormalization.FiniteCSPNativeEndpoint

open Cslib.Complexity Cslib.Encoding Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open FiniteCSPPackedLists FiniteCSPPackedDriver FiniteCSPNativeEntry FiniteCSPThreeMinimal
open FiniteCSPMarotiLevel
open StandardLeafTable (indexed WNU3)
open FiniteTermTheorem (Term)

/-- Changing only variable names along an embedding leaves the oracle answer unchanged. -/
def RelabelInvariant {A : Type} (solve : Oracle A) : Prop :=
  ∀ (V W : Type) [DecidableEq V] [DecidableEq W] (f : V ↪ W) (s : State V A),
    solve W (relabelState f s) = solve V s

variable {A R : Type} [Fintype A] [DecidableEq A]

/-- The native entry point uses actual numerical labels and rejects a wrong arity. -/
noncomputable def solveNative (alphabet : List A) (arity : R → Nat) (sem : R → List A → Bool)
    (solve : Oracle A) (F : CSP R Nat) : Bool :=
  if valid arity F then solve Nat (pack alphabet arity sem F) else false

theorem solveNative_time [Finite R] (eA : A ↪ List Bool) (eR : R ↪ List Bool)
    (alphabet : List A) (arity : R → Nat) (sem : R → List A → Bool)
    (solve : Oracle A) (htime : OraclePolynomial eA solve) :
    ComputableInPolyTime (solveNative alphabet arity sem solve) (encCSP eR encNat) encBool :=
  ComputableInPolyTime.ite (valid_time eR arity)
    ((htime Nat encNat).comp (pack_time eA eR alphabet arity sem)) (const false)

theorem solveNative_spec [Inhabited A] (alphabet : List A) (hA : ∀ a, a ∈ alphabet)
    (arity : R → Nat) (sem : R → List A → Bool) {w : A → A → A → A}
    (hp : CSP.HasPolymorphism arity sem (indexed w))
    {arityBound depth : Nat} (hbound : ∀ r, arity r ≤ arityBound)
    (hdepth : 2 * Fintype.card A + 1 < depth) (solve : Oracle A)
    (hsolve : OracleCorrectBelow w arityBound depth solve) (hrename : RelabelInvariant solve)
    (F : CSP R Nat) : solveNative alphabet arity sem solve F = true ↔ F ∈ ExactCSPSAT A arity sem := by
  rw [exact_sat_iff arity sem F]
  by_cases hv : valid arity F = true
  · have hwf := (valid_iff arity F).mp hv
    let live := packedLive alphabet arity sem F
    let full (_ : Live F) : Finset A := Finset.univ
    have hlen (e : Entry (Live F) A) (he : e ∈ live.2) : e.1.length ≤ arityBound := by
      have hm : relabelEntry (labels F) e ∈ (pack alphabet arity sem F).2 := by
        rw [← relabel_packedLive alphabet arity sem F]
        exact List.mem_map.mpr ⟨e, he, rfl⟩
      simpa only [relabelEntry, List.length_map] using pack_scope_length_le alphabet arity sem F hwf arityBound hbound _ hm
    have hc := hsolve (Live F) (Fin F.length) full (rows sem F) live
      (packedLive_domains alphabet hA arity sem F) (packedLive_rows alphabet arity sem F hwf)
      hlen (rows_preserve_polymorphism arity sem F hwf hp) ((branchRank_le full).trans_lt hdepth)
    simp only [solveNative, hv, ite_true]
    rw [← relabel_packedLive alphabet arity sem F,
      hrename (Live F) Nat (labels F) (packedLive alphabet arity sem F)]
    simpa [hv, Sat, FiniteCSPRetraction.DomainSolution, full] using hc
  · simp [solveNative, hv]

/-- A natural packed oracle with uniform polynomial time and sufficient finite
    rank yields the exact native polynomial-time statement. -/
theorem native_mem_P_of_oracle [Inhabited A] [Finite R] (eA : A ↪ List Bool) (eR : R ↪ List Bool)
    (alphabet : List A) (hA : ∀ a, a ∈ alphabet) (arity : R → Nat) (sem : R → List A → Bool)
    {w : A → A → A → A} (hp : CSP.HasPolymorphism arity sem (indexed w))
    {arityBound depth : Nat} (hbound : ∀ r, arity r ≤ arityBound)
    (hdepth : 2 * Fintype.card A + 1 < depth) (solve : Oracle A)
    (hsolve : OracleCorrectBelow w arityBound depth solve) (htime : OraclePolynomial eA solve)
    (hrename : RelabelInvariant solve) : ExactCSPSAT A arity sem ∈ Cslib.Complexity.P (encCSP eR encNat) :=
  ⟨solveNative alphabet arity sem solve, solveNative_time eA eR alphabet arity sem solve htime,
    fun F => (solveNative_spec alphabet hA arity sem hp hbound hdepth solve hsolve hrename F).symm⟩

/-- It suffices to provide the packed oracle at a fixed depth depending only
    on the finite alphabet, with room for unary through ternary preprocessing. -/
theorem finiteWNUTractability_of_oracles
    (provide : ∀ (B : Type) [Fintype B] [DecidableEq B] [Inhabited B]
      (w : B → B → B → B), Term.Conservative w → WNU3 w →
      ∀ (eB : B ↪ List Bool) (arityBound : Nat), 3 ≤ arityBound →
        ∃ solve : Oracle B,
          OracleCorrectBelow w arityBound (2 * Fintype.card B + 2) solve ∧
          OraclePolynomial eB solve ∧ RelabelInvariant solve) :
    FineWNUCertificate.FiniteWNUTractability := by
  intro B R _ hB _ arity sem enc h
  classical
  let _ : Fintype B := Fintype.ofFinite B
  let _ : Fintype R := Fintype.ofFinite R
  let _ : Inhabited B := ⟨Classical.choice hB⟩
  obtain ⟨w, hc, hw, hp⟩ := h
  let bound := max 3 ((Finset.univ : Finset R).sup arity)
  let alphabet := (Finset.univ : Finset B).toList
  let eB := StandardIndexEncoding.encFinite B
  obtain ⟨solve, hsolve, htime, hrename⟩ := provide B w hc hw eB bound (le_max_left _ _)
  exact native_mem_P_of_oracle eB enc alphabet (by intro a; simp [alphabet]) arity sem hp
    (fun r => (Finset.le_sup (f := arity) (Finset.mem_univ r)).trans (le_max_right _ _))
    (Nat.lt_succ_self _) solve hsolve htime hrename

end NspFormalization.FiniteCSPNativeEndpoint
