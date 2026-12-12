import NspFormalization.FiniteGMM

namespace NspFormalization.FiniteGMM

open Cslib.Logic
open FiniteTermTheorem (Term)
open StandardLeafTable (WNU3 indexed)

universe u v i
variable {A : Type u} {V : Type v} {I : Type i}

private def FreeDomain (w : A → A → A → A) :=
  {s : Set A // SemilatticeFree (fun _ : Unit => s) w}

private theorem freeDomains_semilatticeFree (w : A → A → A → A) :
    SemilatticeFree (fun s : FreeDomain w => s.val) w := by
  intro a b hab
  rintro ⟨s,ha,hb⟩
  exact s.property a b hab ⟨(),ha,hb⟩

/-- The completion depends only on the operation, so the same ternary table
    can be used in every semilattice-free CSP restriction. -/
noncomputable def baseCompletion (w : A → A → A → A) : A → A → A → A :=
  complete (fun s : FreeDomain w => s.val) w

theorem baseCompletion_conservative {w : A → A → A → A} (hc : Term.Conservative w) :
    Term.Conservative (baseCompletion w) := complete_conservative _ hc

theorem baseCompletion_isGMM {w : A → A → A → A} (hc : Term.Conservative w) (hw : WNU3 w) :
    IsGMM (baseCompletion w) := complete_isGMM _ hc hw (freeDomains_semilatticeFree w)

/-- Agreement holds on every semilattice-free set, independently of the
    other variable domains in any particular restriction. -/
theorem baseCompletion_eq_of_mem {w : A → A → A → A} {s : Set A} {a b c : A}
    (hs : SemilatticeFree (fun _ : Unit => s) w) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    baseCompletion w a b c = w a b c :=
  complete_eq_of_mem (fun t : FreeDomain w => t.val) w (x := ⟨s,hs⟩) ha hb hc

/-- Any table restricted to a semilattice-free family is preserved by the same
    completed operation, including scopes with repeated variables. -/
theorem baseCompletion_preserves_restricted (dom : V → Set A) {w : A → A → A → A}
    (hc : Term.Conservative w) (hfree : SemilatticeFree dom w)
    {R : Set (I → A)} (hw : IsPolymorphism (indexed w) R) (scope : I → V) :
    IsPolymorphism (indexed (baseCompletion w)) {t ∈ R | ∀ i, t i ∈ dom (scope i)} := by
  let j (v : V) : FreeDomain w := ⟨dom v,fun a b hab ⟨_,ha,hb⟩ => hfree a b hab ⟨v,ha,hb⟩⟩
  exact complete_preserves_restricted (fun t : FreeDomain w => t.val) hc hw (j ∘ scope)

end NspFormalization.FiniteGMM
