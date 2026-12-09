import NspFormalization.FiniteTermTheorem
import NspFormalization.FineTableWNUBridge

namespace NspFormalization.FineTableSiggers

open FiniteTermTheorem PairTerms StandardLeafTable
universe u v w z
variable {S : Type u} {D : S → Type v} {T : Table.{u,v,w,z} S D}

/-- The same term is evaluated in every sort. -/
theorem eval_tagged (f : Op3 D) {n : Nat} (t : Term n) (s : S) (x : Fin n → D s) :
    t.eval (extend f) (fun i => (⟨s,x i⟩ : Tagged D)) = ⟨s,t.eval (f s) x⟩ := by
  induction t with
  | var i => rfl
  | app a b c ha hb hc => simp only [Term.eval, ha, hb, hc, extend_same]

theorem eval_preserves (p : Poly T) {n : Nat} (t : Term n) (r : T.Relation)
    (x : Fin n → ∀ i : T.Position r, D (T.sort r i)) (hx : ∀ k, T.holds r (x k)) :
    T.holds r (fun i => t.eval (p.op (T.sort r i)) (fun k => x k i)) := by
  induction t with
  | var k => exact hx k
  | app a b c ha hb hc => exact p.preserves r _ _ _ ha hb hc

/-- One syntactic term works in all sorts, not separately chosen operations. -/
theorem common_siggers_term [Finite S] [∀ s, Finite (D s)] (p : Poly T) (hp : WNU p.op) :
    ∃ t : Term 4, (∀ s, Siggers (t.eval (p.op s))) ∧
      (∀ s (x : Fin 4 → D s), ∃ i, t.eval (p.op s) x = x i) ∧
      ∀ r (x : Fin 4 → ∀ i : T.Position r, D (T.sort r i)), (∀ k, T.holds r (x k)) →
        T.holds r (fun i => t.eval (p.op (T.sort r i)) (fun k => x k i)) := by
  obtain ⟨t,ht⟩ := exists_siggers_term (extend p.op) (extend_conservative p.conservative) (extend_wnu hp)
  refine ⟨t,?_,fun s x => t.eval_mem _ (p.conservative s) x,fun r x hx => eval_preserves p t r x hx⟩
  intro s
  constructor
  · intro a
    have he := ht.1 (⟨s,a⟩ : Tagged D)
    rw [eval_tagged p.op t s (fun _ => a)] at he
    exact eq_of_heq (Sigma.mk.inj_iff.mp he).2
  · intro a b c
    have he := ht.2 (⟨s,a⟩ : Tagged D) ⟨s,b⟩ ⟨s,c⟩
    have h₁ : (![⟨s,a⟩,⟨s,b⟩,⟨s,c⟩,⟨s,b⟩] : Fin 4 → Tagged D) =
        fun i => ⟨s,(![a,b,c,b] : Fin 4 → D s) i⟩ := by funext i; fin_cases i <;> rfl
    have h₂ : (![⟨s,b⟩,⟨s,c⟩,⟨s,a⟩,⟨s,a⟩] : Fin 4 → Tagged D) =
        fun i => ⟨s,(![b,c,a,a] : Fin 4 → D s) i⟩ := by funext i; fin_cases i <;> rfl
    rw [h₁,h₂,eval_tagged,eval_tagged] at he
    exact eq_of_heq (Sigma.mk.inj_iff.mp he).2

theorem common_siggers [Finite S] [∀ s, Finite (D s)] (h : ∃ p : Poly T, WNU p.op) :
    ∃ g : (s : S) → (Fin 4 → D s) → D s, (∀ s, Siggers (g s)) ∧
      (∀ s (x : Fin 4 → D s), ∃ i, g s x = x i) ∧
      ∀ r (x : Fin 4 → ∀ i : T.Position r, D (T.sort r i)), (∀ k, T.holds r (x k)) →
        T.holds r (fun i => g (T.sort r i) (fun k => x k i)) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨t,ht,hc,hpres⟩ := common_siggers_term p hp
  exact ⟨fun s => t.eval (p.op s), ht,hc,hpres⟩

end NspFormalization.FineTableSiggers

namespace NspFormalization.FineTableSiggers
open FiniteTermTheorem PairTerms BinaryExtraction NativeSiteRecurrence Cslib.Complexity
open FineTableWNUBridge
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hre : RecurrentRanks A)
include hn hh hno hre

theorem native_siggers :
    ∃ g : (p : S × S) → (Fin 4 → Colour A p) → Colour A p,
      (∀ p, Siggers (g p)) ∧ (∀ p (x : Fin 4 → Colour A p), ∃ i, g p x = x i) ∧
      ∀ r (x : Fin 4 → ∀ i : (table A).Position r, Colour A ((table A).sort r i)),
        (∀ k, (table A).holds r (x k)) →
        (table A).holds r (fun i => g ((table A).sort r i) (fun k => x k i)) :=
  common_siggers (native_common_wnu hn hh hno hre)

end NspFormalization.FineTableSiggers
