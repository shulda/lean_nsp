import NspFormalization.FiniteDirectedReach
import NspFormalization.FiniteSaturationTime

namespace NspFormalization.FiniteDirectedReach

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {A P : Type} [DecidableEq A] (eA : A ↪ List Bool) (eP : P ↪ List Bool)

private theorem contains_time : ComputableInPolyTime (fun x : List A × A => x.1.contains x.2)
    (encProd (encList eA) eA) encBool := by
  let eL := encList eA
  let e := encProd eL eA
  have h := anyWithInput (test := fun (p : List A × A) (a : A) => decide (a = p.2)) (fst eL eA)
    (decide_eq' (snd e eA) (fst e eA).snd' : ComputableInPolyTime
      (fun p : (List A × A) × A => decide (p.2 = p.1.2)) (encProd e eA) encBool)
  apply h.of_enc_eq
  intro x
  apply congrArg encBool
  exact Bool.eq_iff_iff.mpr (by simp [List.any_eq_true])

variable {edge : P → A → A → Bool}
variable (hEdge : ComputableInPolyTime (fun s : P × (A × A) => edge s.1 s.2.1 s.2.2)
    (encProd eP (encProd eA eA)) encBool)

include hEdge in
/-- One round of the literal search is polynomial in the edge parameters,
    vertex enumeration and currently reached vertices. -/
theorem expand_time : ComputableInPolyTime
    (fun s : (P × List A) × List A => expand s.1.2 (edge s.1.1) s.2)
    (encProd (encProd eP (encList eA)) (encList eA)) (encList eA) := by
  let eL := encList eA
  let eV := encProd eP eL
  let eS := encProd eV eL
  let eY := encProd eS eA
  unfold expand
  apply filterWithInput (fst eV eL).snd'
  have hseen := (fst eS eA).snd'
  have hy := snd eS eA
  have h₁ := (contains_time eA).comp (hseen.prod hy)
  have h₂ : ComputableInPolyTime
      (fun r : ((P × List A) × List A) × A => r.1.2.any (fun x => edge r.1.1.1 x r.2)) eY encBool := by
    apply anyWithInput hseen
    have hp := (fst eY eA).fst'.fst'.fst'
    have hx := snd eY eA
    have hY := (fst eY eA).snd'
    exact hEdge.comp (hp.prod (hx.prod hY))
  exact bool_or.comp (h₁.prod h₂)

/-- Filtering an enumeration bounds bits as well as the number of occurrences. -/
theorem expand_encoding_length_le (vertices : List A) (next : A → A → Bool) (seen : List A) :
    (encList eA (expand vertices next seen)).length ≤ (encList eA vertices).length := by
  unfold expand
  let pred (y : A) := seen.contains y || seen.any (fun x => next x y)
  change (encList eA (vertices.filter pred)).length ≤ (encList eA vertices).length
  induction vertices with
  | nil => rfl
  | cons a xs ih =>
    cases h : pred a <;>
      simp only [List.filter_cons,h,Bool.false_eq_true,ite_false,ite_true,encList_cons,List.length_append] <;> omega

private theorem prod_length {U V : Type} (e : U ↪ List Bool) (f : V ↪ List Bool) (p : U × V) :
    (encProd e f p).length = 2 * (e p.1).length + 1 + (f p.2).length := by
  change (delimit (e p.1) ++ f p.2).length = _
  rw [List.length_append, length_delimit]

include hEdge in
/-- Bit-time of the enumerated reachability search, with a polynomial edge
    predicate reading the supplied static parameters. -/
theorem reachable_time : ComputableInPolyTime
    (fun p : (P × List A) × A => reachable p.1.2 (edge p.1.1) p.2)
    (encProd (encProd eP (encList eA)) eA) (encList eA) := by
  let eL := encList eA
  let eV := encProd eP eL
  let eS := encProd eV eL
  let eX := encProd eV eA
  let start (p : (P × List A) × A) := (p.1, [p.2])
  let step (s : (P × List A) × List A) := (s.1, expand s.1.2 (edge s.1.1) s.2)
  have hf := length_list' (fst eV eA).snd'
  have hstart : ComputableInPolyTime start eX eS :=
    (fst eV eA).prod ((cons eA).comp ((snd eV eA).prod (const [])))
  have hstep : ComputableInPolyTime step eS eS := (fst eV eL).prod (expand_time eA eP hEdge)
  let good (p : (P × List A) × A) (_ : Nat) (s : (P × List A) × List A) :=
    s.1 = p.1 ∧ (eL s.2).length ≤ max (eL p.1.2).length (eL [p.2]).length
  have hbegin (p : (P × List A) × A) : good p 0 (start p) := ⟨rfl, Nat.le_max_right _ _⟩
  have hnext (p : (P × List A) × A) (n : Nat) (s : (P × List A) × List A) (hs : good p n s) :
      good p (n + 1) (step s) := by
    refine ⟨hs.1, ?_⟩
    change (eL (expand s.1.2 (edge s.1.1) s.2)).length ≤ _
    rw [hs.1]
    exact (expand_encoding_length_le eA _ _ _).trans (Nat.le_max_left _ _)
  let size (p : (P × List A) × A) := 3 * (eX p).length + 1
  have hb : PolyBounded (fun p => (eX p).length) size := by
    refine ⟨fun n => 3 * n + 1, ?_, fun _ => le_rfl⟩
    exact ((Cslib.PolynomiallyBounded.const 3).mul Cslib.PolynomiallyBounded.id).add
      (Cslib.PolynomiallyBounded.const 1)
  have hbound (p : (P × List A) × A) (i : Nat) (s : (P × List A) × List A) (hs : good p i s) :
      (eS s).length ≤ size p := by
    have hv : (eL p.1.2).length ≤ (eV p.1).length := by
      change _ ≤ (encProd eP eL p.1).length
      rw [prod_length]
      omega
    have singleton : (eL [p.2]).length = 2 * (eA p.2).length + 1 := by
      change (encList eA [p.2]).length = _
      rw [encList_cons, List.length_append, length_delimit]
      rfl
    have h := hs.2
    rw [singleton] at h
    change (encProd eV eL s).length ≤ 3 * (encProd eV eA p).length + 1
    simp only [prod_length, hs.1]
    omega
  have hrun := (iterate_spec hf hstart hstep good hbegin (fun p n s _ hs => hnext p n s hs)
    hb (fun p n s _ hs => hbound p n s hs)).1
  have hresult (p : P × List A) (xs : List A) (n : Nat) :
      step^[n] (p, xs) = (p, (expand p.2 (edge p.1))^[n] xs) := by
    induction n generalizing xs with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact ih _
  apply hrun.snd'.of_enc_eq
  intro p
  exact congrArg (fun s : (P × List A) × List A => eL s.2) (hresult p.1 [p.2] p.1.2.length).symm

end NspFormalization.FiniteDirectedReach
