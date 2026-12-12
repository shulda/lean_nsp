import NspFormalization.FiniteSaturationTime

namespace NspFormalization.FiniteCSPSolverTime

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {P S : Type}

/-- A local solver step either decides the current instance or returns the
    state whose domains should be examined next. -/
abbrev Reaction (S : Type) := Option Bool × S

/-- Run one node with a bounded number of local domain reductions. Oracle
    calls to lower levels are made by `advance`. -/
def run (advance : S → Reaction S) : Nat → S → Bool
  | 0, _ => false
  | fuel + 1, s =>
    match advance s with
    | (none, next) => run advance fuel next
    | (some answer, _) => answer

@[simp] theorem run_zero (advance : S → Reaction S) (s : S) : run advance 0 s = false := rfl

theorem run_decided {advance : S → Reaction S} {s next : S} {answer : Bool} (fuel : Nat)
    (h : advance s = (some answer, next)) : run advance (fuel + 1) s = answer := by
  simp [run, h]

theorem run_narrowed {advance : S → Reaction S} {s next : S} (fuel : Nat)
    (h : advance s = (none, next)) : run advance (fuel + 1) s = run advance fuel next := by
  simp [run, h]

private abbrev encStatus : Option Bool ↪ List Bool := Cslib.Encoding.encOption encBool

abbrev encReaction (eS : S ↪ List Bool) : Reaction S ↪ List Bool := encProd encStatus eS

private abbrev encMachine (eP : P ↪ List Bool) (eS : S ↪ List Bool) : P × Reaction S ↪ List Bool :=
  encProd eP (encReaction eS)

/-- Once a decision is stored, the clock can continue without calling the
    oracle. A deciding step retains its previous problem state. -/
private def clockStep (advance : P → S → Reaction S) (x : P × Reaction S) : P × Reaction S :=
  if x.2.1.isSome then x else
    let r := advance x.1 x.2.2
    (x.1, r.1, if r.1.isSome then x.2.2 else r.2)

private theorem iterate_decided (advance : P → S → Reaction S) (p : P) (answer : Bool) (s : S)
    (fuel : Nat) : (clockStep advance)^[fuel] (p, some answer, s) = (p, some answer, s) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => rw [Function.iterate_succ_apply', ih]; rfl

private theorem iterate_run (advance : P → S → Reaction S) (p : P) (s : S) (fuel : Nat) :
    (((clockStep advance)^[fuel] (p, none, s)).2.1).getD false = run (advance p) fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    cases he : advance p s with
    | mk o next =>
      cases o with
      | none =>
        have hn : clockStep advance (p, none, s) = (p, none, next) := by simp [clockStep,he]
        rw [hn,ih,run_narrowed fuel he]
      | some answer =>
        have hn : clockStep advance (p, none, s) = (p, some answer, s) := by simp [clockStep,he]
        rw [hn,iterate_decided,run_decided fuel he]
        rfl

private theorem clockStep_time {eP : P ↪ List Bool} {eS : S ↪ List Bool}
    {advance : P → S → Reaction S}
    (hadvance : ComputableInPolyTime (fun x : P × S => advance x.1 x.2)
      (encProd eP eS) (encReaction eS)) :
    ComputableInPolyTime (clockStep advance) (encMachine eP eS) (encMachine eP eS) := by
  let eR := encReaction eS
  have hP := fst eP eR
  have hR := snd eP eR
  have hactive := hR.fst'
  have hstate := hR.snd'
  have hresult := hadvance.comp (hP.prod hstate)
  have test : ComputableInPolyTime (Option.isSome (α := Bool)) encStatus encBool := of_finite _
  have hnew := ite (test.comp hresult.fst') hstate hresult.snd'
  exact ite (test.comp hactive) id' (hP.prod (hresult.fst'.prod hnew))

private theorem encMachine_length (eP : P ↪ List Bool) (eS : S ↪ List Bool)
    (p : P) (o : Option Bool) (s : S) :
    (encMachine eP eS (p,o,s)).length ≤ 2 * (eP p).length + 6 + (eS s).length := by
  have ho : (encStatus o).length ≤ 2 := by
    rcases o with _ | b
    · decide
    · cases b <;> decide
  change (delimit (eP p) ++ (delimit (encStatus o) ++ eS s)).length ≤ _
  simp only [List.length_append, length_delimit]
  omega

/-- Compose polynomial local steps into one solver node. The same source
    parameter is supplied to every oracle call. The invariant bounds only
    live problem states, since a deciding step discards its returned state. -/
theorem run_time {eP : P ↪ List Bool} {eS : S ↪ List Bool}
    {advance : P → S → Reaction S} {fuel : P → Nat} {start : P → S}
    (hadvance : ComputableInPolyTime (fun x : P × S => advance x.1 x.2)
      (encProd eP eS) (encReaction eS))
    (hfuel : ComputableInPolyTime fuel eP encUnary)
    (hstart : ComputableInPolyTime start eP eS)
    (invariant : P → S → Prop) (hbase : ∀ p : P, invariant p (start p))
    (hpreserve : ∀ (p : P) (s next : S), invariant p s →
      advance p s = (none, next) → invariant p next)
    {size : P → Nat} (hsize : PolyBounded (fun p => (eP p).length) size)
    (hbound : ∀ (p : P) (s : S), invariant p s → (eS s).length ≤ size p) :
    ComputableInPolyTime (fun p => run (advance p) (fuel p) (start p)) eP encBool := by
  let init (p : P) : P × Reaction S := (p, none, start p)
  let good (p : P) (_ : Nat) (x : P × Reaction S) := x.1 = p ∧ invariant p x.2.2
  have hInit : ComputableInPolyTime init eP (encMachine eP eS) :=
    id'.prod ((const none).prod hstart)
  have hGood (p : P) (i : Nat) (x : P × Reaction S) (hx : good p i x) :
      good p (i + 1) (clockStep advance x) := by
    rcases x with ⟨q,o,s⟩
    obtain ⟨rfl,hs⟩ := hx
    cases o with
    | some b => exact ⟨rfl,hs⟩
    | none =>
      cases hm : advance q s with
      | mk o next =>
        cases o with
        | none => exact ⟨rfl,by simpa only [clockStep,Option.isSome_none,Bool.false_eq_true,
            ite_false,hm] using hpreserve q s next hs hm⟩
        | some b => exact ⟨rfl,by simpa only [clockStep,Option.isSome_none,Bool.false_eq_true,
            ite_false,hm,Option.isSome_some,ite_true] using hs⟩
  let bound (p : P) := 2 * (eP p).length + 6 + size p
  have hlength : PolyBounded (fun p => (eP p).length) (fun p => (eP p).length) :=
    ⟨id, Cslib.PolynomiallyBounded.id, fun _ => le_rfl⟩
  have hPoly : PolyBounded (fun p => (eP p).length) bound :=
    (((PolyBounded.const 2).mul hlength).add (PolyBounded.const 6)).add hsize
  have hMachine (p : P) (i : Nat) (x : P × Reaction S) (hx : good p i x) :
      (encMachine eP eS x).length ≤ bound p := by
    obtain ⟨q,o,s⟩ := x
    obtain ⟨rfl,hs⟩ := hx
    exact (encMachine_length eP eS q o s).trans (Nat.add_le_add_left (hbound q s hs) _)
  have hClock := (iterate_spec hfuel hInit (clockStep_time hadvance) good
    (fun p => ⟨rfl,hbase p⟩) (fun p i x _ hx => hGood p i x hx) hPoly
    (fun p i x _ hx => hMachine p i x hx)).1
  have decode : ComputableInPolyTime (fun o : Option Bool => o.getD false) encStatus encBool := of_finite _
  apply (decode.comp hClock.snd'.fst').of_enc_eq
  intro p
  exact congrArg encBool (iterate_run advance p (start p) (fuel p)).symm

end NspFormalization.FiniteCSPSolverTime
