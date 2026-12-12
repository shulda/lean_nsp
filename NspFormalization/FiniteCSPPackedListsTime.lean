import NspFormalization.FiniteCSPPackedLists
import NspFormalization.FiniteSaturationTime

namespace NspFormalization.FiniteCSPPackedLists

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {V A : Type} (eV : V ↪ List Bool) (eA : A ↪ List Bool)

abbrev encRow : Row V A ↪ List Bool := encList (encProd eV eA)

abbrev encEntry : Entry V A ↪ List Bool := encProd (encList eV) (encList (encRow eV eA))

abbrev encBank : Bank V A ↪ List Bool := encList (encEntry eV eA)

local notation "ec" => encProd eV eA
local notation "er" => encRow eV eA
local notation "et" => encEntry eV eA
local notation "eb" => encBank eV eA

variable [DecidableEq V] [DecidableEq A]

private theorem compatible_time : ComputableInPolyTime
    (fun p : (V × A) × (V × A) => compatible p.1 p.2) (encProd ec ec) encBool :=
  let hx := fst ec ec
  let hy := snd ec ec
  ComputableInPolyTime.ite (decide_eq' hx.fst' hy.fst') (decide_eq' hx.snd' hy.snd') (const true)

theorem agree_time : ComputableInPolyTime (fun p : Row V A × Row V A => agree p.1 p.2)
    (encProd er er) encBool := by
  unfold agree
  apply allWithInput (fst er er)
  let ep := encProd er er
  let eq := encProd ep ec
  apply allWithInput (fst ep ec).snd'
  exact (compatible_time eV eA).comp ((fst eq ec).snd'.prod (snd eq ec))

theorem supported_time : ComputableInPolyTime (fun p : Bank V A × Row V A => supported p.1 p.2)
    (encProd eb er) encBool := by
  unfold supported
  apply allWithInput (fst eb er)
  let ep := encProd eb er
  let eq := encProd ep et
  apply anyWithInput (snd ep et).snd'
  exact (agree_time eV eA).comp ((fst eq er).fst'.snd'.prod (snd eq er))

theorem pass_time : ComputableInPolyTime (pass (V := V) (A := A)) eb eb := by
  unfold pass
  apply mapWithInput id'
  let ep := encProd eb et
  have hrows : ComputableInPolyTime (fun p : Bank V A × Entry V A => p.2.2.filter (supported p.1))
      ep (encList er) := by
    apply filterWithInput (snd eb et).snd'
    exact (supported_time eV eA).comp ((fst ep er).fst'.prod (snd ep er))
  exact (snd eb et).fst'.prod hrows

private theorem length_encList_mono {T : Type} (e : T ↪ List Bool) {ls ms : List T}
    (h : ls.Sublist ms) : ((encList e) ls).length ≤ ((encList e) ms).length := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih =>
      rw [encList_cons, List.length_append]
      omega
  | cons_cons _ _ ih =>
      rw [encList_cons, encList_cons, List.length_append, List.length_append]
      omega

private theorem length_encList_map_le {T : Type} (e : T ↪ List Bool) (f : T → T) (xs : List T)
    (hf : ∀ x, (e (f x)).length ≤ (e x).length) :
    ((encList e) (xs.map f)).length ≤ ((encList e) xs).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
      rw [List.map_cons, encList_cons, encList_cons, List.length_append, List.length_append,
        length_delimit, length_delimit]
      have hx := hf x
      omega

/-- A support deletion retains scopes and only deletes existing rows. -/
theorem pass_encoding_length_le (bank : Bank V A) : (eb (pass bank)).length ≤ (eb bank).length := by
  apply length_encList_map_le
  intro t
  change ((delimit ((encList eV) t.1)) ++ (encList er) (t.2.filter (supported bank))).length ≤ _
  change _ ≤ ((delimit ((encList eV) t.1)) ++ (encList er) t.2).length
  simp only [List.length_append]
  exact Nat.add_le_add_left (length_encList_mono er List.filter_sublist) _

/-- Every variable-length propagation loop over an explicit bank has bit-time polynomial
in that bank's encoding and the number of passes. The fuel is encoded in unary. -/
theorem run_time : ComputableInPolyTime (fun p : Nat × Bank V A => run p.1 p.2)
    (encProd encUnary eb) eb := by
  let ein := encProd encUnary eb
  let size (x : Nat × Bank V A) := (eb x.2).length
  let good (x : Nat × Bank V A) (_ : Nat) (s : Bank V A) := (eb s).length ≤ size x
  have hinit := snd encUnary eb
  have hsize : PolyBounded (fun x => (ein x).length) size := by
    refine ⟨id, Cslib.PolynomiallyBounded.id, fun x => ?_⟩
    change (eb x.2).length ≤ (delimit (encUnary x.1) ++ eb x.2).length
    simp
  apply (iterate_spec (fst encUnary eb) hinit (pass_time eV eA) good (fun _ => Nat.le_refl _)
    (fun _ _ _ _ hs => (pass_encoding_length_le eV eA _).trans hs) hsize
    (fun _ _ _ _ hs => hs)).1

omit [DecidableEq V] [DecidableEq A] in
theorem mass_time : ComputableInPolyTime (mass (V := V) (A := A)) eb encUnary := by
  apply length_list'
  exact flatMapWithInput id' (snd eb et).snd'

/-- Encoded normalization is polynomial in the given explicit bank alone. -/
theorem normalize_time : ComputableInPolyTime (normalize (V := V) (A := A)) eb eb :=
  (run_time eV eA).comp ((mass_time eV eA).prod id')

end NspFormalization.FiniteCSPPackedLists
