import NspFormalization.StandardNativeOrientedQueries
import NspFormalization.StandardSearchRecursion

namespace NspFormalization.StandardNativeOrientedSearchTime

open StandardIndexEncoding (valid_time)
open StandardRowQueries (Packet encPacket occurrences_time)
open StandardParentStateSize (prod_length)
open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

universe v p
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section SavedParameter

variable {J U T : Type} {ej : J ↪ List Bool} {eu : U ↪ List Bool} {et : T ↪ List Bool}

private theorem iterate_saved (step : J → T → T) (j : J) (t : T) (n : Nat) :
    ((fun x : J × T => (x.1,step x.1 x.2))^[n]) (j,t) = (j, (step j)^[n] t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih _

/-- Carry unchanged data through a bounded loop while reusing its existing state invariant. -/
private theorem iterate_saved_time {count : U → Nat} {start : U → T} {step : J → T → T}
    (hf : ComputableInPolyTime count eu encUnary) (hs : ComputableInPolyTime start eu et)
    (ht : ComputableInPolyTime (fun x : J × T => step x.1 x.2) (encProd ej et) et)
    (inv : U → T → Prop) (hstart : ∀ x, inv x (start x))
    (hstep : ∀ j x s, inv x s → inv x (step j s))
    (size : Nat → Nat) (hpoly : Cslib.PolynomiallyBounded size) (hmono : Monotone size)
    (hbound : ∀ x s, inv x s → (et s).length ≤ size (eu x).length) :
    ComputableInPolyTime (fun x : J × U => (step x.1)^[count x.2] (start x.2)) (encProd ej eu) et := by
  let bound := fun x : J × U => (encProd ej eu x).length + size (encProd ej eu x).length
  have hb : PolyBounded (fun x : J × U => (encProd ej eu x).length) bound :=
    ⟨fun n => n + size n, Cslib.PolynomiallyBounded.id.add hpoly, fun _ => le_rfl⟩
  have h := (iterate_spec (hf.comp (snd ej eu)) ((fst ej eu).prod (hs.comp (snd ej eu)))
    ((fst ej et).prod ht) (fun x _ s => s.1 = x.1 ∧ inv x.2 s.2)
    (fun x => ⟨rfl,hstart x.2⟩) (fun x _ s _ h => ⟨h.1,hstep s.1 x.2 s.2 h.2⟩)
    hb (fun x _ s _ h => by
      have hx : (eu x.2).length ≤ (encProd ej eu x).length := by rw [prod_length]; omega
      have hz := (hbound x.2 s.2 h.2).trans (hmono hx)
      rw [prod_length, h.1]
      change _ ≤ (encProd ej eu x).length + size (encProd ej eu x).length
      rw [prod_length] at hz ⊢
      omega)).1
  apply h.snd'.of_enc_eq
  rintro ⟨j,x⟩
  exact congrArg (fun s : J × T => et s.2) (iterate_saved step j (start x) (count x)).symm

end SavedParameter

section Native

variable [DecidableEq S] [Finite S] [∀ s t, Finite (A.Colour s t)]
variable {J : Type} {ej : J ↪ List Bool} (oracle : J → Packet A → Bool)
variable (hOracle : ComputableInPolyTime (fun x : J × Packet A => oracle x.1 x.2)
  (encProd ej encPacket) encBool)

include hOracle in
private theorem weakSolve_time (n : Nat) : ComputableInPolyTime
    (fun x : J × StandardWeakRowQuery.Request A => StandardWeakStarCompiler.solve n (oracle x.1) x.2)
    (encProd ej StandardWeakRowQuery.encRequest) encBool := by
  let er := StandardWeakRowQuery.encRequest (A := A)
  have hq := snd ej er
  have hg := (StandardWeakStarCompiler.solve_time n (fun _ : Packet A => true) (const true)).comp hq
  have hq' := hOracle.comp ((fst ej er).prod (StandardWeakStarCompiler.compiled_time.comp hq))
  convert bool_and.comp (hg.prod hq') using 1
  funext x
  simp [StandardWeakStarCompiler.solve]

include hOracle in
private theorem weakMinimize_time (n : Nat) : ComputableInPolyTime
    (fun x : J × StandardWeakRowQuery.Request A => StandardWeakRowScan.minimize n (oracle x.1) x.2)
    (encProd ej StandardWeakRowQuery.encRequest) StandardWeakRowScan.encTargets := by
  open StandardWeakRowScan in
  let es := encState (A := A)
  have hs := snd ej es
  have hp := hs.fst'
  have htodo := hs.snd'.fst'
  have hcur := hs.snd'.snd'
  have htrial := trial_time.comp hs
  have htest := (weakSolve_time oracle hOracle n).comp
    ((fst ej es).prod (withTargets_time.comp (hp.prod htrial)))
  have hstep : ComputableInPolyTime (fun x : J × State A => step n (oracle x.1) x.2)
      (encProd ej es) es :=
    ite (decide_eq' htodo (const [])) hs
      (hp.prod (((listTail encNat).comp htodo).prod (ite htest hcur htrial)))
  have hg : Cslib.PolynomiallyBounded (fun n => 5*n+2) :=
    ((Cslib.PolynomiallyBounded.const 5).mul Cslib.PolynomiallyBounded.id).add
      (Cslib.PolynomiallyBounded.const 2)
  have hi := iterate_saved_time (length_list' targetList_time) start_time hstep Bounded start_bounded
    (fun j x s h => step_bounded n (oracle j) x s h) (fun n => 5*n+2) hg (by intro x y h; dsimp only; omega) state_bound
  exact hi.snd'.snd'

include hOracle in
private theorem weakRestart_time (n : Nat) : ComputableInPolyTime
    (fun x : J × StandardWeakRowRestart.Input A => StandardWeakRowRestart.solve n (oracle x.1) x.2)
    (encProd ej StandardWeakRowRestart.encInput) StandardWeakRowRestart.encAnswer := by
  open StandardWeakRowRestart in
  let es := encState (A := A)
  have hJ := fst ej es
  have hs := snd ej es
  have hp := hs.fst'
  have ht := hs.snd'.fst'
  have hc := hs.snd'.snd'
  have hq := ((StandardWeakRowScan.request_time).comp current_time).comp hs
  have hq' := hJ.prod hq
  have hb := (weakSolve_time oracle hOracle n).comp hq'
  have hbad := (weakMinimize_time oracle hOracle n).comp hq'
  have hu := unite_time.comp (hp.snd'.prod (hc.prod hbad))
  have h : ComputableInPolyTime (fun x : J × State A => step n (oracle x.1) x.2)
      (encProd ej es) es := by
    apply (ite (decide_eq' ht (const 0))
      (ite hb (hp.prod ((const 1).prod hc))
        (ite (decide_eq' hbad (const [])) (hp.prod ((const 2).prod hc))
          (hp.prod ((const 0).prod hu)))) hs).of_enc_eq
    intro x
    by_cases hz : x.2.2.1 = 0 <;> simp [StandardWeakRowRestart.step,hz,Function.comp_apply,es,encState]
  have hg : Cslib.PolynomiallyBounded (fun n => 3*n+2*statusBound+2) :=
    (((Cslib.PolynomiallyBounded.const 3).mul Cslib.PolynomiallyBounded.id).add
      (Cslib.PolynomiallyBounded.const (2*statusBound))).add (Cslib.PolynomiallyBounded.const 2)
  have hi := iterate_saved_time fuel_time start_time h Bounded start_bounded
    (fun j x s h => step_bounded n (oracle j) x s h) (fun n => 3*n+2*statusBound+2)
    hg (by intro x y h; dsimp only; omega) state_bound
  exact answer_time.comp (hi.comp ((fst ej encInput).prod (seed_time.comp (snd ej encInput))))

include hOracle in
private theorem graph_time (n : Nat) : ComputableInPolyTime
    (fun x : J × StandardRowTable.Input A => StandardRowTable.graph (StandardWeakRowRestart.solve n (oracle x.1)) x.2)
    (encProd ej StandardRowTable.encInput) StandardRowTable.encGraph := by
  open StandardRowTable in
  let e := encProd ej (encInput (A := A))
  have hc := centres_time.comp (snd ej (encInput (A := A)))
  refine hc.prod ?_
  apply mapWithInput hc
  have hx := fst e encNat
  have hcentre := snd e encNat
  have hreq := request_time.comp (hx.snd'.prod hcentre)
  exact hcentre.prod ((weakRestart_time oracle hOracle n).comp (hx.fst'.prod hreq))

include hOracle in
private theorem nativeRound_time (n : Nat) : ComputableInPolyTime
    (fun x : J × Packet A => StandardChildController.nativeRound n (oracle x.1) x.2)
    (encProd ej encPacket) StandardChildController.encResult := by
  open StandardChildRound in
  let es := encState (A := A)
  have hs := snd ej es
  have hscan := StandardRowTable.scan_time.comp ((graph_time oracle hOracle n).comp
    ((fst ej es).prod (rowInput_time.comp hs)))
  have hdispatch := dispatch_time.comp (hs.prod hscan)
  have hdone := finish_time.comp (hs.prod (const (encOut := encFinish) (2,[])))
  have hstep : ComputableInPolyTime
      (fun x : J × State A => step (StandardWeakRowRestart.solve n (oracle x.1)) x.2)
      (encProd ej es) es := by
    apply (ite (decide_eq' hs.snd'.snd'.fst' (const 0))
      (ite (decide_eq' (pending_time.comp hs) (const [])) hdone hdispatch) hs).of_enc_eq
    intro x
    simp [StandardChildRound.step,Function.comp_def,es]
  have hf := unary_succ.comp (length_list' (occurrences_time (A := A)))
  exact iterate_saved_time hf start_time hstep Bounded start_bounded
    (fun j x s h => step_bounded (StandardWeakRowRestart.solve n (oracle j)) x s h)
    bound bound_poly (by intro x y h; unfold bound; gcongr) state_size

include hOracle in
private theorem baseTest_time (n : Nat) : ComputableInPolyTime
    (fun x : J × Packet A => StandardChildController.baseTest n (oracle x.1) x.2)
    (encProd ej encPacket) encBool := by
  open StandardRowQueries in
  have hp := snd ej (encPacket (A := A))
  have hg := (StandardChildController.baseTest_time n (fun _ : Packet A => true) (const true)).comp hp
  have hq := compiled_time.comp ((const (encOut := encRow) baseRow).prod hp)
  have hq' := hOracle.comp ((fst ej encPacket).prod hq)
  convert bool_and.comp (hg.prod hq') using 1
  funext x
  simp [StandardChildController.baseTest]

include hOracle in
private theorem finalTest_time (n : Nat) : ComputableInPolyTime
    (fun x : J × StandardRowOrder.Request A => StandardRowOrder.solve n (oracle x.1) x.2)
    (encProd ej StandardRowOrder.encRequest) encBool := by
  let er := StandardRowOrder.encRequest (A := A)
  have hq := snd ej er
  have hg := (StandardRowOrder.solve_time n (fun _ : Packet A => true) (const true)).comp hq
  have hq' := hOracle.comp ((fst ej er).prod (StandardRowOrder.compiled_time.comp hq))
  convert bool_and.comp (hg.prod hq') using 1
  funext x
  simp [StandardRowOrder.solve]

include hOracle in
private theorem dispatch_time (n : Nat) : ComputableInPolyTime
    (fun x : J × (Packet A × StandardChildController.RoundResult A) =>
      StandardChildController.dispatch n (oracle x.1) x.2.1 x.2.2)
    (encProd ej (encProd encPacket StandardChildController.encResult)) StandardChildController.encState := by
  open StandardChildController in
  let e := encProd (encPacket (A := A)) (encResult (A := A))
  have hx := snd ej e
  have hI := hx.fst'
  have hr := hx.snd'
  have ht := hr.snd'.snd'.fst'
  have hc := hr.snd'.snd'.snd'
  have hg := mergeGuard_time.comp (hI.prod hc)
  have hm := merged_time.comp (hI.prod hc)
  have hf := (finalTest_time oracle hOracle n).comp ((fst ej e).prod (hr.snd'.fst'.prod hI))
  have h := ite (decide_eq' ht (const 2)) ((const (encOut := encBool) false).prod (hf.prod hI))
    (ite (bool_and.comp ((decide_eq' ht (const 3)).prod hg))
      ((const true).prod ((const false).prod hm)) ((const false).prod ((const false).prod hI)))
  apply h.of_enc_eq
  intro x
  simp [dispatch, encState]

include hOracle in
/-- The native child runtime is polynomial with an input-dependent next-query oracle,
    provided that the oracle is jointly polynomial in its saved parameter and query. -/
theorem solveNative_saved_time (n : Nat) : ComputableInPolyTime
    (fun x : J × Packet A => StandardChildController.solveNative n (oracle x.1) x.2)
    (encProd ej encPacket) encBool := by
  open StandardChildController in
  let e := encPacket (A := A)
  let es := encState (A := A)
  have hJ := fst ej es
  have hs := snd ej es
  have hI := hs.snd'.snd'
  have hb := (baseTest_time oracle hOracle n).comp (hJ.prod hI)
  have hr := (nativeRound_time oracle hOracle n).comp (hJ.prod hI)
  have hd := (dispatch_time oracle hOracle n).comp (hJ.prod (hI.prod hr))
  have hstep : ComputableInPolyTime
      (fun x : J × State A => step n (oracle x.1) (nativeRound n (oracle x.1)) x.2)
      (encProd ej es) es :=
    ite hs.fst' (ite hb hd ((const false).prod ((const false).prod hI))) hs
  have hp : Cslib.PolynomiallyBounded (fun n => 6+(2*n+2)*n) :=
    (Cslib.PolynomiallyBounded.const 6).add ((((Cslib.PolynomiallyBounded.const 2).mul
      Cslib.PolynomiallyBounded.id).add (Cslib.PolynomiallyBounded.const 2)).mul
      Cslib.PolynomiallyBounded.id)
  have hi := iterate_saved_time fuel_time start_time hstep
    (fun x s => StandardRowStateSize.ChildState x s.2.2) StandardRowStateSize.initial_state
    (fun j x s h => step_state n (oracle j) (nativeRound n (oracle j)) x s h)
    (fun n => 6+(2*n+2)*n) hp (by intro x y h; dsimp only; gcongr) state_bound
  have hf := snd ej e
  have hv := (valid_time (A := A) (n+1)).comp (listAppend' hf.fst' hf.snd')
  exact bool_and.comp (hv.prod hi.snd'.fst')

/-- The immutable packet used to recover windows is the actual initial
    display packet of each child call. -/
def solveChild (D : S → Bool) (n : Nat) (next : Packet A → Bool) (J : Packet A) : Bool :=
  StandardChildController.solveNative n (StandardNativeOrientedQueries.orientedNext D J next) J

theorem solveChild_time (D : S → Bool) (n : Nat) (next : Packet A → Bool)
    (hn : ComputableInPolyTime next encPacket encBool) :
    ComputableInPolyTime (solveChild D n next) encPacket encBool := by
  let e := encPacket (A := A)
  have h := solveNative_saved_time (ej := e)
    (fun J K => StandardNativeOrientedQueries.orientedNext D J next K)
    (StandardNativeOrientedQueries.orientedNext_time D next hn) n
  have hdiag : ComputableInPolyTime (fun J : Packet A => (J,J)) e (encProd e e) := id'.prod id'
  exact (h.comp hdiag).of_enc_eq (fun _ => rfl)

end Native

section Rank

open StandardSearchRecursion (RankConfig flat flat_time inputPacket inputPacket_time)

/-- The parent scope and display components are shared with the native rank;
    the direction table determines how its child queries are interpreted. -/
structure OrientedRank (A : Palette.{0,v,0} S X) where
  layout : RankConfig.{v,p} A
  direction : S → Bool

variable [DecidableEq S] (r : OrientedRank.{v,p} A)

noncomputable def base (n : Nat) (next : Packet A → Bool) (I : Packet A) : Bool :=
  solveChild r.direction n next (StandardDisplayPacket.base r.layout.scope r.layout.component I)

noncomputable def separation (n : Nat) (next : Packet A → Bool) (q : StandardParentOracle.Request A) : Bool :=
  solveChild r.direction n next (StandardDisplayPacket.separation r.layout.scope r.layout.component q.1 q.2.1 q.2.2)

noncomputable def rankStep (n : Nat) (next : Packet A → Bool) : Packet A → Bool :=
  StandardParentOracle.solvePacket r.layout.scope n (base r n next) (separation r n next)

noncomputable def solveRanks (leaf : Packet A → Bool) : Nat → List (OrientedRank.{v,p} A) → Packet A → Bool
  | _, [] => leaf
  | n, r :: rs => rankStep r n (solveRanks leaf (n+1) rs)

section Time

variable [Finite S] [∀ s t, Finite (A.Colour s t)]

theorem rankStep_time (n : Nat) (next : Packet A → Bool)
    (hn : ComputableInPolyTime next encPacket encBool) :
    ComputableInPolyTime (rankStep r n next) encPacket encBool :=
  StandardParentOracle.solvePacket_time r.layout.scope n _ _
    ((solveChild_time r.direction n next hn).comp (StandardDisplayPacket.base_time r.layout.scope r.layout.component))
    ((solveChild_time r.direction n next hn).comp (StandardDisplayPacket.separation_time r.layout.scope r.layout.component))

theorem solveRanks_time (leaf : Packet A → Bool) (hl : ComputableInPolyTime leaf encPacket encBool)
    (n : Nat) (rs : List (OrientedRank.{v,p} A)) :
    ComputableInPolyTime (solveRanks leaf n rs) encPacket encBool := by
  induction rs generalizing n with
  | nil => exact hl
  | cons r rs ih => exact rankStep_time r n _ (ih (n+1))

theorem solveInput_time (leaf : Packet A → Bool) (hl : ComputableInPolyTime leaf encPacket encBool)
    (n : Nat) (rs : List (OrientedRank.{v,p} A)) : ComputableInPolyTime
    (fun F => solveRanks leaf n rs (inputPacket F)) (StandardIndexEncoding.encInput A) encBool :=
  (solveRanks_time leaf hl n rs).comp inputPacket_time

end Time
end Rank

end NspFormalization.StandardNativeOrientedSearchTime
