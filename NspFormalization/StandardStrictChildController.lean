import NspFormalization.StandardStrictRowTrial
import NspFormalization.StandardChildController
import Mathlib.Data.List.Dedup

namespace NspFormalization.StandardStrictChildController

open StandardIndexEncoding StandardRowQueries
open StandardRowOrder (Order)
open StandardChildRound (orderAt mergeDisplay mergeLabels)
open StandardChildController (RoundResult LocalContracts)
open StandardRowStateSize (ChildState)
open RowSearch

universe v w

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

/-- Use the existing row compiler with no temporary contractions. -/
def test [DecidableEq S] (n : Nat) (next : Packet A → Bool) (I : Packet A)
    (d x : Nat) (T : List Nat) : Bool :=
  StandardWeakStarCompiler.solve n next (((d,x,true,T),[]),I)

def displays (I : Packet A) : List Nat :=
  ((StandardRowOrder.active I).map Prod.fst).dedup

def blocks (I : Packet A) (d : Nat) : List Nat :=
  (StandardRowTable.centres (d,[],I)).dedup

inductive ScanResult where
  | complete (os : Order)
  | merge (d : Nat) (labels : List Nat)
  | reject

def scan [DecidableEq S] (n : Nat) (next : Packet A → Bool) (I : Packet A) : List Nat → ScanResult
  | [] => .complete []
  | d::ds =>
    match (Family.strictTrial (test n next I d) (blocks I d)).outcome with
    | .order xs =>
      match scan n next I ds with
      | .complete os => .complete (xs.map (fun x => (d,x)) ++ os)
      | rest => rest
    | .merge C => .merge d C
    | .reject => .reject

/-- Encode a completed order or a forced merger in the controller's existing state format. -/
def round [DecidableEq S] (n : Nat) (next : Packet A → Bool) (I : Packet A) : RoundResult A :=
  match scan n next I (displays I) with
  | .complete os => (I,os,2,[])
  | .merge d C => (I,[],3,C.map (fun x => (d,x)))
  | .reject => (I,[],1,[])

def solve [DecidableEq S] (n : Nat) (next : Packet A → Bool) (J : Packet A) : Bool :=
  StandardChildController.solve n next (round n next) J

section Semantics

variable [DecidableEq S] {W : Type w} (G : Assembly Nat Nat W)

def ScanCorrect (ds : List Nat) (r : ScanResult) : Prop :=
  match r with
  | .complete os => (∀ k ∈ os, k.1 ∈ ds) ∧
      ∀ d ∈ ds, (orderAt os d).Nodup ∧ (∀ x, x ∈ orderAt os d ↔ x ∈ (G.family d).active) ∧
        (G.family d).StrictRows (orderAt os d)
  | .merge d C => d ∈ ds ∧ G.MergeCertificate d C
  | .reject => ¬ ∃ a : W, G.Full a

private theorem read_mapped (xs : List Nat) (d e : Nat) :
    orderAt (xs.map (fun x => (d,x))) e = if d = e then xs else [] := by
  induction xs with
  | nil => by_cases h : d = e <;> simp [orderAt,h]
  | cons x xs ih =>
    by_cases h : d = e
    · simp [orderAt,h] at ih ⊢
      exact ih
    · simp [orderAt,h] at ih ⊢

private theorem read_absent (os : Order) (ds : List Nat) (e : Nat)
    (hs : ∀ k ∈ os, k.1 ∈ ds) (he : e ∉ ds) : orderAt os e = [] := by
  cases h : orderAt os e with
  | nil => rfl
  | cons x xs =>
    exfalso
    have hm : x ∈ orderAt os e := h.symm ▸ List.mem_cons_self
    exact he (hs (e,x) ((StandardChildRound.mem_orderAt os e x).mp hm))

theorem scan_correct (I : Packet A) (n : Nat) (next : Packet A → Bool)
    (hs : G.Scoped) (hm : StandardChildRound.Matches G I)
    (ht : ∀ d ∈ G.displays, (G.family d).TrialCorrect (blocks I d)
      (Family.strictTrial (test n next I d) (blocks I d)))
    (ds : List Nat) (hd : ds ⊆ G.displays) (hn : ds.Nodup) :
    ScanCorrect G ds (scan n next I ds) := by
  induction ds with
  | nil => simp [scan,ScanCorrect]
  | cons d ds ih =>
    have hdisplay : d ∈ G.displays := hd List.mem_cons_self
    have htail : ds ⊆ G.displays := fun _ h => hd (List.mem_cons_of_mem _ h)
    obtain ⟨hdnot,hnd⟩ := List.nodup_cons.mp hn
    have hp := ht d hdisplay
    have hblocks (x : Nat) : x ∈ blocks I d ↔ x ∈ (G.family d).active := by
      simp [blocks,hm.2 d hdisplay]
    cases he : (Family.strictTrial (test n next I d) (blocks I d)).outcome with
    | reject =>
      have hf : ¬ ∃ a : W, (G.family d).full a := by simpa [Family.TrialCorrect,he] using hp
      simp only [scan,he,ScanCorrect]
      rintro ⟨a,ha⟩
      exact hf ⟨a,(hs d hdisplay a).mpr ha⟩
    | merge C =>
      have hh : C ⊆ blocks I d ∧ (∃ x ∈ C, ∃ y ∈ C, x ≠ y) ∧
          ∀ a : W, (G.family d).full a → ∀ x ∈ C, ∀ y ∈ C, ((G.family d).row x).sign a y = .eq :=
        by simpa [Family.TrialCorrect,he] using hp
      simp only [scan,he,ScanCorrect]
      exact ⟨List.mem_cons_self,fun x hx => (hblocks x).mp (hh.1 hx),hh.2.1,
        fun a ha => hh.2.2 a ((hs d hdisplay a).mpr ha)⟩
    | order xs =>
      have hh : xs.Nodup ∧ (∀ x, x ∈ xs ↔ x ∈ blocks I d) ∧ (G.family d).StrictRows xs :=
        by simpa [Family.TrialCorrect,he] using hp
      have hir := ih htail hnd
      cases hr : scan n next I ds with
      | reject =>
        simpa [scan,he,hr,ScanCorrect] using hir
      | merge e C =>
        have hc : e ∈ ds ∧ G.MergeCertificate e C := by simpa [hr,ScanCorrect] using hir
        simp only [scan,he,hr,ScanCorrect]
        exact ⟨List.mem_cons_of_mem _ hc.1,hc.2⟩
      | complete os =>
        have hc : (∀ k ∈ os, k.1 ∈ ds) ∧
            ∀ e ∈ ds, (orderAt os e).Nodup ∧
              (∀ x, x ∈ orderAt os e ↔ x ∈ (G.family e).active) ∧ (G.family e).StrictRows (orderAt os e) :=
          by simpa [hr,ScanCorrect] using hir
        simp only [scan,he,hr,ScanCorrect]
        constructor
        · intro k hk
          rcases List.mem_append.mp hk with hk | hk
          · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hk
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hc.1 k hk)
        · intro e he'
          rw [StandardChildRound.orderAt_append,read_mapped]
          by_cases h : d = e
          · subst e
            simp only [ite_true,read_absent os ds d hc.1 hdnot,List.append_nil]
            exact ⟨hh.1,fun x => (hh.2.1 x).trans (hblocks x),hh.2.2⟩
          · simpa only [ite_eq_right h,List.nil_append] using hc.2 e
              ((List.mem_cons.mp he').resolve_left (Ne.symm h))

private theorem scan_merger_readout {d : Nat} {C : List Nat} (h : C ≠ []) :
    mergeDisplay (C.map (fun x => (d,x))) = d ∧ mergeLabels (C.map (fun x => (d,x))) = C := by
  constructor
  · cases C with
    | nil => exact (h rfl).elim
    | cons x xs => rfl
  · simp [mergeLabels,List.map_map,Function.comp_def]

/-- At every reachable valid child state the strict-row scan and the unchanged
    final-order compiler certify the new child controller. -/
theorem contracts (n : Nat) (next : Packet A → Bool) (J : Packet A)
    (F : Packet A → Assembly Nat Nat W)
    (hl : ∀ I, ChildState J I → valid (n+2) (I.1 ++ I.2) = true →
      LocalContracts F I n next)
    (ht : ∀ I, ChildState J I → valid (n+2) (I.1 ++ I.2) = true →
      (∃ a : W, (F I).base a) → ∀ d ∈ (F I).displays,
      ((F I).family d).TrialCorrect (blocks I d)
        (Family.strictTrial (test n next I d) (blocks I d))) :
    StandardChildController.Contracts n next (round n next) J (fun I => ∃ a, (F I).Full a) := by
  intro I hs hv
  have L := hl I hs hv
  refine ⟨?_,?_⟩
  · intro hn ⟨a,ha⟩
    exact Bool.noConfusion (hn.symm.trans (L.base.mpr ⟨a,ha.1⟩))
  · intro hb
    have hD : displays I ⊆ (F I).displays := by
      intro d hd
      obtain ⟨k,hk,hkd⟩ := List.mem_map.mp (List.mem_dedup.mp hd)
      exact hkd ▸ L.matchKeys.1 k hk
    have hc := scan_correct (F I) I n next L.scope L.matchKeys (ht I hs hv (L.base.mp hb))
      (displays I) hD (List.nodup_dedup _)
    cases he : scan n next I (displays I) with
    | reject => simpa [round,he,ScanCorrect] using hc
    | complete os =>
      have hh : (∀ k ∈ os, k.1 ∈ displays I) ∧
          ∀ d ∈ displays I, (orderAt os d).Nodup ∧
            (∀ x, x ∈ orderAt os d ↔ x ∈ ((F I).family d).active) ∧ ((F I).family d).StrictRows (orderAt os d) :=
        by simpa [he,ScanCorrect] using hc
      have hdisplay (d : Nat) (hd : d ∈ (F I).displays) (hne : ((F I).family d).active ≠ []) :
          d ∈ displays I := by
        obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hne
        have hkey := (StandardChildRound.centres_initial I d x).mp (L.matchKeys.2 d hd ▸ hx)
        exact List.mem_dedup.mpr (List.mem_map.mpr ⟨(d,x),hkey,rfl⟩)
      have hd' (d : Nat) (hd : d ∈ (F I).displays) :
          (orderAt os d).Nodup ∧ (∀ x, x ∈ orderAt os d ↔ x ∈ ((F I).family d).active) ∧
            ((F I).family d).StrictRows (orderAt os d) := by
        by_cases hd0 : d ∈ displays I
        · exact hh.2 d hd0
        · have hnil : ((F I).family d).active = [] := by
            by_contra hn
            exact hd0 (hdisplay d hd hn)
          simp [read_absent os (displays I) d hh.1 hd0,hnil,Family.StrictRows]
      have hguard : StandardRowOrder.guard I os = true := by
        apply (StandardRowOrder.guard_iff I os).mpr
        intro k
        constructor
        · intro hk
          have hd := hD (hh.1 k hk)
          have hh' := ((hd' k.1 hd).2.1 k.2).mp ((StandardChildRound.mem_orderAt os k.1 k.2).mpr hk)
          exact (StandardChildRound.centres_initial I k.1 k.2).mp (L.matchKeys.2 _ hd ▸ hh')
        · intro hk
          have hd := L.matchKeys.1 k hk
          have hh' := (L.matchKeys.2 _ hd).symm ▸ (StandardChildRound.centres_initial I k.1 k.2).mpr hk
          exact (StandardChildRound.mem_orderAt os k.1 k.2).mp (((hd' k.1 hd).2.1 k.2).mpr hh')
      have hfin := L.final os hguard (fun d hd => ⟨(hd' d hd).1,(hd' d hd).2.1⟩)
        (fun d hd => (hd' d hd).2.2)
      simpa [round,he,StandardRowOrder.solve,hv,hguard] using hfin
    | merge d C =>
      have hh : d ∈ displays I ∧ (F I).MergeCertificate d C := by simpa [he,ScanCorrect] using hc
      obtain ⟨x,hx,_,_,_⟩ := hh.2.2.1
      have hn : C ≠ [] := by intro h; simp [h] at hx
      have rr := scan_merger_readout (d := d) hn
      let C' := C.map (fun x => (d,x))
      have hd : mergeDisplay C' ∈ (F I).displays := rr.1.symm ▸ hD hh.1
      have hcert : (F I).MergeCertificate (mergeDisplay C') (mergeLabels C') := by
        simpa [C',rr.1,rr.2] using hh.2
      have hg := StandardChildController.certified_guard (F I) I L.matchKeys C' hd hcert
      simpa [round,he,C'] using And.intro hg (L.merge C' hd hcert)

theorem solve_correct (n : Nat) (next : Packet A → Bool) (J : Packet A)
    (F : Packet A → Assembly Nat Nat W)
    (hl : ∀ I, ChildState J I → valid (n+2) (I.1 ++ I.2) = true → LocalContracts F I n next)
    (ht : ∀ I, ChildState J I → valid (n+2) (I.1 ++ I.2) = true →
      (∃ a : W, (F I).base a) → ∀ d ∈ (F I).displays,
      ((F I).family d).TrialCorrect (blocks I d) (Family.strictTrial (test n next I d) (blocks I d)))
    (hv : valid (n+1) (J.1 ++ J.2) = true) :
    solve n next J = true ↔ ∃ a, (F (StandardRowState.initial J)).Full a :=
  StandardChildController.solve_correct n next (round n next) J _ (contracts n next J F hl ht) hv

end Semantics
end NspFormalization.StandardStrictChildController
