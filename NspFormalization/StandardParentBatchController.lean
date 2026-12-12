import NspFormalization.StandardParentBatch
import NspFormalization.StandardParentBatchPrefix

namespace NspFormalization.StandardParentBatchController

open StandardParentBatch StandardParentPartitionState StandardParentQueries StandardIndexEncoding
open StandardIndexedCertificate (Mask problem)
open Cslib.Logic.PL hiding occurrences

universe v p

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {P : Type p} (R : ParentSearch.Scope A P)

def mergeName (a b x : Name) : Name :=
  (x.1, (if block x = block b then block a else block x) :: x.2.tail)

@[simp] theorem strip_mergeName (a b x : Name) : strip (mergeName a b x) = strip x := rfl
@[simp] theorem block_mergeName (a b x : Name) :
    block (mergeName a b x) = if block x = block b then block a else block x := rfl

def merge (I : Packet A) (q : Tag S × Tag S) : Packet A :=
  relabel (mergeName q.1.2 q.2.2) I

theorem original_merge (I : Packet A) (q : Tag S × Tag S) :
    original (merge I q) = original I := by
  simp [original,merge,relabel,stripC,Constraint.relabel,List.map_map,Function.comp_def]; rfl

variable [DecidableEq S] {d : Nat}

theorem merge_valid (I : Packet A) (q : Tag S × Tag S) (hv : valid (d+1) (I.1 ++ I.2) = true) :
    valid (d+1) ((merge I q).1 ++ (merge I q).2) = true := by
  apply relabel_valid (mergeName q.1.2 q.2.2) (d+1) (d+1) I hv (fun _ => rfl)
  intro x hx
  simp only [mergeName,List.length_cons,List.length_tail,((valid_iff _ _).mp hv).2.1 x hx]
  omega

theorem count_merge_lt (I : Packet A) (q : Tag S × Tag S) (hq : q ∈ tests R I)
    (hv : valid (d+1) (I.1 ++ I.2) = true) : count R (merge I q) < count R I := by
  let L := selected R I
  let f : Tag S → Tag S := fun x => (x.1,mergeName q.1.2 q.2.2 x.2)
  let a : Tag S → Tag S → Bool := fun x y => decide (block x.2 = block y.2)
  let b : Tag S → Tag S → Bool := fun x y => a (f x) (f y)
  have he : selected R (merge I q) = L.map f :=
    selected_relabel R _ _ ((valid_iff _ _).mp hv).1
  unfold count
  rw [he,classCount_map]
  change ParentSearch.classCount b L < ParentSearch.classCount a L
  have ha : Equivalence (fun x y => a x y = true) := by
    simp only [a,decide_eq_true_eq]
    exact ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  have hb : Equivalence (fun x y => b x y = true) := by
    simp only [b,a,decide_eq_true_eq]
    exact ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  have hab (x y : Tag S) (h : a x y = true) : b x y = true := by
    have he : block x.2 = block y.2 := of_decide_eq_true h
    simp [b,a,f,he]
  have hne := ne_of_lt ((mem_tests R I q).mp hq).2.2
  obtain ⟨hx,hy⟩ := tests_valid R I q hq
  exact ParentSearch.classCount_strict a b L ha hb hab ⟨q.1,hx,q.2,hy,by simp [a,hne],by simp [b,a,f,hne]⟩

theorem merge_forced (M : Mask A d) (I : Packet A) (q : Tag S × Tag S)
    (hq : q ∈ tests R I) (hv : valid (d+1) (I.1 ++ I.2) = true) (hf : Forced R M I)
    (he : ∀ g : Values X, Witness R M I g →
      ∀ (sa : R.active q.1.1 = true) (sb : R.active q.2.1 = true),
        parent R g q.1 sa = parent R g q.2 sb) :
    Forced R M (merge I q) := by
  intro g hm hg a ha b hb sa sb heq
  rw [original_merge] at hm hg
  have hr := hf g hm hg
  have hgw : Witness R M I g := ⟨hm,original_to_relaxed R g I hg hr⟩
  have hform := ((valid_iff _ _).mp hv).1
  change a ∈ occurrences (relabel (mergeName q.1.2 q.2.2) I) at ha
  change b ∈ occurrences (relabel (mergeName q.1.2 q.2.2) I) at hb
  rw [occurrences_relabel _ _ hform] at ha hb
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  obtain ⟨hqa,hqb⟩ := tests_valid R I q hq
  obtain ⟨hqa,pa⟩ := (selected_iff R I q.1).mp hqa
  obtain ⟨hqb,pb⟩ := (selected_iff R I q.2).mp hqb
  change parent R g x sa = parent R g y sb
  have hh : parent R g q.1 pa = parent R g q.2 pb := he g hgw pa pb
  change block (mergeName q.1.2 q.2.2 x.2) = block (mergeName q.1.2 q.2.2 y.2) at heq
  simp only [block_mergeName] at heq
  by_cases hx' : block x.2 = block q.2.2 <;> by_cases hy' : block y.2 = block q.2.2 <;>
    simp only [hx',hy',ite_true,ite_false] at heq
  · exact hr x hx y hy sa sb (hx'.trans hy'.symm)
  · exact (hr x hx q.2 hqb sa pb hx').trans (hh.symm.trans (hr q.1 hqa y hy pa sb heq))
  · exact (hr x hx q.1 hqa sa pa heq).trans (hh.trans (hr q.2 hqb y hy pb sb hy'.symm))
  · exact hr x hx y hy sa sb heq

variable [∀ s, Nonempty (X s)] (M : Mask A d)

/-- Passing the full batch makes the least relaxed witness exact for the
provisional partition, recovering the original lists. -/
theorem full_batch_recovers (I : Packet A) {w : Values X}
    (hw : Least R M I w) (hsep : StandardParentBatch.Separates R w (tests R I))
    (hv : valid (d+1) (I.1 ++ I.2) = true) (hp : Nonempty (Sigma X)) :
    original I ∈ problem M := by
  apply native_of_exact R M I hv hp w ((annotated_relaxed R M w I).mpr hw.1.1) hw.1.2
  have hr := ((all_relaxed_iff R w I).mp hw.1.2).2.2
  intro x hx y hy sx sy
  refine ⟨hr x hx y hy sx sy, ?_⟩
  intro he
  by_contra hn
  obtain ⟨a,ha,ha'⟩ := representative_exists (selected R I) ((selected_iff R I x).mpr ⟨hx,sx⟩)
  obtain ⟨b,hb,hb'⟩ := representative_exists (selected R I) ((selected_iff R I y).mpr ⟨hy,sy⟩)
  obtain ⟨ha0,sa⟩ := (selected_iff R I a).mp (representatives_subset _ ha)
  obtain ⟨hb0,sb⟩ := (selected_iff R I b).mp (representatives_subset _ hb)
  have he' : parent R w a sa = parent R w b sb :=
    (hr x hx a ha0 sx sa ha').symm.trans (he.trans (hr y hy b hb0 sy sb hb'))
  have hn' : block a.2 ≠ block b.2 := fun h => hn (ha'.trans (h.trans hb'.symm))
  rcases Nat.lt_or_gt_of_ne hn' with hlt | hlt
  · exact hsep (a,b) ((mem_tests R I (a,b)).mpr ⟨ha,hb,hlt⟩) sa sb he'
  · exact hsep (b,a) ((mem_tests R I (b,a)).mpr ⟨hb,ha,hlt⟩) sb sa he'.symm

/-- Each iteration spends two tests on its endpoints and at most
`probeFuel` tests on bisection. The pair carries the actual count of calls. -/
def run (oracle : Packet A → Tests S → Bool) (probeFuel : Nat) :
    Nat → Packet A → Bool × Nat
  | 0, _ => (false,0)
  | fuel + 1, I =>
    if oracle I [] then
      let E := tests R I
      if oracle I E then (true,2) else
        let r := bisect (fun k => oracle I (E.take k)) probeFuel 0 E.length
        match E[r.1 - 1]? with
        | none => (false,2+r.2)
        | some q =>
          let tail := run oracle probeFuel fuel (merge I q)
          (tail.1,2+r.2+tail.2)
    else (false,1)

omit [DecidableEq S] [∀ s, Nonempty (X s)] in
theorem run_calls (oracle : Packet A → Tests S → Bool) (probeFuel fuel : Nat)
    (I : Packet A) : (run R oracle probeFuel fuel I).2 ≤ fuel * (probeFuel + 2) := by
  induction fuel generalizing I with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    rw [run, Nat.succ_mul]
    split
    · dsimp only
      split
      · omega
      · dsimp only
        have h := bisect_calls (fun k => oracle I ((tests R I).take k)) probeFuel 0 (tests R I).length
        split
        · omega
        · rename_i q _
          have := ih (merge I q)
          omega
    · omega

/-- If the oracle is exact on native batched relaxations and the finest
parent partition is always attained, the bisection controller decides the
provisional packet. The power bound is an explicit choice of probe budget. -/
theorem run_correct (oracle : Packet A → Tests S → Bool) (probeFuel : Nat)
    (hp : Nonempty (Sigma X))
    {allowed : Packet A → Prop} (hmerge : ∀ I q, allowed I → allowed (merge I q))
    (ha : ∀ I : Packet A, allowed I → valid (d+1) (I.1 ++ I.2) = true →
      ∀ E ⊆ tests R I, oracle I E = true ↔ query R I E ∈ problem M)
    (hLeast : ∀ I : Packet A, valid (d+1) (I.1 ++ I.2) = true →
      relaxed R I ∈ problem M → ∃ w : Values X, Least R M I w)
    (fuel : Nat) (I : Packet A) (hI : allowed I) (hv : valid (d+1) (I.1 ++ I.2) = true)
    (hf : Forced R M I) (hcount : count R I < fuel)
    (hsize : (count R I)^2 ≤ 2 ^ probeFuel) :
    (run R oracle probeFuel fuel I).1 = true ↔ original I ∈ problem M := by
  induction fuel generalizing I with
  | zero => omega
  | succ fuel ih =>
    by_cases hbase : oracle I [] = true
    · have hrel : relaxed R I ∈ problem M :=
        by simpa [query, extra] using (ha I hI hv [] (by simp)).mp hbase
      obtain ⟨w, hw⟩ := hLeast I hv hrel
      let E := tests R I
      have htest (F : Tests S) (hF : F ⊆ E) : oracle I F = true ↔ StandardParentBatch.Separates R w F :=
        (ha I hI hv F hF).trans (query_least R M (fun q hq => tests_valid R I q (hF hq)) hv hp hw)
      by_cases hfull : oracle I E = true
      · have ho := full_batch_recovers R M I hw ((htest E (fun _ h => h)).mp hfull) hv hp
        have hfull' : oracle I (tests R I) = true := hfull
        simp [run, hbase, hfull', ho]
      · let b := bisect (fun k => oracle I (E.take k)) probeFuel 0 E.length
        let passed : Tag S × Tag S → Prop := fun q =>
          ∀ (sa : R.active q.1.1 = true) (sb : R.active q.2.1 = true),
            parent R w q.1 sa ≠ parent R w q.2 sb
        have htest' (F : Tests S) (hF : F ⊆ E) : oracle I F = true ↔ ∀ q ∈ F, passed q :=
          htest F hF
        obtain ⟨hk, hfailed, _⟩ := first_failed_test E (oracle I) passed htest' probeFuel
          ((tests_length R I).trans hsize) (Bool.eq_false_of_not_eq_true hfull)
        let q : Tag S × Tag S := E[b.1-1]
        have hq : q ∈ E := List.getElem_mem hk
        have hopt : E[b.1-1]? = some q := by simp [q,hk]
        have he (g : Values X) (hg : Witness R M I g)
            (sa : R.active q.1.1 = true) (sb : R.active q.2.1 = true) :
            parent R g q.1 sa = parent R g q.2 sb := by
          obtain ⟨hqa,hqb⟩ := tests_valid R I q hq
          have hw' : parent R w q.1 sa = parent R w q.2 sb := by
            by_contra hn
            exact hfailed (fun _ _ => hn)
          exact (hw.2 q.1 hqa q.2 hqb sa sb).mp hw' g hg
        have hdec := count_merge_lt R I q hq hv
        have hsize' : (count R (merge I q)) ^ 2 ≤ 2 ^ probeFuel := by
          apply (Nat.pow_le_pow_left hdec.le _).trans hsize
        have hs := ih (merge I q) (hmerge I q hI) (merge_valid I q hv) (merge_forced R M I q hq hv hf he)
          (by omega) hsize'
        have hrun : (run R oracle probeFuel (fuel+1) I).1 = (run R oracle probeFuel fuel (merge I q)).1 := by
          simp only [run,hbase,ite_true]
          change (if oracle I E = true then _ else _).1 = _
          simp only [hfull,ite_false]
          change (match E[b.1 - 1]? with
            | none => (false,2+b.2)
            | some z =>
              let tail := run R oracle probeFuel fuel (merge I z)
              (tail.1,2+b.2+tail.2)).1 = _
          rw [hopt]
        rw [hrun, hs, original_merge]
    · have hre : ¬ relaxed R I ∈ problem M := by
        intro hr
        have ht := (ha I hI hv [] (by simp)).mpr (by simpa [query,extra] using hr)
        exact hbase ht
      have ho : ¬ original I ∈ problem M := fun h => hre (native_relaxation_sound R M I hv hf h)
      simp [run,hbase,ho]


/-- Use the initial block count for both the number of rounds and the
width bound of every binary search performed by the controller. -/
def solve (d : Nat) (oracle : Packet A → Tests S → Bool) (J : Packet A) : Bool × Nat :=
  if valid d (J.1 ++ J.2) then
    let m := count R (initial J)
    run R oracle (budget (m^2)) (m+1) (initial J)
  else (false,0)

omit [∀ s, Nonempty (X s)] in
theorem solve_calls (oracle : Packet A → Tests S → Bool) (J : Packet A) :
    (solve R d oracle J).2 ≤
      (count R (initial J)+1)*(budget ((count R (initial J))^2)+2) := by
  rw [solve]
  split
  · exact run_calls R oracle _ _ _
  · exact Nat.zero_le _

theorem solve_correct (oracle : Packet A → Tests S → Bool)
    (hp : Nonempty (Sigma X))
    {allowed : Packet A → Prop} (hmerge : ∀ I q, allowed I → allowed (merge I q))
    (ha : ∀ I : Packet A, allowed I → valid (d+1) (I.1 ++ I.2) = true →
      ∀ E ⊆ tests R I, oracle I E = true ↔ query R I E ∈ problem M)
    (hLeast : ∀ I : Packet A, valid (d+1) (I.1 ++ I.2) = true →
      relaxed R I ∈ problem M → ∃ w : Values X, Least R M I w)
    (J : Packet A) (hJ : allowed (initial J)) :
    (solve R d oracle J).1 = true ↔ J.1 ++ J.2 ∈ problem M := by
  by_cases hv : valid d (J.1 ++ J.2) = true
  · simp only [solve,hv,ite_true]
    rw [run_correct R M oracle _ hp hmerge ha hLeast _ _ hJ (initial_valid d J hv)
      (initial_forced R M J hv) (Nat.lt_succ_self _) (width_le_budget_power _), original_initial]
  · have ho : ¬J.1 ++ J.2 ∈ problem M := by
      intro h
      exact hv h.2.1
    simp [solve,hv,ho]


end NspFormalization.StandardParentBatchController
