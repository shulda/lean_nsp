import NspFormalization.StandardParentBatchController
import NspFormalization.StandardParentStateSize
import Mathlib.Data.List.Dedup

namespace NspFormalization.StandardParentBatchCompilerTime

open StandardParentBatch StandardParentPartitionState StandardParentQueries StandardIndexEncoding
open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Logic.PL hiding occurrences

universe v p

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {P : Type p} (R : ParentSearch.Scope A P)

private def retainLast {T : Type} (eq : T → T → Bool) : List T → List T
  | [] => []
  | a :: xs => if xs.any (eq a) then retainLast eq xs else a :: retainLast eq xs

private def later {T : Type} (eq : T → T → Bool) (a b : T × Nat) : Bool :=
  decide (a.2 < b.2) && eq a.1 b.1

private def keep {T : Type} (eq : T → T → Bool) (xs : List (T × Nat)) (a : T × Nat) : Bool :=
  !(xs.any (later eq a))

private theorem index_ge {T : Type} (xs : List T) (n : Nat) (q : T × Nat)
    (hq : q ∈ xs.zipIdx n) : n ≤ q.2 := by
  induction xs generalizing n with
  | nil => simp at hq
  | cons a xs ih =>
    rw [List.zipIdx_cons,List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Nat.le_refl _
    · exact (Nat.le_succ n).trans (ih (n+1) hq)

private theorem zipIdx_tags {T : Type} (xs : List T) (n : Nat) :
    (xs.zipIdx n).map Prod.fst = xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons a xs ih => simp only [List.zipIdx_cons, List.map_cons, ih]

private theorem retainLast_eq {T : Type} (eq : T → T → Bool) (xs : List T) (n : Nat) :
    retainLast eq xs = ((xs.zipIdx n).filter (keep eq (xs.zipIdx n))).map Prod.fst := by
  induction xs generalizing n with
  | nil => rfl
  | cons a xs ih =>
    rw [List.zipIdx_cons]
    have ht (q : T × Nat) (hq : q ∈ xs.zipIdx (n+1)) :
        keep eq ((a,n) :: xs.zipIdx (n+1)) q = keep eq (xs.zipIdx (n+1)) q := by
      have hh : ¬ q.2 < n := by have := index_ge xs (n+1) q hq; omega
      simp [keep, later, hh]
    have hf :
        (xs.zipIdx (n+1)).filter (keep eq ((a,n) :: xs.zipIdx (n+1))) =
          (xs.zipIdx (n+1)).filter (keep eq (xs.zipIdx (n+1))) :=
      List.filter_congr ht
    have ha : ((xs.zipIdx (n+1)).any (later eq (a,n))) = xs.any (eq a) := by
      conv_rhs => rw [← zipIdx_tags xs (n+1), List.any_map]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      constructor
      · rintro ⟨q,hq,hb⟩
        exact ⟨q,hq,(Bool.and_eq_true_iff.mp hb).2⟩
      · rintro ⟨q,hq,hb⟩
        have hlt : n < q.2 := index_ge xs (n+1) q hq
        exact ⟨q,hq,Bool.and_eq_true_iff.mpr ⟨decide_eq_true hlt,hb⟩⟩
    rw [List.filter_cons,hf]
    have hh : keep eq ((a,n) :: xs.zipIdx (n+1)) (a,n) = !(xs.any (eq a)) := by
      simp [keep,later,ha]
    rw [hh]
    cases h : xs.any (eq a) <;> simp [retainLast,h,← ih (n+1)]

set_option maxHeartbeats 1500000 in
private theorem retainLast_time {T : Type} (et : T ↪ List Bool) (eq : T → T → Bool)
    (heq : ComputableInPolyTime (fun p : T × T => eq p.1 p.2) (encProd et et) encBool) :
    ComputableInPolyTime (retainLast eq) (encList et) (encList et) := by
  let ez := encProd et encUnary
  let el := encList ez
  have ha := fst (encProd el ez) ez
  have hb := snd (encProd el ez) ez
  have ht : ComputableInPolyTime
      (fun p : (List (T × Nat) × (T × Nat)) × (T × Nat) => later eq p.1.2 p.2)
      (encProd (encProd el ez) ez) encBool :=
    bool_and.comp ((unary_lt' ha.snd'.snd' hb.snd').prod (heq.comp (ha.snd'.fst'.prod hb.fst')))
  have hkeep : ComputableInPolyTime (fun p : List (T × Nat) × (T × Nat) => keep eq p.1 p.2)
      (encProd el ez) encBool :=
    bool_not.comp (anyWithInput (fst el ez) ht)
  have h := (map (fst et encUnary)).comp ((filterWithInput id' hkeep).comp (zipIdx et))
  exact h.of_enc_eq (fun xs => congrArg (encList et) (retainLast_eq eq xs 0))

set_option maxHeartbeats 1500000 in
theorem dedup_time : ComputableInPolyTime (List.dedup : List Nat → List Nat)
    (encList encNat) (encList encNat) := by
  let eq : Nat → Nat → Bool := fun a b => decide (a = b)
  have he (xs : List Nat) : xs.dedup = retainLast eq xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have htest : xs.any (eq a) = true ↔ a ∈ xs := by
        simp only [List.any_eq_true,eq,decide_eq_true_eq]
        exact ⟨fun ⟨b,hb,he⟩ => he.symm ▸ hb, fun ha => ⟨a,ha,rfl⟩⟩
      by_cases ha : a ∈ xs
      · simp [retainLast, List.dedup_cons_of_mem ha, htest.mpr ha, ih]
      · simp [retainLast, List.dedup_cons_of_notMem ha, Bool.eq_false_iff.mpr (mt htest.mp ha), ih]
  exact (retainLast_time encNat eq (decide_eq' (fst encNat encNat) (snd encNat encNat))).of_enc_eq
    (fun xs => congrArg (encList encNat) (he xs))

variable [Finite S] [∀ s t, Finite (A.Colour s t)]

variable (A) in
noncomputable def encTests : Tests S ↪ List Bool :=
  encList (encTagPair A)

private theorem tagBlock_time : ComputableInPolyTime
    (fun a : Tag S => block a.2) (encTag A) encNat :=
  block_time.comp (snd (StandardCertificateTime.encSort (A := A)) encName)

theorem representatives_time : ComputableInPolyTime
    (representatives (S := S)) (encList (encTag A)) (encList (encTag A)) := by
  let et := encTag A
  let eq : Tag S → Tag S → Bool := fun a b => decide (block a.2 = block b.2)
  have he (xs : List (Tag S)) : representatives xs = retainLast eq xs := by
    induction xs with
    | nil => rfl
    | cons a as ih => simp only [representatives,retainLast,ih,eq]
  have h := retainLast_time et eq
    (decide_eq' (tagBlock_time.comp (fst et et)) (tagBlock_time.comp (snd et et)))
  exact h.of_enc_eq (fun xs => congrArg (encList et) (he xs))

theorem count_time : ComputableInPolyTime (count R) (encPacket (A := A)) encUnary := by
  have h := length_list' ((representatives_time (A := A)).comp (selected_time R))
  exact h.of_enc_eq (fun I => congrArg encUnary (representatives_length (selected R I)).symm)

theorem tests_time : ComputableInPolyTime (tests R) (encPacket (A := A)) (encTests A) := by
  let et := encTag A
  let el := encList et
  have hr := representatives_time (A := A)
  have h : ComputableInPolyTime
      (fun (xs : List (Tag S)) => xs.flatMap fun a =>
        (xs.filter fun b => block a.2 < block b.2).map fun b => (a,b))
      el (encTests A) := by
    apply flatMapWithInput id'
    have hfilter : ComputableInPolyTime
        (fun p : List (Tag S) × Tag S => p.1.filter fun b => block p.2.2 < block b.2)
        (encProd el et) el := by
      apply filterWithInput (fst el et)
      have ha := (fst (encProd el et) et).snd'
      have hb := snd (encProd el et) et
      exact binary_lt' (tagBlock_time.comp ha) (tagBlock_time.comp hb)
    exact mapWith (id' (encIn := encTagPair A)) (snd el et) hfilter
  exact h.comp (hr.comp (selected_time R))

theorem extra_time : ComputableInPolyTime (extra R) (encTests A) (encInput A) :=
  map (testC_time R false)

set_option maxHeartbeats 1500000 in
theorem compile_time (component : S → Nat) : ComputableInPolyTime
    (fun p : Packet A × Tests S => compile R component p.1 p.2)
    (encProd (encPacket (A := A)) (encTests A)) (encPacket (A := A)) := by
  unfold compile
  exact (StandardDisplayPacket.compile_time R component).comp
    ((fst encPacket (encTests A)).prod ((extra_time R).comp (snd encPacket (encTests A))))

private theorem mergeName_time : ComputableInPolyTime
    (fun p : (Tag S × Tag S) × Name => StandardParentBatchController.mergeName p.1.1.2 p.1.2.2 p.2)
    (encProd (encTagPair A) encName) encName := by
  let e := encTagPair A
  have ht := fst e encName
  have hx := snd e encName
  have h₁ := tagBlock_time.comp ht.fst'
  have h₂ := tagBlock_time.comp ht.snd'
  have hb := block_time.comp hx
  simpa [StandardParentBatchController.mergeName,Function.comp_def,encName] using
    hx.fst'.prod ((cons encNat).comp
      ((ite (decide_eq' hb h₂) h₁ hb).prod ((listTail encNat).comp hx.snd')))

theorem merge_time : ComputableInPolyTime
    (fun p : Packet A × (Tag S × Tag S) => StandardParentBatchController.merge p.1 p.2)
    (encProd (encPacket (A := A)) (encTagPair A)) (encPacket (A := A)) := by
  let e := encTagPair A
  have ht := fst e (encInC A)
  have hc := snd e (encInC A)
  have hC : ComputableInPolyTime
      (fun p : (Tag S × Tag S) × InConstraint A =>
        p.2.relabel (StandardParentBatchController.mergeName p.1.1.2 p.1.2.2))
      (encProd e (encInC A)) (encInC A) :=
    encConstraint_mk_polyTime (encConstraint_rel_polyTime hc)
      (mapWith (mergeName_time (A := A)) ht (encConstraint_scope_polyTime hc))
  have hi := fst (encPacket (A := A)) e
  have hq := snd (encPacket (A := A)) e
  exact (mapWith hC hq hi.fst').prod (mapWith hC hq hi.snd')

open StandardParentStateSize (HeaderState rawNames withHeader headerRelabel)

omit [Finite S] [∀ s t, Finite (A.Colour s t)] in
theorem merge_header (J I : Packet A) (q : Tag S × Tag S) (hq : q ∈ tests R I)
    (h : HeaderState J I) : HeaderState J (StandardParentBatchController.merge I q) := by
  obtain ⟨f,rfl,hf⟩ := h
  have ha := representatives_subset _ ((mem_tests R _ q).mp hq).1
  have ho := ((selected_iff R _ q.1).mp ha).1
  have hblock : block q.1.2 = 0 ∨ ∃ b ∈ rawNames J, block q.1.2 = b.1 := by
    rcases StandardParentStateSize.tag_name_raw_or_default _ _ ho with hz | hn
    · exact Or.inl (by rw [hz]; rfl)
    · rw [StandardParentStateSize.rawNames_headerRelabel] at hn
      obtain ⟨b,hb,he⟩ := List.mem_map.mp hn
      simpa only [← he,withHeader,block,List.headD_cons] using hf b hb
  let g := fun a => if f a = block q.2.2 then block q.1.2 else f a
  refine ⟨g,?_,?_⟩
  · simp [StandardParentBatchController.merge, StandardParentBatchController.mergeName,
      StandardParentPartitionState.relabel, headerRelabel, Constraint.relabel, List.map_map, Function.comp_def, withHeader, block, g]
  · intro a ha
    by_cases h : f a = block q.2.2
    · simpa [g,h] using hblock
    · simpa [g,h] using hf a ha

end NspFormalization.StandardParentBatchCompilerTime
