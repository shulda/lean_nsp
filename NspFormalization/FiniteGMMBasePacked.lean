import NspFormalization.FiniteGMMBaseTables
import NspFormalization.FiniteCSPPackedListsTime

namespace NspFormalization.FiniteGMMBasePacked

open Cslib.Complexity Cslib.Encoding Cslib.Logic Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open FiniteCSPPackedLists FiniteGMMBaseTables FiniteCSPThreeMinimal
open StandardLeafTable (indexed)

variable {A : Type} [Inhabited A] [DecidableEq A] [Fintype A]
variable {w : A → A → A → A} {bound : Nat}

/-- Read a tuple in scope order by testing its graph against each stored row. -/
def admits (entry : Entry Nat A) (xs : List A) : Bool :=
  entry.2.any fun row => (List.range xs.length).all fun i =>
    row.contains (entry.1.getD i 0, xs.getD i default)

omit [Fintype A] in
private theorem admits_time (eA : A ↪ List Bool) : ComputableInPolyTime
    (fun p : Entry Nat A × List A => admits p.1 p.2)
    (encProd (encEntry encNat eA) (encList eA)) encBool := by
  let eT := encEntry encNat eA
  let eX := encList eA
  let eR := encRow encNat eA
  let eP := encProd eT eX
  let eQ := encProd eP eR
  let eI := encProd eQ encUnary
  unfold admits
  apply anyWithInput (fst eT eX).snd'
  apply allWithInput (unary_range' (length_list' (fst eP eR).snd'))
  have hq := fst eQ encUnary
  have hi := snd eQ encUnary
  exact contains hq.snd' ((listGetDWithInput hq.fst'.fst'.fst' hi 0).prod
    (listGetDWithInput hq.fst'.snd' hi default))

private noncomputable def tuples (r : Symbol w bound) : List (List A) :=
  (Finset.univ : Finset (Fin (arity r) → A)).toList.map List.ofFn

def Matches (entry : Entry Nat A) (r : Symbol w bound) : Prop :=
  entry.1.length = arity r ∧ ∀ x : Fin (arity r) → A, sem r (List.ofFn x) = admits entry (List.ofFn x)

private noncomputable def checks (entry : Entry Nat A) (r : Symbol w bound) : Bool :=
  decide (entry.1.length = arity r) && (tuples r).all fun xs => decide (sem r xs = admits entry xs)

private theorem matches_iff (entry : Entry Nat A) (r : Symbol w bound) :
    checks entry r = true ↔ Matches entry r := by
  simp [checks, Matches, tuples, List.all_eq_true]

private theorem matches_time (eA : A ↪ List Bool) (eS : Symbol w bound ↪ List Bool) :
    ComputableInPolyTime (fun p : Entry Nat A × Symbol w bound => checks p.1 p.2)
      (encProd (encEntry encNat eA) eS) encBool := by
  let eT := encEntry encNat eA
  let eP := encProd eT eS
  let eX := encList eA
  have hlen := decide_eq' (length_list' (fst eT eS).fst')
    ((of_finite (encIn := eS) (encOut := encUnary) (arity (w := w) (bound := bound))).comp (snd eT eS))
  have htuples := (of_finite (encIn := eS) (encOut := encList eX) (tuples (w := w) (bound := bound))).comp (snd eT eS)
  have htest : ComputableInPolyTime
      (fun p : (Entry Nat A × Symbol w bound) × List A => decide (sem p.1.2 p.2 = admits p.1.1 p.2))
      (encProd eP eX) encBool := by
    have hs := fst eP eX
    have hx := snd eP eX
    have he : ComputableInPolyTime (fun p : (Entry Nat A × Symbol w bound) × List A => sem p.1.2 p.2)
        (encProd eP eX) encBool := by
      apply ((FiniteCSPRelationTable.accepts_time eS eA arity sem).comp (hs.snd'.prod hx)).of_enc_eq
      intro p
      apply congrArg encBool
      apply Bool.eq_iff_iff.mpr
      change sem p.1.2 p.2 = true ↔ FiniteCSPRelationTable.accepts arity sem p.1.2 p.2 = true
      rw [FiniteCSPRelationTable.accepts_iff]
      constructor
      · intro h
        refine ⟨?_, h⟩
        by_contra hn
        simp [sem, hn] at h
      · exact And.right
    exact decide_eq' he ((admits_time eA).comp (hs.fst'.prod hx))
  exact (of_finite (encIn := encProd encBool encBool) (encOut := encBool)
    (fun p : Bool × Bool => p.1 && p.2)).comp (hlen.prod (allWithInput htuples htest))

private noncomputable def language (w : A → A → A → A) (bound : Nat) : List (Symbol w bound) :=
  let _ : Fintype (Symbol w bound) := Fintype.ofFinite _
  Finset.univ.toList

omit [Inhabited A] [DecidableEq A] in
private theorem mem_language (r : Symbol w bound) : r ∈ language w bound := by
  simp [language]

/-- Select a relation symbol by its finite truth table. The caller supplies a
    fallback for entries without any corresponding symbol. -/
noncomputable def symbolOf (fallback : Symbol w bound) (entry : Entry Nat A) : Symbol w bound :=
  ((language w bound).filter (checks entry)).headD fallback

theorem symbolOf_matches (fallback : Symbol w bound) (entry : Entry Nat A)
    (h : ∃ r : Symbol w bound, Matches entry r) : Matches entry (symbolOf fallback entry) := by
  obtain ⟨r, hr⟩ := h
  unfold symbolOf
  rw [List.headD_eq_head?_getD, List.head?_filter]
  cases he : (language w bound).find? (checks entry) with
  | none => exact ((List.find?_eq_none.mp he) r (mem_language r) ((matches_iff _ _).mpr hr)).elim
  | some t => exact (matches_iff _ _).mp (List.find?_some he)

private theorem symbolOf_time (eA : A ↪ List Bool) (eS : Symbol w bound ↪ List Bool)
    (fallback : Symbol w bound) : ComputableInPolyTime (symbolOf fallback) (encEntry encNat eA) eS :=
  (headD fallback).comp (filterWithInput (const (language w bound)) (matches_time eA eS))

/-- The order of the stored scope is preserved verbatim in the native instance. -/
noncomputable def lower (fallback : Symbol w bound) (bank : Bank Nat A) : CSP (Symbol w bound) Nat :=
  bank.map fun entry => ⟨symbolOf fallback entry, entry.1⟩

theorem lower_time (eA : A ↪ List Bool) (eS : Symbol w bound ↪ List Bool) (fallback : Symbol w bound) :
    ComputableInPolyTime (lower fallback) (encBank encNat eA) (encCSP eS encNat) := by
  let eT := encEntry encNat eA
  let eB := encBank encNat eA
  have hc : ComputableInPolyTime (fun e : Entry Nat A => (⟨symbolOf fallback e, e.1⟩ : Constraint (Symbol w bound) Nat))
      eT (encConstraint eS encNat) := by
    refine ((symbolOf_time eA eS fallback).prod (fst (encList encNat) (encList (encRow encNat eA)))).of_enc_eq ?_
    intro e
    rfl
  exact mapWithInput id' (hc.comp (snd eB eT))

private def point {s : Finset Nat} (entry : Entry Nat A) (hs : entry.1.toFinset = s)
    (i : Fin entry.1.length) : s :=
  ⟨entry.1.get i, hs ▸ List.mem_toFinset.mpr (List.get_mem _ _)⟩

omit [Fintype A] in
private theorem admits_row_iff {s : Finset Nat} {R : Finset (Tuple A s)} {entry : Entry Nat A}
    (hm : TableModels R entry) (x : Fin entry.1.length → A) :
    admits entry (List.ofFn x) = true ↔ ∃ a ∈ R, (fun i => a (point entry hm.1 i)) = x := by
  simp only [admits, List.any_eq_true, List.all_eq_true, List.contains_iff_mem, List.length_ofFn, List.mem_range]
  constructor
  · rintro ⟨r, hr, hall⟩
    obtain ⟨a, ha, hag⟩ := hm.2.2 r hr
    refine ⟨a, ha, funext fun i => ?_⟩
    have hp := hall i.val i.isLt
    rw [List.getD_eq_getElem _ _ i.isLt,
      List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt),
      List.getElem_ofFn] at hp
    obtain ⟨_, he⟩ := (hag _ _).mp hp
    exact he
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨r, hr, hag⟩ := hm.2.1 a ha
    refine ⟨r, hr, fun i hi => ?_⟩
    rw [List.getD_eq_getElem _ _ hi,
      List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hi),
      List.getElem_ofFn]
    exact (hag _ _).mpr ⟨(point entry hm.1 ⟨i, hi⟩).property, rfl⟩

omit [Fintype A] in
/-- The concrete row graph gives a fixed language symbol even when the scope
    contains repeated occurrences of one variable. -/
theorem tableModels_match {s : Finset Nat} {R : Finset (Tuple A s)} {entry : Entry Nat A}
    (hm : TableModels R entry) (hlen : entry.1.length ≤ max 1 bound)
    (hp : IsPolymorphism (indexed (FiniteGMM.baseCompletion w)) (R : Set (Tuple A s))) :
    ∃ r : Symbol w bound, Matches entry r := by
  let rs := R.image (fun a i => a (point entry hm.1 i))
  have hs : IsPolymorphism (indexed (FiniteGMM.baseCompletion w)) (rs : Set (Fin entry.1.length → A)) := by
    intro a ha
    choose b hb hb' using fun j => Finset.mem_image.mp (ha j)
    exact Finset.mem_image.mpr ⟨fun i => indexed (FiniteGMM.baseCompletion w) (fun j => b j i), hp b hb,
      funext fun i => congrArg _ (funext fun j => congrFun (hb' j) i)⟩
  let r : Symbol w bound := ⟨⟨⟨entry.1.length, Nat.lt_succ_iff.mpr hlen⟩, rs⟩, hs⟩
  refine ⟨r, rfl, fun x => Bool.eq_iff_iff.mpr ?_⟩
  rw [sem_ofFn]
  change x ∈ rs ↔ admits entry (List.ofFn x) = true
  exact Finset.mem_image.trans (admits_row_iff hm (show Fin entry.1.length → A from x)).symm

private theorem eval_lowerEntry_iff {s : Finset Nat} {R : Finset (Tuple A s)} {entry : Entry Nat A}
    (hm : TableModels R entry) (hlen : entry.1.length ≤ max 1 bound)
    (hp : IsPolymorphism (indexed (FiniteGMM.baseCompletion w)) (R : Set (Tuple A s)))
    (fallback : Symbol w bound) (a : Nat → A) :
    (⟨symbolOf fallback entry, entry.1⟩ : Constraint (Symbol w bound) Nat).eval sem a = true ↔
      (fun i : s => a i.val) ∈ R := by
  have hm' := symbolOf_matches fallback entry (tableModels_match hm hlen hp)
  change sem (symbolOf fallback entry) (entry.1.map a) = true ↔ _
  have he : sem (symbolOf fallback entry) (entry.1.map a) = admits entry (entry.1.map a) := by
    obtain ⟨hn, hw⟩ := hm'
    have hlen : (entry.1.map a).length = arity (symbolOf fallback entry) := by simpa only [List.length_map] using hn
    let ys (i : Fin (arity (symbolOf fallback entry))) := (entry.1.map a).get (Fin.cast hlen.symm i)
    have he : List.ofFn ys = entry.1.map a := by
      apply List.ext_get
      · simp [hlen]
      · intro i h₁ h₂
        simp [List.get_eq_getElem, ys, Fin.cast]
    exact he ▸ hw ys
  rw [he]
  have hxs : entry.1.map a = List.ofFn (fun i : Fin entry.1.length => a (entry.1.get i)) := by
    simpa only [List.map_ofFn, Function.comp_def] using congrArg (List.map a) (List.ofFn_get entry.1).symm
  rw [hxs, admits_row_iff hm]
  constructor
  · rintro ⟨b, hb, h⟩
    have he : b = fun i : s => a i.val := by
      funext i
      have hmemb : i.val ∈ entry.1 := List.mem_toFinset.mp (hm.1.symm ▸ i.property)
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmemb
      have hp : point entry hm.1 j = i := Subtype.ext hj
      simpa only [hp, hj] using congrFun h j
    exact he ▸ hb
  · intro ha
    exact ⟨fun i : s => a i.val, ha, rfl⟩

variable {K : Type*} {scope : K → Finset Nat}

/-- A graph bank for already restricted tables needs no further assumptions
    about enumeration or sorting. Include unary domain tables in the bank. -/
theorem lower_sat_iff (fallback : Symbol w bound) (rows : Tables A scope) (bank : Bank Nat A)
    (hm : BankModels rows bank) (hlen : ∀ entry ∈ bank, entry.1.length ≤ max 1 bound)
    (hp : ∀ k, IsPolymorphism (indexed (FiniteGMM.baseCompletion w))
      (rows k : Set (Tuple A (scope k)))) :
    lower fallback bank ∈ ExactCSPSAT A arity sem ↔ ∃ a : Nat → A, Solution rows a := by
  have hwf : CSP.WellFormed arity (lower fallback bank) := by
    intro c hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    obtain ⟨k, hk⟩ := hm.2 e he
    exact (symbolOf_matches fallback e (tableModels_match hk (hlen e he) (hp k))).1
  have heval (a : Nat → A) : CSP.eval sem a (lower fallback bank) = true ↔ Solution rows a := by
    simp only [CSP.eval, List.all_eq_true, lower, List.mem_map]
    constructor
    · intro h k
      obtain ⟨e, he, hk⟩ := hm.1 k
      exact (eval_lowerEntry_iff hk (hlen e he) (hp k) fallback a).mp (h _ ⟨e, he, rfl⟩)
    · rintro h _ ⟨e, he, rfl⟩
      obtain ⟨k, hk⟩ := hm.2 e he
      exact (eval_lowerEntry_iff hk (hlen e he) (hp k) fallback a).mpr (h k)
  exact ⟨fun ⟨_, a, ha⟩ => ⟨a, (heval a).mp ha⟩,
    fun ⟨a, ha⟩ => ⟨hwf, a, (heval a).mpr ha⟩⟩

/-- A packed table bank can be decided in the binary variable-label encoding.
    `lower_sat_iff` identifies its answer with the sorted table semantics. -/
theorem packedLanguage_mem_P (eA : A ↪ List Bool) (fallback : Symbol w bound)
    (hc : FiniteTermTheorem.Term.Conservative w) (hw : StandardLeafTable.WNU3 w) :
    {bank : Bank Nat A | lower fallback bank ∈ ExactCSPSAT A arity sem} ∈
      Cslib.Complexity.P (encBank encNat eA) := by
  obtain ⟨algorithm, htime, hcorrect⟩ := tableLanguage_mem_P w bound hc hw
  exact ⟨algorithm ∘ lower fallback, htime.comp (lower_time eA _ fallback), fun bank => hcorrect (lower fallback bank)⟩

end NspFormalization.FiniteGMMBasePacked
