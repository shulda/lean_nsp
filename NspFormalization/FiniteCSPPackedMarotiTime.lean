import NspFormalization.FiniteCSPPackedMaroti

namespace NspFormalization.FiniteCSPPackedMaroti

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime FiniteCSPPackedLists

variable {V A : Type} [DecidableEq V] [DecidableEq A]
variable (eV : V ↪ List Bool) (eA : A ↪ List Bool)
variable (f : A → A → A)
variable (hf : ComputableInPolyTime (fun p : A × A => f p.1 p.2) (encProd eA eA) eA)

local notation "ec" => encProd eV eA
local notation "es" => encList eV
local notation "er" => encRow eV eA
local notation "et" => encEntry eV eA
local notation "eb" => encBank eV eA
local notation "er'" => encRow ec eA
local notation "et'" => encEntry ec eA
local notation "eb'" => encBank ec eA
local notation "ed" => encProd eV (encList eA)
local notation "eds" => encDomainList eV eA
local notation "eds'" => encDomainList ec eA

include hf in
omit [DecidableEq A] in
theorem translatedRow_time : ComputableInPolyTime
    (fun p : Row V A × Row V A => translatedRow f p.1 p.2) (encProd er er) er' := by
  unfold translatedRow
  let e := encProd er er
  let ep := encProd e ec
  apply flatMapWithInput (fst er er)
  have hrows : ComputableInPolyTime (fun p : (Row V A × Row V A) × (V × A) =>
      p.1.2.filter (fun q => decide (q.1 = p.2.1))) ep er := by
    apply filterWithInput (fst e ec).snd'
    exact decide_eq' (snd ep ec).fst' (fst ep ec).snd'.fst'
  apply mapWithInput hrows
  have hanchor := (fst ep ec).snd'
  exact hanchor.prod (hf.comp (hanchor.snd'.prod (snd ep ec).snd'))

private theorem optionList_time {X : Type} (eX : X ↪ List Bool) :
    ComputableInPolyTime Option.toList (Turing.MultiTapeTM.encOption eX) (encList eX) := by
  let eo := Turing.MultiTapeTM.encOption eX
  let hp := snd eo eX
  apply (optionElimWithInput (body := fun (_ : Option X) x => [x]) id' (const [])
    ((cons eX).comp (hp.prod (const [])))).of_enc_eq
  intro x
  cases x <;> rfl

omit [DecidableEq A] in
theorem anchoredScope_time : ComputableInPolyTime
    (fun p : List V × Row V A => anchoredScope p.1 p.2) (encProd es er) (encList ec) := by
  let e := encProd es er
  let ep := encProd e eV
  have hfind : ComputableInPolyTime
      (fun p : (List V × Row V A) × V => p.1.2.find? (fun z => decide (z.1 = p.2))) ep
      (Turing.MultiTapeTM.encOption ec) := by
    apply findWithInput (fst e eV).snd'
    exact decide_eq' (snd ep ec).fst' (fst ep ec).snd'
  apply (flatMapWithInput (f := fun (p : List V × Row V A) x =>
    (p.2.find? (fun z => decide (z.1 = x))).toList) (fst es er) ((optionList_time ec).comp hfind)).of_enc_eq
  rintro ⟨xs,a⟩
  unfold anchoredScope
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.filterMap_cons]
    cases a.find? (fun z => decide (z.1 = x)) <;> simp [ih]

include hf in
omit [DecidableEq A] in
private theorem rowEntry_time : ComputableInPolyTime
    (fun p : Entry V A × Row V A => rowEntry f p.1 p.2) (encProd et er) et' := by
  unfold rowEntry
  let e := encProd et er
  apply ((anchoredScope_time eV eA).comp ((fst et er).fst'.prod (snd et er))).prod
  apply mapWithInput (fst et er).snd'
  exact (translatedRow_time eV eA f hf).comp ((fst e er).snd'.prod (snd e er))

include hf in
theorem rowEntries_time : ComputableInPolyTime
    (fun p : DomainList V A × Bank V A => rowEntries f p.1 p.2) (encProd eds eb) eb' := by
  unfold rowEntries
  let e := encProd eds eb
  let ep := encProd e et
  let epr := encProd ep er
  apply flatMapWithInput (snd eds eb)
  have hgood : ComputableInPolyTime (fun p : (DomainList V A × Bank V A) × Entry V A =>
      p.2.2.filter (fun r => r.all (allows p.1.1))) ep (encList er) := by
    apply filterWithInput (snd e et).snd'
    apply allWithInput (snd ep er)
    exact (allows_time eV eA).comp ((fst epr ec).fst'.fst'.fst'.prod (snd epr ec))
  apply mapWithInput hgood
  exact (rowEntry_time eV eA f hf).comp ((fst ep er).snd'.prod (snd ep er))

include hf in
omit [DecidableEq A] in
private theorem pinEntries_time : ComputableInPolyTime
    (fun p : DomainList V A × Label V A => pinEntries f p.1 p.2) (encProd eds ec) eb' := by
  unfold pinEntries
  let e := encProd eds ec
  let ep := encProd e ed
  have hs : ComputableInPolyTime (fun p : DomainList V A × Label V A =>
      p.1.filter (fun d => decide (d.1 = p.2.1))) e eds := by
    apply filterWithInput (fst eds ec)
    exact decide_eq' (snd e ed).fst' (fst e ed).snd'.fst'
  apply flatMapWithInput hs
  apply mapWithInput (snd e ed).snd'
  let hb := snd ep eA
  let hx := (fst ep eA).snd'.fst'
  let hpin := (fst ep eA).fst'.snd'.snd'
  let hlabel := hx.prod hb
  let hval := hf.comp (hb.prod hpin)
  have hscope := (cons ec).comp (hlabel.prod (const []))
  have hrow := (cons (encProd ec eA)).comp ((hlabel.prod hval).prod (const []))
  exact hscope.prod ((cons er').comp (hrow.prod (const [])))

include hf in
theorem pinnedBank_time : ComputableInPolyTime
    (fun p : (DomainList V A × Bank V A) × Label V A => pinnedBank f p.1.1 p.1.2 p.2)
    (encProd (encProd eds eb) ec) eb' := by
  unfold pinnedBank
  exact listAppend' ((rowEntries_time eV eA f hf).comp (fst (encProd eds eb) ec))
    ((pinEntries_time eV eA f hf).comp ((fst (encProd eds eb) ec).fst'.prod (snd (encProd eds eb) ec)))

include hf in
omit [DecidableEq V] in
theorem paddedDomainList_time (alphabet : List A) (fallback : A) : ComputableInPolyTime
    (paddedDomainList (V := V) f alphabet fallback) eds eds' := by
  unfold paddedDomainList
  let e := encProd eds ed
  let ep := encProd e eA
  apply flatMapWithInput id'
  apply mapWithInput (const alphabet)
  let hb := snd e eA
  let hdom := (fst e eA).snd'
  apply (hdom.fst'.prod hb).prod
  have hmem : ComputableInPolyTime (fun p : (DomainList V A × (V × List A)) × A =>
      p.1.2.2.any (fun a => decide (a = p.2))) ep encBool := by
    apply anyWithInput hdom.snd'
    exact decide_eq' (snd ep eA) (fst ep eA).snd'
  have hmap : ComputableInPolyTime (fun p : (DomainList V A × (V × List A)) × A =>
      p.1.2.2.map (f p.2)) ep (encList eA) := by
    apply mapWithInput hdom.snd'
    exact hf.comp ((fst ep eA).snd'.prod (snd ep eA))
  apply (ComputableInPolyTime.ite hmem hmap (const [fallback])).of_enc_eq
  intro p
  simp [List.any_eq_true]

include hf in
/-- Compile both parts of the recursive input with the same product-label encoding. -/
theorem pinnedState_time (alphabet : List A) (fallback : A) : ComputableInPolyTime
    (fun p : (DomainList V A × Bank V A) × Label V A =>
      (paddedDomainList f alphabet fallback p.1.1,pinnedBank f p.1.1 p.1.2 p.2))
    (encProd (encProd eds eb) ec) (encProd eds' eb') :=
  ((paddedDomainList_time eV eA f hf alphabet fallback).comp (fst (encProd eds eb) ec).fst').prod
    (pinnedBank_time eV eA f hf)

end NspFormalization.FiniteCSPPackedMaroti
