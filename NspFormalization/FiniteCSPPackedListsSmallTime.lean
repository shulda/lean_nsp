import NspFormalization.FiniteCSPPackedListsSmall
import NspFormalization.FiniteCSPPackedListsTime

namespace NspFormalization.FiniteCSPPackedLists

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime FiniteCSPThreeMinimal

variable {V A : Type} (eV : V ↪ List Bool) (eA : A ↪ List Bool)

local notation "eo" => Turing.MultiTapeTM.encOption eV
local notation "es" => encProd eo (encProd eo eo)
local notation "evs" => encList eV
local notation "ea" => encProd eA (encProd eA eA)
local notation "er" => encRow eV eA
local notation "et" => encEntry eV eA
local notation "eb" => encBank eV eA

private theorem product_time {X T U : Type} {eX : X ↪ List Bool}
    {eT : T ↪ List Bool} {eU : U ↪ List Bool} {s : X → List T} {t : X → List U}
    (hs : ComputableInPolyTime s eX (encList eT)) (ht : ComputableInPolyTime t eX (encList eU)) :
    ComputableInPolyTime (fun x => (s x).product (t x)) eX (encList (encProd eT eU)) := by
  unfold List.product
  apply flatMapWithInput hs
  let e := encProd eX eT
  apply mapWithInput (ht.comp (fst eX eT))
  exact (fst e eU).snd'.prod (snd e eU)

private theorem optionVars_time : ComputableInPolyTime optionVars evs (encList eo) :=
  (cons eo).comp ((const none).prod (mapWithInput id' ((optionSome eV).comp (snd evs eV))))

private theorem indices_time : ComputableInPolyTime indices evs (encList es) :=
  product_time (optionVars_time eV) (product_time (optionVars_time eV) (optionVars_time eV))

private theorem option_toList_time : ComputableInPolyTime Option.toList eo evs := by
  let hp := snd eo eV
  apply (optionElimWithInput (body := fun (_ : Option V) x => [x]) id' (const [])
    ((cons eV).comp (hp.prod (const [])))).of_enc_eq
  intro x
  cases x <;> rfl

private theorem smallVars_time : ComputableInPolyTime smallVars es evs := by
  let ox := fst eo (encProd eo eo)
  let oy := snd eo (encProd eo eo)
  rw [show smallVars = fun i => i.1.toList ++ i.2.1.toList ++ i.2.2.toList by rfl]
  exact listAppend' (listAppend' ((option_toList_time eV).comp ox)
    ((option_toList_time eV).comp oy.fst')) ((option_toList_time eV).comp oy.snd')

private theorem tagged_time : ComputableInPolyTime (fun p : Option V × A => tagged p.1 p.2)
    (encProd eo eA) er := by
  unfold tagged
  let e := encProd eo eA
  apply mapWithInput ((option_toList_time eV).comp (fst eo eA))
  exact (snd e eV).prod (fst e eV).snd'

private theorem smallRow_time : ComputableInPolyTime (fun p : SmallIndex V × (A × A × A) => smallRow p.1 p.2)
    (encProd es ea) er := by
  let i := fst es ea
  let a := snd es ea
  let c := tagged_time eV eA
  exact listAppend' (listAppend' (c.comp (i.fst'.prod a.fst'))
    (c.comp (i.snd'.fst'.prod a.snd'.fst'))) (c.comp (i.snd'.snd'.prod a.snd'.snd'))

variable [DecidableEq V] [DecidableEq A]

private theorem smallEntry_time (alphabet : List A) :
    ComputableInPolyTime (smallEntry alphabet) es et := by
  unfold smallEntry
  apply (smallVars_time eV).prod
  have hrows : ComputableInPolyTime
      (fun i : SmallIndex V => (alphabet.product (alphabet.product alphabet)).map (smallRow i))
      es (encList er) := mapWithInput (const _) (smallRow_time eV eA)
  apply filterWithInput hrows
  have hr := snd es er
  exact (agree_time eV eA).comp (hr.prod hr)

theorem augment_time (alphabet : List A) :
    ComputableInPolyTime (fun p : List V × Bank V A => augment alphabet p.1 p.2) (encProd evs eb) eb := by
  unfold augment
  let v := fst evs eb
  apply listAppend' (snd evs eb)
  apply mapWithInput ((indices_time eV).comp v)
  exact (smallEntry_time eV eA alphabet).comp (snd (encProd evs eb) es)

/-- Bit-time polynomial in the given explicit alphabet-fixed instance, including
small-scope augmentation and the whole run to a fixed point. -/
theorem normalizeWithSmall_time (alphabet : List A) :
    ComputableInPolyTime (fun p : List V × Bank V A => normalizeWithSmall alphabet p.1 p.2)
      (encProd evs eb) eb :=
  (normalize_time eV eA).comp (augment_time eV eA alphabet)

end NspFormalization.FiniteCSPPackedLists
