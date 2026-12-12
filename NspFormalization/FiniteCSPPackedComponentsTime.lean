import NspFormalization.FiniteCSPPackedComponents
import NspFormalization.FiniteCSPDomainTestsTime

namespace NspFormalization.FiniteCSPPackedLists

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {V A : Type} [DecidableEq V] [DecidableEq A]
variable (eV : V ↪ List Bool) (eA : A ↪ List Bool)

local notation "ec" => encProd eV eA
local notation "er" => encRow eV eA
local notation "et" => encEntry eV eA
local notation "eb" => encBank eV eA
local notation "ea" => encList eA
local notation "ed" => encProd eV ea
local notation "eds" => encDomainList eV eA
local notation "eo" => Turing.MultiTapeTM.encOption eds
local notation "etests" => encList ea
local notation "eitem" => encProd eV etests
local notation "eitems" => encList eitem

private theorem fitsChoice_time : ComputableInPolyTime
    (fun p : (V × A) × (V × List A) => fitsChoice p.1 p.2) (encProd ec ed) encBool := by
  unfold fitsChoice
  let e := encProd ec ed
  let a := fst ec ed
  let d := snd ec ed
  have h : ComputableInPolyTime (fun p : (V × A) × (V × List A) =>
      p.2.2.any (fun b => decide (b = p.1.2))) e encBool := by
    apply anyWithInput d.snd'
    exact decide_eq' (snd e eA) (a.snd'.comp (fst e eA))
  exact (ComputableInPolyTime.ite (decide_eq' d.fst' a.fst') h (const true)).of_enc_eq
    (fun p => by simp)

theorem fitsChoices_time : ComputableInPolyTime
    (fun p : DomainList V A × Row V A => fitsChoices p.1 p.2) (encProd eds er) encBool := by
  unfold fitsChoices
  let e := encProd eds er
  let ep := encProd e ec
  let epp := encProd ep ed
  apply allWithInput (snd eds er)
  apply allWithInput (fst e ec).fst'
  exact (fitsChoice_time eV eA).comp ((fst ep ed).snd'.prod (snd ep ed))

theorem supportsChoices_time : ComputableInPolyTime
    (fun p : Bank V A × DomainList V A => supportsChoices p.1 p.2) (encProd eb eds) encBool := by
  unfold supportsChoices
  let e := encProd eb eds
  let ep := encProd e et
  apply allWithInput (fst eb eds)
  apply anyWithInput (snd e et).snd'
  exact (fitsChoices_time eV eA).comp ((fst ep er).fst'.snd'.prod (snd ep er))

omit [DecidableEq A] in
private theorem hasChoice_time : ComputableInPolyTime
    (fun p : DomainList V A × V => hasChoice p.1 p.2) (encProd eds eV) encBool := by
  unfold hasChoice
  let e := encProd eds eV
  apply anyWithInput (fst eds eV)
  exact decide_eq' (snd e ed).fst' (fst e ed).snd'

/-- One step reads a materialized list of candidate components for its variable. -/
private def selectChoiceStep (bank : Bank V A) (state : Option (DomainList V A))
    (item : V × List (List A)) : Option (DomainList V A) :=
  state.elim none fun chosen =>
    if hasChoice chosen item.1 then some chosen
    else (item.2.find? (fun c => supportsChoices bank ((item.1,c) :: chosen))).map
      (fun c => (item.1,c) :: chosen)

private def finishChoice (bank : Bank V A) (state : Option (DomainList V A)) : Option (DomainList V A) :=
  state.elim none fun chosen => if supportsChoices bank chosen then some chosen else none

private def selectChoiceFold (bank : Bank V A) (items : List (V × List (List A)))
    (chosen : DomainList V A) : Option (DomainList V A) :=
  finishChoice bank (items.foldl (selectChoiceStep bank) (some chosen))

private theorem foldl_selectChoice_none (bank : Bank V A) (items : List (V × List (List A))) :
    items.foldl (selectChoiceStep bank) none = none := by
  induction items with
  | nil => rfl
  | cons i items ih => exact ih

private theorem selectChoiceFold_eq (components : List A → List (List A)) (bank : Bank V A)
    (rest chosen : DomainList V A) :
    selectChoiceFold bank (rest.map fun d => (d.1,components d.2)) chosen =
      selectComponents components bank rest chosen := by
  induction rest generalizing chosen with
  | nil => rfl
  | cons d rest ih =>
    obtain ⟨x,l⟩ := d
    by_cases h : hasChoice chosen x = true
    · simpa [selectChoiceFold,selectChoiceStep,selectComponents,h] using ih chosen
    · cases hfind : (components l).find? (fun c => supportsChoices bank ((x,c) :: chosen)) with
      | none =>
        simp [selectChoiceFold,selectChoiceStep,selectComponents,h,hfind,foldl_selectChoice_none,finishChoice]
      | some c => simpa [selectChoiceFold,selectChoiceStep,selectComponents,h,hfind] using ih ((x,c) :: chosen)

private theorem selectChoiceStep_time : ComputableInPolyTime
    (fun p : (Bank V A × Option (DomainList V A)) × (V × List (List A)) =>
      selectChoiceStep p.1.1 p.1.2 p.2) (encProd (encProd eb eo) eitem) eo := by
  unfold selectChoiceStep
  let ep := encProd (encProd eb eo) eitem
  let eq := encProd ep eds
  let chosen := snd ep eds
  let item := (fst ep eds).snd'
  let bank := (fst ep eds).fst'.fst'
  have selected := (hasChoice_time eV eA).comp (chosen.prod item.fst')
  have extend : ComputableInPolyTime (fun p : (((Bank V A × Option (DomainList V A)) ×
      (V × List (List A))) × DomainList V A) × List A =>
        (p.1.1.2.1,p.2) :: p.1.2) (encProd eq ea) eds := by
    let hq := fst eq ea
    exact (cons ed).comp (((item.fst'.comp hq).prod (snd eq ea)).prod (chosen.comp hq))
  have hcand : ComputableInPolyTime (fun p : ((Bank V A × Option (DomainList V A)) ×
      (V × List (List A))) × DomainList V A =>
        p.1.2.2.find? (fun c => supportsChoices p.1.1.1 ((p.1.2.1,c) :: p.2)))
      eq (Turing.MultiTapeTM.encOption ea) := by
    apply findWithInput item.snd'
    exact (supportsChoices_time eV eA).comp ((bank.comp (fst eq ea)).prod extend)
  have hd := optionElimWithInput
    (body := fun (p : ((Bank V A × Option (DomainList V A)) × (V × List (List A))) × DomainList V A) c =>
      some ((p.1.2.1,c) :: p.2)) hcand (const none (encOut := eo)) ((optionSome eds).comp extend)
  apply optionElimWithInput (fst (encProd eb eo) eitem).snd' (const none)
  apply ComputableInPolyTime.ite selected ((optionSome eds).comp chosen)
  exact hd.of_enc_eq (fun p => by cases p.1.2.2.find? (fun c => supportsChoices p.1.1.1 ((p.1.2.1,c) :: p.2)) <;> rfl)

private theorem finishChoice_time : ComputableInPolyTime
    (fun p : Bank V A × Option (DomainList V A) => finishChoice p.1 p.2)
    (encProd eb eo) eo := by
  unfold finishChoice
  let ep := encProd eb eo
  let hx := fst ep eds
  let hy := snd ep eds
  apply optionElimWithInput (snd eb eo) (const none)
  exact ComputableInPolyTime.ite ((supportsChoices_time eV eA).comp (hx.fst'.prod hy))
    ((optionSome eds).comp hy) (const none)

private theorem encList_sublist_le {T : Type} (e : T ↪ List Bool) {xs ys : List T}
    (h : xs.Sublist ys) : ((encList e) xs).length ≤ ((encList e) ys).length := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => rw [encList_cons,List.length_append]; omega
  | cons_cons _ _ ih => rw [encList_cons,encList_cons,List.length_append,List.length_append]; omega

private theorem encList_member_le {T : Type} (e : T ↪ List Bool) {v : T} {xs : List T}
    (h : v ∈ xs) : (e v).length ≤ ((encList e) xs).length := by
  have h' := encList_sublist_le e (List.singleton_sublist.mpr h)
  rw [encList_cons,List.length_append,length_delimit] at h'
  omega

private theorem selectChoiceStep_length (bank : Bank V A) (state : Option (DomainList V A))
    (item : V × List (List A)) :
    (eo (selectChoiceStep bank state item)).length ≤ (eo state).length + (2 * (eitem item).length + 1) := by
  cases state with
  | none => exact Nat.le_add_right _ _
  | some chosen =>
    by_cases h : hasChoice chosen item.1 = true
    · simp [selectChoiceStep,h]
    · cases hfind : (item.2.find? (fun c => supportsChoices bank ((item.1,c) :: chosen))) with
      | none =>
        rw [show selectChoiceStep bank (some chosen) item = none from by simp [selectChoiceStep,h,hfind]]
        exact Nat.zero_le _
      | some c =>
        have hmem := encList_member_le ea (List.mem_of_find?_eq_some hfind)
        rw [show selectChoiceStep bank (some chosen) item = some ((item.1,c) :: chosen) from
          by simp [selectChoiceStep,h,hfind]]
        change (true :: eds ((item.1,c) :: chosen)).length ≤
          (true :: eds chosen).length + (2 * (eitem item).length + 1)
        simp only [encDomainList,encList_cons,List.length_append,length_delimit,length_encProd,List.length_cons]
        omega

private theorem selectChoiceFold_length (bank : Bank V A) (items : List (V × List (List A)))
    (state : Option (DomainList V A)) :
    (eo (items.foldl (selectChoiceStep bank) state)).length ≤ (eo state).length + (eitems items).length := by
  induction items generalizing state with
  | nil => exact Nat.le_add_right _ _
  | cons item items ih =>
    rw [List.foldl_cons,encList_cons,List.length_append,length_delimit]
    have hstep := selectChoiceStep_length eV eA bank state item
    have hfold := ih (selectChoiceStep bank state item)
    omega

private theorem selectChoiceFold_time : ComputableInPolyTime
    (fun p : Bank V A × List (V × List (List A)) => selectChoiceFold p.1 p.2 [])
    (encProd eb eitems) eo := by
  let e := encProd eb eitems
  let base : Option (DomainList V A) := some []
  let B (p : Bank V A × List (V × List (List A))) := (eo base).length + (e p).length
  have hId : PolyBounded (fun p => (e p).length) (fun p => (e p).length) :=
    ⟨id,Cslib.PolynomiallyBounded.id,fun _ => le_rfl⟩
  have hB : PolyBounded (fun p => (e p).length) B := (PolyBounded.const _).add hId
  have hstates (p : Bank V A × List (V × List (List A))) (i : Nat) (_ : i ≤ p.2.length) :
      (eo ((p.2.take i).foldl (selectChoiceStep p.1) base)).length ≤ B p := by
    have h := selectChoiceFold_length eV eA p.1 (p.2.take i) base
    have ht := encList_sublist_le eitem (List.take_sublist (l := p.2) i)
    have hsize : (eitems p.2).length ≤ (e p).length := by
      change (eitems p.2).length ≤ ((encProd eb eitems) p).length
      rw [length_encProd]
      omega
    exact h.trans (Nat.add_le_add_left (ht.trans hsize) _)
  have hfold := foldlWith (fst eb eitems) (snd eb eitems) (const base)
    (selectChoiceStep_time eV eA) hB hstates
  exact (finishChoice_time eV eA).comp ((fst eb eitems).prod hfold)

/-- Bit-time of the actual greedy choice on raw domain lists and banks.
    Each stored choice is paid for by its variable's materialized candidate list. -/
theorem selectComponents_time {components : List A → List (List A)}
    (hcomponents : ComputableInPolyTime components ea etests) :
    ComputableInPolyTime (fun p : Bank V A × DomainList V A =>
      selectComponents components p.1 p.2 []) (encProd eb eds) eo := by
  let e := encProd eb eds
  let hp := snd e ed
  have hitems : ComputableInPolyTime (fun p : Bank V A × DomainList V A =>
      p.2.map fun d => (d.1,components d.2)) e eitems :=
    mapWithInput (snd eb eds) (hp.fst'.prod (hcomponents.comp hp.snd'))
  apply ((selectChoiceFold_time eV eA).comp ((fst eb eds).prod hitems)).of_enc_eq
  intro p
  exact congrArg eo (selectChoiceFold_eq components p.1 p.2 []).symm

theorem selectActualComponents_time (alphabet : List A) (hA : ∀ a, a ∈ alphabet)
    (w : A → A → A → A) :
    ComputableInPolyTime (fun p : Bank V A × DomainList V A =>
      selectComponents (FiniteCSPDomainTests.terminalCandidates alphabet w) p.1 p.2 [])
      (encProd eb eds) eo :=
  selectComponents_time eV eA (FiniteCSPDomainTests.terminalCandidates_time alphabet hA eA w)

end NspFormalization.FiniteCSPPackedLists
