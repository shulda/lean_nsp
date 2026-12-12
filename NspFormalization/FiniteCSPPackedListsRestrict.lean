import NspFormalization.FiniteCSPPackedListsDomains
import NspFormalization.FiniteCSPVariableProjection

namespace NspFormalization.FiniteCSPPackedLists

open FiniteCSPThreeMinimal FiniteCSPRetraction FiniteCSPVariableProjection

universe u v w
variable {A : Type u} {V : Type v} {K : Type w} {scope : K → Finset V}
variable [DecidableEq A] [DecidableEq V]

def allows (domains : DomainList V A) (p : V × A) : Bool :=
  domains.any fun d => decide (d.1 = p.1) && d.2.any (fun a => decide (a = p.2))

/-- Delete precisely the rows that use a value outside its current domain. -/
def restrictBank (domains : DomainList V A) (bank : Bank V A) : Bank V A :=
  bank.map fun t => (t.1, t.2.filter fun r => r.all (allows domains))

theorem allows_iff {D : V → Finset A} {domains : DomainList V A}
    (h : DomainModels D domains) (x : V) (a : A) : allows domains (x, a) = true ↔ a ∈ D x := by
  simp only [allows, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨y, l⟩, hl, hy, b, hb, rfl⟩
    dsimp at hy
    subst y
    exact h.2 x l hl ▸ List.mem_toFinset.mpr hb
  · intro ha
    obtain ⟨l, hl⟩ := h.1 x
    exact ⟨(x, l), hl, rfl, a, List.mem_toFinset.mp (h.2 x l hl ▸ ha), rfl⟩

private theorem all_allows_iff {D : V → Finset A} {domains : DomainList V A}
    (h : DomainModels D domains) {s : Finset V} {a : Tuple A s} {r : Row V A}
    (hr : RowModels a r) : r.all (allows domains) = true ↔ ∀ x : s, a x ∈ D x.val := by
  rw [List.all_eq_true]
  constructor
  · intro ha x
    exact (allows_iff h x.val (a x)).mp (ha _ ((hr x.val (a x)).mpr ⟨x.property, rfl⟩))
  · rintro ha ⟨x, b⟩ hp
    obtain ⟨hx, rfl⟩ := (hr x b).mp hp
    exact (allows_iff h x (a ⟨x, hx⟩)).mpr (ha ⟨x, hx⟩)

private theorem restrict_entry_models {D : V → Finset A} {domains : DomainList V A}
    (hd : DomainModels D domains) {rows : Tables A scope} {k : K} {e : Entry V A}
    (hm : TableModels (rows k) e) :
    TableModels (restrictValues D rows k) (e.1, e.2.filter fun r => r.all (allows domains)) := by
  refine ⟨hm.1, ?_, ?_⟩
  · intro a ha
    obtain ⟨ha', hall⟩ := Finset.mem_filter.mp ha
    obtain ⟨r, hr, hmr⟩ := hm.2.1 a ha'
    exact ⟨r, List.mem_filter.mpr ⟨hr, (all_allows_iff hd hmr).mpr hall⟩, hmr⟩
  · intro r hr
    obtain ⟨hr', hall⟩ := List.mem_filter.mp hr
    obtain ⟨a, ha, hmr⟩ := hm.2.2 r hr'
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, (all_allows_iff hd hmr).mp hall⟩, hmr⟩

theorem restrictBank_refines {D : V → Finset A} {domains : DomainList V A}
    {rows : Tables A scope} {bank : Bank V A} (hd : DomainModels D domains) (hb : BankModels rows bank) :
    BankModels (restrictValues D rows) (restrictBank domains bank) := by
  constructor
  · intro k
    obtain ⟨e, he, hm⟩ := hb.1 k
    exact ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, restrict_entry_models hd hm⟩
  · intro e he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    obtain ⟨k, hm⟩ := hb.2 t ht
    exact ⟨k, restrict_entry_models hd hm⟩

/-- A proof-level view of retained-variable tables in their original variable names. -/
def ambientTables {keep : Finset V} {subScopes : K → Finset keep} (rows : Tables A subScopes) :
    Tables A (fun k => ambient (subScopes k)) := fun k => (rows k).image liftTuple

def keeps (keep : List V) (x : V) : Bool := keep.any fun y => decide (y = x)

/-- Project to the retained variable names, preserving table order and nullary rows. -/
def projectBank (keep : List V) (bank : Bank V A) : Bank V A :=
  bank.map fun t => (t.1.filter (keeps keep), t.2.map fun r => r.filter fun p => keeps keep p.1)

@[simp] theorem keeps_iff (keep : List V) (x : V) : keeps keep x = true ↔ x ∈ keep := by
  simp [keeps, List.any_eq_true]

private theorem mem_ambient_subScope {keep s : Finset V} {x : V} :
    x ∈ ambient (subScope keep s) ↔ x ∈ keep ∧ x ∈ s := by
  constructor
  · intro hx
    have hk := ambient_subset _ hx
    have ht : (⟨x, hk⟩ : keep) ∈ subScope keep s := (mem_ambient _).mp hx
    exact ⟨hk, mem_subScope.mp ht⟩
  · rintro ⟨hk, hs⟩
    exact (mem_ambient _ (x := ⟨x, hk⟩)).mpr (mem_subScope.mpr hs)

omit [DecidableEq A] in
private theorem project_row_models {keep : List V} {s : Finset V} {a : Tuple A s} {r : Row V A}
    (hr : RowModels a r) : RowModels (liftTuple (dropTuple keep.toFinset a))
      (r.filter fun p => keeps keep p.1) := by
  intro x b
  simp only [List.mem_filter, keeps_iff]
  constructor
  · rintro ⟨hm, hk⟩
    obtain ⟨hs, he⟩ := (hr x b).mp hm
    exact ⟨mem_ambient_subScope.mpr ⟨List.mem_toFinset.mpr hk, hs⟩, he⟩
  · rintro ⟨hx, he⟩
    obtain ⟨hk, hs⟩ := mem_ambient_subScope.mp hx
    exact ⟨(hr x b).mpr ⟨hs, he⟩, List.mem_toFinset.mp hk⟩

private theorem project_entry_models {keep : List V} {rows : Tables A scope} {k : K} {e : Entry V A}
    (hm : TableModels (rows k) e) :
    TableModels (ambientTables (subTables keep.toFinset rows) k)
      (e.1.filter (keeps keep), e.2.map fun r => r.filter fun p => keeps keep p.1) := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    have he : x ∈ e.1.toFinset ↔ x ∈ scope k := by rw [hm.1]
    simp [List.mem_toFinset, mem_ambient_subScope, and_comm, ← he]
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨r, hr, hmr⟩ := hm.2.1 c hc
    exact ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, project_row_models hmr⟩
  · intro r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    obtain ⟨a, ha, hma⟩ := hm.2.2 q hq
    exact ⟨_, Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨a, ha, rfl⟩, rfl⟩, project_row_models hma⟩

theorem projectBank_refines (keep : List V) {rows : Tables A scope} {bank : Bank V A}
    (hb : BankModels rows bank) :
    BankModels (ambientTables (subTables keep.toFinset rows)) (projectBank keep bank) := by
  constructor
  · intro k
    obtain ⟨e, he, hm⟩ := hb.1 k
    exact ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, project_entry_models hm⟩
  · intro e he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    obtain ⟨k, hm⟩ := hb.2 t ht
    exact ⟨k, project_entry_models hm⟩

section Runtime

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {V A : Type} [DecidableEq V] [DecidableEq A] (eV : V ↪ List Bool) (eA : A ↪ List Bool)

local notation "ec" => encProd eV eA
local notation "er" => encRow eV eA
local notation "et" => encEntry eV eA
local notation "eb" => encBank eV eA
local notation "ed" => encProd eV (encList eA)
local notation "eds" => encDomainList eV eA
local notation "evs" => encList eV

theorem allows_time : ComputableInPolyTime (fun p : DomainList V A × (V × A) => allows p.1 p.2)
    (encProd eds ec) encBool := by
  unfold allows
  let e := encProd eds ec
  let ep := encProd e ed
  apply anyWithInput (fst eds ec)
  let hp := (fst e ed).snd'
  let hd := snd e ed
  have hv := decide_eq' hd.fst' hp.fst'
  have ha : ComputableInPolyTime (fun p : (DomainList V A × (V × A)) × (V × List A) =>
      p.2.2.any (fun a => decide (a = p.1.2.2))) ep encBool := by
    apply anyWithInput hd.snd'
    exact decide_eq' (snd ep eA) (hp.snd'.comp (fst ep eA))
  exact bool_and.comp (hv.prod ha)

theorem restrictBank_time : ComputableInPolyTime
    (fun p : DomainList V A × Bank V A => restrictBank p.1 p.2) (encProd eds eb) eb := by
  unfold restrictBank
  let e := encProd eds eb
  let ep := encProd e et
  let ep' := encProd ep er
  apply mapWithInput (snd eds eb)
  apply (snd e et).fst'.prod
  apply filterWithInput (snd e et).snd'
  apply allWithInput (snd ep er)
  exact (allows_time eV eA).comp ((fst ep' ec).fst'.fst'.fst'.prod (snd ep' ec))

theorem keeps_time : ComputableInPolyTime (fun p : List V × V => keeps p.1 p.2)
    (encProd evs eV) encBool := by
  unfold keeps
  let e := encProd evs eV
  apply anyWithInput (fst evs eV)
  exact decide_eq' (snd e eV) (fst e eV).snd'

omit [DecidableEq A] in
theorem projectBank_time : ComputableInPolyTime
    (fun p : List V × Bank V A => projectBank p.1 p.2) (encProd evs eb) eb := by
  unfold projectBank
  let e := encProd evs eb
  let ep := encProd e et
  let ep' := encProd ep er
  apply mapWithInput (snd evs eb)
  have hs : ComputableInPolyTime (fun p : (List V × Bank V A) × Entry V A => p.2.1.filter (keeps p.1.1))
      ep evs := by
    apply filterWithInput (snd e et).fst'
    exact (keeps_time eV).comp ((fst ep eV).fst'.fst'.prod (snd ep eV))
  apply hs.prod
  apply mapWithInput (snd e et).snd'
  apply filterWithInput (snd ep er)
  exact (keeps_time eV).comp ((fst ep' ec).fst'.fst'.fst'.prod (snd ep' ec).fst')

end Runtime

end NspFormalization.FiniteCSPPackedLists
