import NspFormalization.FiniteCSPConsistentDomains
import NspFormalization.FiniteCSPPackedListsSmallTime

namespace NspFormalization.FiniteCSPPackedLists

open FiniteCSPThreeMinimal FiniteCSPConsistentDomains

universe u v w
variable {A : Type u} {V : Type v} {K : Type w} {scope : K → Finset V}

abbrev DomainList (V : Type v) (A : Type u) := List (V × List A)

def unaryEntry (d : V × List A) : Entry V A :=
  ([d.1], d.2.map fun a => [(d.1, a)])

def attachDomains (domains : DomainList V A) (bank : Bank V A) : Bank V A :=
  bank ++ domains.map unaryEntry

variable [DecidableEq A] [DecidableEq V]

/-- The domain list can repeat variables and values. Every occurrence describes the same domain. -/
def DomainModels (D : V → Finset A) (domains : DomainList V A) : Prop :=
  (∀ x, ∃ l, (x, l) ∈ domains) ∧ ∀ x l, (x, l) ∈ domains → l.toFinset = D x

def prepareDomains (alphabet : List A) (domains : DomainList V A) (bank : Bank V A) : Bank V A :=
  normalizeWithSmall alphabet (domains.map Prod.fst) (attachDomains domains bank)

/-- Read the values supported at a variable using a fixed alphabet as a size cap. -/
def readDomain (alphabet : List A) (bank : Bank V A) (x : V) : List A :=
  alphabet.filter fun a => bank.any fun e => e.2.any fun r => r.any fun p => decide (p = (x, a))

def readDomains (alphabet : List A) (vars : List V) (bank : Bank V A) : DomainList V A :=
  vars.map fun x => (x, readDomain alphabet bank x)

private theorem unaryEntry_models {x : V} {s : List A} {D : Finset A} (h : s.toFinset = D) :
    TableModels (D.image fun b => fun _ : ({x} : Finset V) => b) (unaryEntry (x, s)) := by
  have hm (b : A) : RowModels (fun _ : ({x} : Finset V) => b) [(x, b)] := by
    intro y a
    simp [and_comm, eq_comm]
  refine ⟨by simp [unaryEntry], ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨_, List.mem_map.mpr ⟨b, List.mem_toFinset.mp (h.symm ▸ hb), rfl⟩, hm b⟩
  · intro r hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
    exact ⟨_, Finset.mem_image.mpr ⟨b, h ▸ List.mem_toFinset.mpr hb, rfl⟩, hm b⟩

theorem attachDomains_refines {D : V → Finset A} {domains : DomainList V A}
    {rows : Tables A scope} {bank : Bank V A}
    (hd : DomainModels D domains) (hb : BankModels rows bank) :
    BankModels (addDomains D rows) (attachDomains domains bank) := by
  constructor
  · intro j
    cases j with
    | inl k =>
      obtain ⟨t, ht, hm⟩ := hb.1 k
      exact ⟨t, List.mem_append.mpr (Or.inl ht), hm⟩
    | inr x =>
      obtain ⟨l, hl⟩ := hd.1 x
      exact ⟨unaryEntry (x, l), List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨(x, l), hl, rfl⟩)),
        unaryEntry_models (hd.2 x l hl)⟩
  · intro t ht
    obtain ht | ht := List.mem_append.mp ht
    · obtain ⟨k, hm⟩ := hb.2 t ht
      exact ⟨Sum.inl k, hm⟩
    · obtain ⟨⟨x, l⟩, hl, rfl⟩ := List.mem_map.mp ht
      exact ⟨Sum.inr x, unaryEntry_models (hd.2 x l hl)⟩

theorem readDomain_iff {alphabet : List A} (hA : ∀ a, a ∈ alphabet)
    {rows : Tables A (withSmall (withDomains scope))} (hs : Supported rows)
    {bank : Bank V A} (hb : BankModels rows bank) {x : V} {a : A} :
    a ∈ readDomain alphabet bank x ↔ a ∈ liveDomain rows x := by
  simp only [readDomain, List.mem_filter, hA, true_and, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨e, he, r, hr, p, hp, rfl⟩
    obtain ⟨k, hk⟩ := hb.2 e he
    obtain ⟨b, hbr, hbm⟩ := hk.2.2 r hr
    obtain ⟨hx, hxa⟩ := (hbm x a).mp hp
    exact (mem_liveDomain_iff hs k ⟨x, hx⟩ a).mpr ⟨b, hbr, hxa⟩
  · intro ha
    let k : (K ⊕ V) ⊕ SmallIndex V := .inl (.inr x)
    have hx : x ∈ withSmall (withDomains scope) k := Finset.mem_singleton_self x
    obtain ⟨b, hbr, heq⟩ := (mem_liveDomain_iff hs k ⟨x, hx⟩ a).mp ha
    obtain ⟨e, he, hk⟩ := hb.1 k
    obtain ⟨r, hr, hbm⟩ := hk.2.1 b hbr
    exact ⟨e, he, r, hr, (x, a), (hbm x a).mpr ⟨hx, heq⟩, rfl⟩

theorem readDomains_models {alphabet : List A} (hA : ∀ a, a ∈ alphabet)
    {vars : List V} (hv : ∀ x, x ∈ vars)
    {rows : Tables A (withSmall (withDomains scope))} (hs : Supported rows)
    {bank : Bank V A} (hb : BankModels rows bank) :
    DomainModels (liveDomain rows) (readDomains alphabet vars bank) := by
  constructor
  · intro x
    exact ⟨_, List.mem_map.mpr ⟨x, hv x, rfl⟩⟩
  · intro x l hl
    obtain ⟨y, _, he⟩ := List.mem_map.mp hl
    obtain rfl : y = x := congrArg Prod.fst he
    obtain rfl : readDomain alphabet bank y = l := congrArg Prod.snd he
    ext a
    exact List.mem_toFinset.trans (readDomain_iff hA hs hb)

theorem readDomain_length_le (alphabet : List A) (bank : Bank V A) (x : V) :
    (readDomain alphabet bank x).length ≤ alphabet.length := List.length_filter_le _ _

variable [Fintype A] [Inhabited A] [Fintype V] [DecidableEq K] [Fintype K]

theorem prepareDomains_refines (alphabet : List A) (hA : ∀ a, a ∈ alphabet)
    {D : V → Finset A} {domains : DomainList V A} {rows : Tables A scope} {bank : Bank V A}
    (hd : DomainModels D domains) (hb : BankModels rows bank) :
    BankModels (prepare D rows) (prepareDomains alphabet domains bank) := by
  have hv (x : V) : x ∈ domains.map Prod.fst := by
    obtain ⟨l, hl⟩ := hd.1 x
    exact List.mem_map.mpr ⟨(x, l), hl, rfl⟩
  simpa only [prepare, prepareDomains, FiniteCSPPackedTables.tables_normalize] using
    normalizeWithSmall_refines alphabet hA hv (attachDomains_refines hd hb)

section Runtime

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {V A : Type} (eV : V ↪ List Bool) (eA : A ↪ List Bool)

abbrev encDomainList : DomainList V A ↪ List Bool := encList (encProd eV (encList eA))

local notation "er" => encRow eV eA
local notation "et" => encEntry eV eA
local notation "eb" => encBank eV eA
local notation "ed" => encProd eV (encList eA)
local notation "eds" => encDomainList eV eA
local notation "evs" => encList eV

private theorem unaryEntry_time : ComputableInPolyTime unaryEntry ed et := by
  let hv := fst eV (encList eA)
  have hs : ComputableInPolyTime (fun d : V × List A => [d.1]) ed evs :=
    (cons eV).comp (hv.prod (const []))
  have hr : ComputableInPolyTime (fun d : V × List A => d.2.map (fun a => [(d.1, a)])) ed (encList er) := by
    apply mapWithInput (snd eV (encList eA))
    exact (cons (encProd eV eA)).comp (((hv.comp (fst ed eA)).prod (snd ed eA)).prod (const []))
  exact hs.prod hr

theorem attachDomains_time :
    ComputableInPolyTime (fun p : DomainList V A × Bank V A => attachDomains p.1 p.2) (encProd eds eb) eb := by
  unfold attachDomains
  apply listAppend' (snd eds eb)
  apply mapWithInput (fst eds eb)
  exact (unaryEntry_time eV eA).comp (snd (encProd eds eb) ed)

variable [DecidableEq V] [DecidableEq A]

theorem prepareDomains_time (alphabet : List A) :
    ComputableInPolyTime (fun p : DomainList V A × Bank V A => prepareDomains alphabet p.1 p.2)
      (encProd eds eb) eb := by
  have hv : ComputableInPolyTime (fun p : DomainList V A × Bank V A => p.1.map Prod.fst)
      (encProd eds eb) evs := mapWithInput (fst eds eb) (snd (encProd eds eb) ed).fst'
  exact (normalizeWithSmall_time eV eA alphabet).comp (hv.prod (attachDomains_time eV eA))

theorem readDomain_time (alphabet : List A) :
    ComputableInPolyTime (fun p : V × Bank V A => readDomain alphabet p.2 p.1)
      (encProd eV eb) (encList eA) := by
  unfold readDomain
  let e := encProd eV eb
  let e1 := encProd e eA
  let e2 := encProd e1 et
  let e3 := encProd e2 er
  apply filterWithInput (const alphabet)
  apply anyWithInput (fst e eA).snd'
  apply anyWithInput (snd e1 et).snd'
  apply anyWithInput (snd e2 er)
  have h := (fst e3 (encProd eV eA)).fst'.fst'
  exact decide_eq' (snd e3 (encProd eV eA)) (h.fst'.fst'.prod h.snd')

theorem readDomains_time (alphabet : List A) :
    ComputableInPolyTime (fun p : List V × Bank V A => readDomains alphabet p.1 p.2)
      (encProd evs eb) eds := by
  unfold readDomains
  apply mapWithInput (fst evs eb)
  let hv := snd (encProd evs eb) eV
  exact hv.prod ((readDomain_time eV eA alphabet).comp (hv.prod (fst (encProd evs eb) eV).snd'))

end Runtime

end NspFormalization.FiniteCSPPackedLists
