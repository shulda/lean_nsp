import NspFormalization.FiniteCSPComponentCompletion
import NspFormalization.FiniteCSPPackedListsDomains

namespace NspFormalization.FiniteCSPPackedLists

open BulatovComponents Cslib.Logic FiniteCSPThreeMinimal FiniteCSPCenteredCopies
open FiniteCSPComponentSelection
open FiniteTermTheorem (Term)
open StandardLeafTable (WNU3 indexed)

universe u v k
variable {A : Type u} {V : Type v} {K : Type k} {scope : K → Finset V}
variable [DecidableEq A] [DecidableEq V]

/-- A partial choice constrains a row only at the variables already chosen. -/
def fitsChoice (p : V × A) (d : V × List A) : Bool :=
  if d.1 = p.1 then d.2.any (fun a => decide (a = p.2)) else true

def fitsChoices (choices : DomainList V A) (r : Row V A) : Bool :=
  r.all fun p => choices.all (fitsChoice p)

/-- Check for a compatible surviving row in every table, including an
    empty-scope table, which must still have a row. -/
def supportsChoices (bank : Bank V A) (choices : DomainList V A) : Bool :=
  bank.all fun e => e.2.any (fitsChoices choices)

def hasChoice (choices : DomainList V A) (x : V) : Bool :=
  choices.any fun d => decide (d.1 = x)

/-- Greedy component selection. Duplicate domain keys reuse the choice
    already made on their first occurrence. -/
def selectComponents (components : List A → List (List A)) (bank : Bank V A) :
    DomainList V A → DomainList V A → Option (DomainList V A)
  | [], chosen => if supportsChoices bank chosen then some chosen else none
  | (x, domain) :: rest, chosen =>
    if hasChoice chosen x then selectComponents components bank rest chosen
    else match (components domain).find? (fun c => supportsChoices bank ((x,c) :: chosen)) with
      | none => none
      | some c => selectComponents components bank rest ((x,c) :: chosen)

abbrev chosenKeys (choices : DomainList V A) : Finset V := (choices.map Prod.fst).toFinset

omit [DecidableEq A] in
theorem mem_chosenKeys {choices : DomainList V A} {x : V} :
    x ∈ chosenKeys choices ↔ ∃ l, (x,l) ∈ choices := by
  simp only [chosenKeys, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨y,l⟩,hl,rfl⟩
    exact ⟨l,hl⟩
  · rintro ⟨l,hl⟩
    exact ⟨(x,l),hl,rfl⟩

omit [DecidableEq A] in
@[simp] theorem hasChoice_iff {choices : DomainList V A} {x : V} :
    hasChoice choices x = true ↔ x ∈ chosenKeys choices := by
  simp only [hasChoice,List.any_eq_true,decide_eq_true_eq,mem_chosenKeys]
  constructor
  · rintro ⟨⟨y,l⟩,hl,rfl⟩
    exact ⟨l,hl⟩
  · rintro ⟨l,hl⟩
    exact ⟨(x,l),hl,rfl⟩

omit [DecidableEq A] in
@[simp] theorem chosenKeys_cons (x : V) (l : List A) (choices : DomainList V A) :
    chosenKeys ((x,l) :: choices) = insert x (chosenKeys choices) := by
  simp [chosenKeys]

/-- Every stored list realizes the prescribed typed component of its variable. -/
def ChosenModels (D : V → Finset A) (C : ∀ x, Set (D x)) (chosen : DomainList V A) : Prop :=
  ∀ x l, (x,l) ∈ chosen → ∀ a, a ∈ l ↔ a ∈ Subtype.val '' C x

theorem fitsChoices_iff {D : V → Finset A} {C : ∀ x, Set (D x)}
    {choices : DomainList V A} (hC : ChosenModels D C choices)
    {s : Finset V} {a : Tuple A s} {r : Row V A} (hr : RowModels a r) :
    fitsChoices choices r = true ↔ ∀ j : s, j.val ∈ chosenKeys choices → a j ∈ Subtype.val '' C j.val := by
  simp only [fitsChoices,List.all_eq_true]
  constructor
  · intro h j hj
    obtain ⟨l,hl⟩ := mem_chosenKeys.mp hj
    have he := h (j.val,a j) ((hr j.val (a j)).mpr ⟨j.property,rfl⟩) (j.val,l) hl
    exact (hC j.val l hl (a j)).mp (by simpa [fitsChoice] using he)
  · rintro h ⟨x,b⟩ hp ⟨y,l⟩ hyl
    by_cases hxy : y = x
    · subst y
      obtain ⟨hx,rfl⟩ := (hr x b).mp hp
      have hm := (hC x l hyl (a ⟨x,hx⟩)).mpr (h ⟨x,hx⟩ (mem_chosenKeys.mpr ⟨l,hyl⟩))
      simpa [fitsChoice] using hm
    · simp [fitsChoice,hxy]

theorem supportsChoices_iff {D : V → Finset A} {C : ∀ x, Set (D x)}
    {choices : DomainList V A} (hC : ChosenModels D C choices)
    {rows : Tables A scope} {bank : Bank V A} (hb : BankModels rows bank) :
    supportsChoices bank choices = true ↔ SupportedOn rows (chosenKeys choices) C := by
  simp only [supportsChoices,List.all_eq_true,List.any_eq_true,SupportedOn]
  constructor
  · intro h k
    obtain ⟨t,ht,hm⟩ := hb.1 k
    obtain ⟨r,hr,hf⟩ := h t ht
    obtain ⟨a,ha,hmr⟩ := hm.2.2 r hr
    exact ⟨a,ha,(fitsChoices_iff hC hmr).mp hf⟩
  · intro h t ht
    obtain ⟨k,hm⟩ := hb.2 t ht
    obtain ⟨a,ha,hf⟩ := h k
    obtain ⟨r,hr,hmr⟩ := hm.2.1 a ha
    exact ⟨r,hr,(fitsChoices_iff hC hmr).mpr hf⟩

variable {D : V → Finset A} {w : A → A → A → A}

/-- Soundness and completeness of the component enumeration on the current
    explicit domains. Lists can repeat components or elements. -/
def ComponentCandidates (hc : Term.Conservative w) (D : V → Finset A)
    (domains : DomainList V A) (components : List A → List (List A)) : Prop :=
  ∀ x l, (x,l) ∈ domains →
    (∀ c ∈ components l, ∃ E : Set (D x),
      IsTerminalComponent (domainOp hc (D x : Set A)) E ∧
      ∀ a, a ∈ c ↔ a ∈ Subtype.val '' E) ∧
    ∀ E : Set (D x), IsTerminalComponent (domainOp hc (D x : Set A)) E →
      ∃ c ∈ components l, ∀ a, a ∈ c ↔ a ∈ Subtype.val '' E

omit [DecidableEq A] [DecidableEq V] in
private theorem chosenModels_cons {C : ∀ x, Set (D x)} {chosen : DomainList V A}
    {x : V} {c : List A} (hm : ChosenModels D C chosen)
    (hx : ∀ a, a ∈ c ↔ a ∈ Subtype.val '' C x) :
    ChosenModels D C ((x,c) :: chosen) := by
  intro y l hy
  rcases List.mem_cons.mp hy with he | hy
  · cases he
    exact hx
  · exact hm y l hy

omit [DecidableEq A] in
private theorem chosenModels_congr {C E : ∀ x, Set (D x)} {chosen : DomainList V A}
    (hm : ChosenModels D C chosen) (h : ∀ x ∈ chosenKeys chosen, E x = C x) :
    ChosenModels D E chosen := by
  intro x l hl a
  rw [h x (mem_chosenKeys.mpr ⟨l,hl⟩)]
  exact hm x l hl a

private theorem selectComponents_loop [Finite A] [Finite V] [Finite K]
    (hc : Term.Conservative w) (hw : WNU3 w)
    (hcover : CoversSmall scope) {rows : Tables A scope}
    (hstable : Supported rows) (hrows : Respects (fun x => (D x : Set A)) rows)
    (hfull : ∀ x a, a ∈ D x → Partial rows (fun _ : ({x} : Finset V) => a))
    (hpoly : ∀ k, IsPolymorphism (indexed w) (rows k : Set (Tuple A (scope k))))
    {bank : Bank V A} (hb : BankModels rows bank)
    {domains : DomainList V A} {components : List A → List (List A)}
    (hcandidates : ComponentCandidates hc D domains components)
    (rest : DomainList V A) (hrest : ∀ d ∈ rest, d ∈ domains)
    (chosen : DomainList V A) (C : ∀ x, Set (D x))
    (hm : ChosenModels D C chosen)
    (ht : ∀ x ∈ chosenKeys chosen, IsTerminalComponent (domainOp hc (D x : Set A)) (C x))
    (hs : SupportedOn rows (chosenKeys chosen) C) :
    ∃ out E, selectComponents components bank rest chosen = some out ∧
      chosenKeys out = chosenKeys rest ∪ chosenKeys chosen ∧ ChosenModels D E out ∧
      (∀ x ∈ chosenKeys out, IsTerminalComponent (domainOp hc (D x : Set A)) (E x)) ∧
      SupportedOn rows (chosenKeys out) E := by
  induction rest generalizing chosen C with
  | nil =>
    exact ⟨chosen,C,by simp [selectComponents,(supportsChoices_iff hm hb).mpr hs],
      by simp [chosenKeys],hm,ht,hs⟩
  | cons d rest ih =>
    obtain ⟨x,l⟩ := d
    have hrest' (d : V × List A) (hd : d ∈ rest) := hrest d (List.mem_cons_of_mem _ hd)
    by_cases hchosen : hasChoice chosen x = true
    · obtain ⟨out,E,hout,hkeys,hEm,hEt,hEs⟩ := ih hrest' chosen C hm ht hs
      refine ⟨out,E,by simpa [selectComponents,hchosen] using hout,?_,hEm,hEt,hEs⟩
      rw [hkeys,chosenKeys_cons,Finset.insert_union,Finset.insert_eq_of_mem]
      exact Finset.mem_union.mpr (Or.inr (hasChoice_iff.mp hchosen))
    · have hnot : x ∉ chosenKeys chosen := fun h => hchosen (hasChoice_iff.mpr h)
      have hcan := hcandidates x l (hrest _ List.mem_cons_self)
      obtain ⟨F,hF,hFC,hFs⟩ := complete_components hc hw hcover hstable hrows hfull hpoly
        (chosenKeys chosen) C ht hs
      obtain ⟨d,hd,hdF⟩ := hcan.2 (F x) (hF x)
      have hFd : ChosenModels D F ((x,d) :: chosen) := chosenModels_cons (chosenModels_congr hm hFC) hdF
      have hTest : supportsChoices bank ((x,d) :: chosen) = true :=
        (supportsChoices_iff hFd hb).mpr fun k => by
          obtain ⟨a,ha,hₐ⟩ := hFs k
          exact ⟨a,ha,fun j _ => hₐ j⟩
      cases hef : (components l).find? (fun c => supportsChoices bank ((x,c) :: chosen)) with
      | none => exact ((List.find?_eq_none.mp hef) d hd hTest).elim
      | some c =>
        obtain ⟨B,hB,hBm⟩ := hcan.1 c (List.mem_of_find?_eq_some hef)
        let E₁ := Function.update C x B
        have he (z : V) (hz : z ∈ chosenKeys chosen) : E₁ z = C z :=
          Function.update_of_ne (show z ≠ x from fun h => hnot (h ▸ hz)) _ _
        have hE₁m : ChosenModels D E₁ ((x,c) :: chosen) :=
          chosenModels_cons (chosenModels_congr hm he) (by simpa [E₁] using hBm)
        have hE₁t (z : V) (hz : z ∈ chosenKeys ((x,c) :: chosen)) :
            IsTerminalComponent (domainOp hc (D z : Set A)) (E₁ z) := by
          rcases Finset.mem_insert.mp (chosenKeys_cons x c chosen ▸ hz) with rfl | hz
          · simpa [E₁] using hB
          · rw [he z hz]
            exact ht z hz
        have hE₁s : SupportedOn rows (chosenKeys ((x,c) :: chosen)) E₁ :=
          (supportsChoices_iff hE₁m hb).mp
            (List.find?_some (p := fun c => supportsChoices bank ((x,c) :: chosen)) hef)
        obtain ⟨out,E,hout,hkeys,hEm,hEt,hEs⟩ := ih hrest' ((x,c) :: chosen) E₁ hE₁m hE₁t hE₁s
        refine ⟨out,E,by simpa [selectComponents,hchosen,hef] using hout,?_,hEm,hEt,hEs⟩
        rw [hkeys,chosenKeys_cons,chosenKeys_cons,Finset.insert_union,Finset.union_insert]

/-- On nonempty prepared tables, greedy selection yields one actual-domain
    terminal component per variable and a compatible row in every table. -/
theorem selectComponents_correct [Finite A] [Finite V] [Finite K]
    (hc : Term.Conservative w) (hw : WNU3 w)
    (hcover : CoversSmall scope) {rows : Tables A scope}
    (hstable : Supported rows) (hrows : Respects (fun x => (D x : Set A)) rows)
    (hfull : ∀ x a, a ∈ D x → Partial rows (fun _ : ({x} : Finset V) => a))
    (hpoly : ∀ k, IsPolymorphism (indexed w) (rows k : Set (Tuple A (scope k))))
    (hne : ∀ k, (rows k).Nonempty) {bank : Bank V A} (hb : BankModels rows bank)
    {domains : DomainList V A} (hd : DomainModels D domains) {components : List A → List (List A)}
    (hcandidates : ComponentCandidates hc D domains components) :
    ∃ out E, selectComponents components bank domains [] = some out ∧ DomainModels E out ∧
      (∀ x, E x ⊆ D x ∧ IsTerminalComponent (domainOp hc (D x : Set A)) {a | a.val ∈ E x}) ∧
      ∀ k, ∃ a ∈ rows k, ∀ j, a j ∈ E j.val := by
  classical
  let C₀ (x : V) : Set (D x) := ∅
  have h₀ : SupportedOn rows (chosenKeys ([] : DomainList V A)) C₀ := by
    intro k
    obtain ⟨a,ha⟩ := hne k
    exact ⟨a,ha,by simp [chosenKeys]⟩
  obtain ⟨out,C,hout,ho,hm,ht,hs⟩ := selectComponents_loop hc hw hcover hstable hrows hfull hpoly hb
    hcandidates domains (fun _ h => h) [] C₀ (by simp [ChosenModels]) (by simp [chosenKeys]) h₀
  have hall (x : V) : x ∈ chosenKeys out := by
    rw [ho]
    exact Finset.mem_union.mpr (Or.inl (mem_chosenKeys.mpr (hd.1 x)))
  let E (x : V) := ((D x).attach.filter fun a => a ∈ C x).image Subtype.val
  have he (x : V) (a : A) : a ∈ E x ↔ a ∈ Subtype.val '' C x := by simp [E]
  refine ⟨out,E,hout,⟨fun x => mem_chosenKeys.mp (hall x),?_⟩,fun x => ⟨?_,?_⟩,?_⟩
  · intro x l hl
    ext a
    exact List.mem_toFinset.trans ((hm x l hl a).trans (he x a).symm)
  · intro a ha
    obtain ⟨b,_,rfl⟩ := (he x a).mp ha
    exact b.property
  · have h : {a : D x | a.val ∈ E x} = C x := by
      ext a
      simp [he,Set.mem_image,Subtype.val_injective.eq_iff]
    exact h.symm ▸ ht x (hall x)
  · intro k
    obtain ⟨a,ha,h⟩ := hs k
    exact ⟨a,ha,fun j => (he j.val (a j)).mpr (h j (hall j.val))⟩

end NspFormalization.FiniteCSPPackedLists
