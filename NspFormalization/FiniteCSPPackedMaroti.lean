import NspFormalization.FiniteCSPMarotiCompile
import NspFormalization.FiniteCSPPackedListsRestrict

namespace NspFormalization.FiniteCSPPackedMaroti

open Cslib.Logic FiniteCSPThreeMinimal FiniteCSPRetraction FiniteCSPPackedLists
open FiniteCSPMarotiRows FiniteCSPMarotiCompile

universe u v w i
variable {A : Type u} {V : Type v} {K : Type w} {scope : K → Finset V}
variable (f : A → A → A)

/-- The expanded variables retain the original value alongside the variable name. -/
abbrev Label (V : Type v) (A : Type u) := V × A

/-- Translate a source row by the anchor in its original variable positions. -/
def translatedRow [DecidableEq V] (anchor row : Row V A) : Row (Label V A) A :=
  anchor.flatMap fun p =>
    (row.filter fun q => decide (q.1 = p.1)).map fun q => (p, f p.2 q.2)

def anchoredScope [DecidableEq V] (xs : List V) (anchor : Row V A) : List (Label V A) :=
  xs.filterMap fun x => anchor.find? fun p => decide (p.1 = x)

def rowEntry [DecidableEq V] (entry : Entry V A) (anchor : Row V A) : Entry (Label V A) A :=
  (anchoredScope entry.1 anchor,entry.2.map (translatedRow f anchor))

def rowEntries [DecidableEq V] [DecidableEq A] (domains : DomainList V A) (bank : Bank V A) :
    Bank (Label V A) A :=
  bank.flatMap fun e => (e.2.filter fun r => r.all (allows domains)).map (rowEntry f e)

def expandedDomainList (domains : DomainList V A) : DomainList (Label V A) A :=
  domains.flatMap fun p => p.2.map fun b => ((p.1,b),p.2.map (f b))

def pinEntries [DecidableEq V] (domains : DomainList V A) (pin : Label V A) : Bank (Label V A) A :=
  (domains.filter fun p => decide (p.1 = pin.1)).flatMap fun p =>
    p.2.map fun b => unaryEntry ((p.1,b),[f b pin.2])

/-- The row tests and unary pins of the auxiliary instance. Its expanded domains are explicit. -/
def pinnedBank [DecidableEq V] [DecidableEq A] (domains : DomainList V A) (bank : Bank V A)
    (pin : Label V A) : Bank (Label V A) A :=
  rowEntries f domains bank ++ pinEntries f domains pin

variable [DecidableEq A] [DecidableEq V]

/-- Erase the membership proof from the finite expanded variable type. -/
def label (D : V → Finset A) : Expanded D ↪ Label V A where
  toFun z := (z.1,z.2.val)
  inj' := by
    rintro ⟨x,b⟩ ⟨y,c⟩ h
    have he : x = y := congrArg Prod.fst h
    subst y
    have he' : b = c := Subtype.ext (congrArg Prod.snd h)
    subst c
    rfl

omit [DecidableEq V] in
theorem label_mem_expandedDomainList {D : V → Finset A} {domains : DomainList V A}
    (hd : DomainModels D domains) (z : Expanded D) :
    ∃ l, (label D z,l) ∈ expandedDomainList f domains := by
  obtain ⟨l,hl⟩ := hd.1 z.1
  have hb : z.2.val ∈ l := by
    apply List.mem_toFinset.mp
    rw [hd.2 z.1 l hl]
    exact z.2.property
  exact ⟨_,List.mem_flatMap.mpr ⟨_,hl,List.mem_map.mpr ⟨z.2.val,hb,rfl⟩⟩⟩

omit [DecidableEq V] in
/-- Every stored expanded domain has a legal label and represents its precise image domain. -/
theorem expandedDomainList_entry {D : V → Finset A} {domains : DomainList V A}
    (hd : DomainModels D domains) {p : Label V A} {l : List A}
    (hl : (p,l) ∈ expandedDomainList f domains) :
    ∃ z : Expanded D, label D z = p ∧ l.toFinset = expandedDomains f D z := by
  obtain ⟨⟨x,s⟩,hs,hm⟩ := List.mem_flatMap.mp hl
  obtain ⟨b,hb,hp⟩ := List.mem_map.mp hm
  obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp hp
  let z : Expanded D := ⟨x,⟨b,hd.2 x s hs ▸ List.mem_toFinset.mpr hb⟩⟩
  refine ⟨z,rfl,?_⟩
  ext c
  simp only [List.mem_toFinset,List.mem_map,expandedDomains,Finset.mem_image]
  exact exists_congr fun a => and_congr_left' ((List.mem_toFinset (a := a)).symm.trans
    (show a ∈ s.toFinset ↔ a ∈ D x from by rw [hd.2 x s hs]))

omit [DecidableEq A] [DecidableEq V] in
private def nameCoordinate (D : V → Finset A) (s : Finset (Expanded D)) : s → s.map (label D) :=
  fun z => ⟨label D z.val,Finset.mem_map.mpr ⟨z.val,z.property,rfl⟩⟩

omit [DecidableEq A] [DecidableEq V] in
private noncomputable def nameEquiv (D : V → Finset A) (s : Finset (Expanded D)) :
    s ≃ s.map (label D) :=
  Equiv.ofBijective (nameCoordinate D s) ⟨fun _ _ h => Subtype.ext
    ((label D).injective (congrArg Subtype.val h)),fun z => by
      obtain ⟨x,hx,hEq⟩ := Finset.mem_map.mp z.property
      exact ⟨⟨x,hx⟩,Subtype.ext hEq⟩⟩

omit [DecidableEq A] [DecidableEq V] in
def namedScope (D : V → Finset A) (rows : Tables A scope) (x : V)
    (key : Key D rows x) : Finset (Label V A) := (pinnedScope D rows x key).map (label D)

private noncomputable def namedTuple (D : V → Finset A) {s : Finset (Expanded D)} (a : Tuple A s) :
    Tuple A (s.map (label D)) := fun z => a ((nameEquiv D s).symm z)

/-- The abstract pinned tables with the finite typed variable names replaced by their raw labels. -/
noncomputable def namedTables (D : V → Finset A) (rows : Tables A scope) (x : V) (d : D x) :
    Tables A (namedScope D rows x) := fun key => (pinnedTables D rows f x d key).image (namedTuple D)

omit [DecidableEq A] [DecidableEq V] in
private theorem namedTuple_graph {D : V → Finset A} {s : Finset (Expanded D)} (a : Tuple A s)
    (z : Label V A) (c : A) :
    (∃ h : z ∈ s.map (label D), namedTuple D a ⟨z,h⟩ = c) ↔
      ∃ q : s, label D q.val = z ∧ a q = c := by
  constructor
  · rintro ⟨hz,hval⟩
    let q := (nameEquiv D s).symm ⟨z,hz⟩
    exact ⟨q,congrArg Subtype.val ((nameEquiv D s).apply_symm_apply ⟨z,hz⟩),hval⟩
  · rintro ⟨q,rfl,hq⟩
    refine ⟨(nameCoordinate D s q).property,?_⟩
    change a ((nameEquiv D s).symm (nameEquiv D s q)) = c
    rwa [Equiv.symm_apply_apply]

private theorem all_allows_iff {D : V → Finset A} {domains : DomainList V A}
    (hd : DomainModels D domains) {s : Finset V} {a : Tuple A s} {r : Row V A}
    (hr : RowModels a r) : r.all (allows domains) = true ↔ ∀ x : s, a x ∈ D x.val := by
  rw [List.all_eq_true]
  constructor
  · intro ha x
    exact (allows_iff hd x.val (a x)).mp (ha _ ((hr x.val (a x)).mpr ⟨x.property,rfl⟩))
  · rintro ha ⟨x,b⟩ hb
    obtain ⟨hx,rfl⟩ := (hr x b).mp hb
    exact (allows_iff hd x _).mpr (ha ⟨x,hx⟩)

omit [DecidableEq A] in
private theorem translatedRow_graph {s : Finset V} {a b : Tuple A s} {r q : Row V A}
    (hr : RowModels a r) (hq : RowModels b q) (x : V) (c d : A) :
    ((x,c),d) ∈ translatedRow f r q ↔ ∃ hx : x ∈ s, a ⟨x,hx⟩ = c ∧ f c (b ⟨x,hx⟩) = d := by
  constructor
  · intro h
    obtain ⟨⟨y,e⟩,hr',h⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨z,g⟩,hq',he⟩ := List.mem_map.mp h
    obtain ⟨hq'',hzy⟩ := List.mem_filter.mp hq'
    have hzy' : z = y := of_decide_eq_true hzy
    subst z
    obtain ⟨he₁,he₂⟩ := Prod.ext_iff.mp he
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp he₁
    obtain ⟨hx,ha⟩ := (hr y e).mp hr'
    obtain ⟨_,hb⟩ := (hq y g).mp hq''
    exact ⟨hx,ha,(congrArg (f e) hb).trans he₂⟩
  · rintro ⟨hx,ha,hb⟩
    refine List.mem_flatMap.mpr ⟨(x,c),(hr x c).mpr ⟨hx,ha⟩,?_⟩
    exact List.mem_map.mpr ⟨(x,b ⟨x,hx⟩),List.mem_filter.mpr ⟨(hq x _).mpr ⟨hx,rfl⟩,by simp⟩,
      Prod.ext rfl hb⟩

omit [DecidableEq V] in
private theorem namedRowScope_iff {rows : Tables A scope} {D : V → Finset A}
    (x : V) (key : RowKey D rows) (y : V) (b : A) :
    (y,b) ∈ namedScope D rows x (.inl key) ↔ ∃ h : y ∈ scope key.1, key.2.val ⟨y,h⟩ = b := by
  constructor
  · intro h
    obtain ⟨q,hq,hlabel⟩ := Finset.mem_map.mp h
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hq
    have he : (j.val,key.2.val j) = (y,b) := (congrArg (label D) hj).trans hlabel
    obtain ⟨hy,hb⟩ := Prod.ext_iff.mp he
    change j.val = y at hy
    subst y
    exact ⟨j.property,hb⟩
  · rintro ⟨hy,hb⟩
    let j : scope key.1 := ⟨y,hy⟩
    exact Finset.mem_map.mpr ⟨rowEmbedding D rows key j,Finset.mem_map.mpr ⟨j,Finset.mem_attach _ _,rfl⟩,
      Prod.ext rfl hb⟩

private def sourceCoordinate {D : V → Finset A} {rows : Tables A scope} (key : RowKey D rows)
    (q : rowScope D rows key) : scope key.1 :=
  ⟨q.val.1,by
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp q.property
    exact congrArg Sigma.fst hj ▸ j.property⟩

private theorem translatedRow_models {D : V → Finset A} {rows : Tables A scope} (key : RowKey D rows)
    {a : Tuple A (scope key.1)} {r q : Row V A} (hr : RowModels key.2.val r) (hq : RowModels a q) :
    RowModels (namedTuple D (fun z : rowScope D rows key =>
      f (key.2.val (sourceCoordinate key z)) (a (sourceCoordinate key z)))) (translatedRow f r q) := by
  rintro ⟨x,b⟩ c
  rw [translatedRow_graph f hr hq,namedTuple_graph]
  constructor
  · rintro ⟨hx,hb,hc⟩
    let j : scope key.1 := ⟨x,hx⟩
    let z : rowScope D rows key :=
      ⟨rowEmbedding D rows key j,Finset.mem_map.mpr ⟨j,Finset.mem_attach _ _,rfl⟩⟩
    refine ⟨z,Prod.ext rfl hb,?_⟩
    change f (key.2.val j) (a j) = c
    rw [hb]
    exact hc
  · rintro ⟨z,hz,hc⟩
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp z.property
    have he : (j.val,key.2.val j) = (x,b) := (congrArg (label D) hj).trans hz
    obtain ⟨hvar,hb⟩ := Prod.ext_iff.mp he
    change j.val = x at hvar
    change key.2.val j = b at hb
    subst x
    have hz' : sourceCoordinate key z = j := Subtype.ext (congrArg Sigma.fst hj).symm
    rw [hz',hb] at hc
    exact ⟨j.property,hb,hc⟩

omit [DecidableEq A] in
private theorem mem_anchoredScope_iff {s : Finset V} {xs : List V} (hs : xs.toFinset = s)
    {a : Tuple A s} {r : Row V A} (hr : RowModels a r) {p : Label V A} :
    p ∈ anchoredScope xs r ↔ p ∈ r := by
  rw [anchoredScope,List.mem_filterMap]
  constructor
  · rintro ⟨_,_,h⟩
    exact List.mem_of_find?_eq_some h
  · rcases p with ⟨x,b⟩
    intro hp
    obtain ⟨hx,hb⟩ := (hr x b).mp hp
    refine ⟨x,List.mem_toFinset.mp (hs.symm ▸ hx),?_⟩
    cases hfind : r.find? (fun p => decide (p.1 = x)) with
    | none => exact ((List.find?_eq_none.mp hfind) (x,b) hp (by simp)).elim
    | some q =>
      obtain ⟨y,c⟩ := q
      have htest := List.find?_some (p := fun p : Label V A => decide (p.1 = x)) (a := (y,c)) hfind
      have hy : y = x := of_decide_eq_true htest
      subst y
      obtain ⟨_,hc⟩ := (hr x c).mp (List.mem_of_find?_eq_some hfind)
      exact congrArg (fun a => some (x,a)) (hc.symm.trans hb)

private theorem rowEntry_models {D : V → Finset A} {rows : Tables A scope} (x : V) (d : D x)
    (key : RowKey D rows) {r : Row V A} {e : Entry V A} (hr : RowModels key.2.val r)
    (he : TableModels (rows key.1) e) :
    TableModels (namedTables f D rows x d (.inl key)) (rowEntry f e r) := by
  refine ⟨?_,?_,?_⟩
  · ext p
    rcases p with ⟨y,b⟩
    exact List.mem_toFinset.trans ((mem_anchoredScope_iff he.1 hr).trans
      ((hr y b).trans (namedRowScope_iff x key y b).symm))
  · intro t ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨q,hq,hmodel⟩ := he.2.1 c hc
    exact ⟨translatedRow f r q,List.mem_map.mpr ⟨q,hq,rfl⟩,translatedRow_models f key hr hmodel⟩
  · intro t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    obtain ⟨c,hc,hmodel⟩ := he.2.2 q hq
    exact ⟨_,Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨c,hc,rfl⟩,rfl⟩,rfl⟩,
      translatedRow_models f key hr hmodel⟩

private theorem pinEntry_models {D : V → Finset A} {rows : Tables A scope} (x : V) (d b : D x) :
    TableModels (namedTables f D rows x d (.inr b)) (unaryEntry ((x,b.val),[f b.val d.val])) := by
  have hs : namedScope D rows x (.inr b) = {(x,b.val)} := by
    change (pinScope D x b).map (label D) = _
    rw [pinScope,Finset.map_singleton]
    rfl
  have hv : namedTables f D rows x d (.inr b) = {fun _ => f b.val d.val} := by
    simp only [namedTables,pinnedTables]
    rfl
  have hm : RowModels (fun _ : namedScope D rows x (.inr b) => f b.val d.val) [((x,b.val),f b.val d.val)] := by
    intro p c
    simp [hs,and_comm,eq_comm]
  refine ⟨by simpa [unaryEntry] using hs.symm,?_,?_⟩
  · intro a ha
    rw [hv,Finset.mem_singleton] at ha
    subst a
    exact ⟨_,by simp [unaryEntry],hm⟩
  · intro r hr
    have he : r = [((x,b.val),f b.val d.val)] := by simpa [unaryEntry] using hr
    subst r
    exact ⟨_,by simp [hv],hm⟩

/-- Materialized row tests and pins model the named versions of the abstract tables. -/
theorem pinnedBank_refines {D : V → Finset A} {domains : DomainList V A}
    {rows : Tables A scope} {bank : Bank V A} (hd : DomainModels D domains) (hb : BankModels rows bank)
    (x : V) (d : D x) : BankModels (namedTables f D rows x d) (pinnedBank f domains bank (x,d.val)) := by
  constructor
  · rintro (key | b)
    · obtain ⟨e,he,ht⟩ := hb.1 key.1
      obtain ⟨ha,hdom⟩ := Finset.mem_filter.mp key.2.property
      obtain ⟨r,hr,hm⟩ := ht.2.1 key.2.val ha
      have hgood := (all_allows_iff hd hm).mpr hdom
      refine ⟨rowEntry f e r,List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨e,he,?_⟩)),
        rowEntry_models f x d key hm ht⟩
      exact List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,hgood⟩,rfl⟩
    · obtain ⟨l,hl⟩ := hd.1 x
      have hbl : b.val ∈ l := by
        apply List.mem_toFinset.mp
        rw [hd.2 x l hl]
        exact b.property
      refine ⟨_,List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨(x,l),?_,?_⟩)),pinEntry_models f x d b⟩
      · exact List.mem_filter.mpr ⟨hl,by simp⟩
      · exact List.mem_map.mpr ⟨b.val,hbl,rfl⟩
  · intro e he
    rcases List.mem_append.mp he with h | h
    · obtain ⟨src,hsrc,h⟩ := List.mem_flatMap.mp h
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      obtain ⟨hr,hgood⟩ := List.mem_filter.mp hr
      obtain ⟨k,ht⟩ := hb.2 src hsrc
      obtain ⟨a,ha,hm⟩ := ht.2.2 r hr
      let key : RowKey D rows := ⟨k,⟨a,Finset.mem_filter.mpr ⟨ha,(all_allows_iff hd hm).mp hgood⟩⟩⟩
      exact ⟨.inl key,rowEntry_models f x d key hm ht⟩
    · obtain ⟨⟨y,l⟩,hl,h⟩ := List.mem_flatMap.mp h
      obtain ⟨hl,hy⟩ := List.mem_filter.mp hl
      have hEq : y = x := of_decide_eq_true hy
      subst y
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
      let b : D x := ⟨c,hd.2 x l hl ▸ List.mem_toFinset.mpr hc⟩
      exact ⟨.inr b,pinEntry_models f x d b⟩

/-- Legal labels use the image domain and the unused labels have a singleton domain. -/
def paddedDomain (fallback : A) (D : V → Finset A) (p : Label V A) : Finset A :=
  if p.2 ∈ D p.1 then (D p.1).image (f p.2) else {fallback}

def paddedDomainList (alphabet : List A) (fallback : A) (domains : DomainList V A) : DomainList (Label V A) A :=
  domains.flatMap fun p => alphabet.map fun b => ((p.1,b),
    if b ∈ p.2 then p.2.map (f b) else [fallback])

omit [DecidableEq V] in
theorem paddedDomainList_models (alphabet : List A) (hA : ∀ a, a ∈ alphabet) (fallback : A)
    {D : V → Finset A} {domains : DomainList V A} (hd : DomainModels D domains) :
    DomainModels (paddedDomain f fallback D) (paddedDomainList f alphabet fallback domains) := by
  constructor
  · rintro ⟨x,b⟩
    obtain ⟨l,hl⟩ := hd.1 x
    exact ⟨_,List.mem_flatMap.mpr ⟨(x,l),hl,List.mem_map.mpr ⟨b,hA b,rfl⟩⟩⟩
  · rintro ⟨x,b⟩ l hl
    obtain ⟨⟨y,s⟩,hs,hm⟩ := List.mem_flatMap.mp hl
    obtain ⟨c,_,he⟩ := List.mem_map.mp hm
    obtain ⟨hp,hl⟩ := Prod.ext_iff.mp he
    have hy : y = x := congrArg Prod.fst hp
    have hc : c = b := congrArg Prod.snd hp
    subst y c
    change (if b ∈ s then s.map (f b) else [fallback]) = l at hl
    subst l
    have hdom := hd.2 x s hs
    by_cases hbs : b ∈ s
    · have hbd := hdom ▸ List.mem_toFinset.mpr hbs
      simp only [paddedDomain,hbs,hbd,ite_true]
      ext a
      simp only [List.mem_toFinset,List.mem_map,Finset.mem_image]
      exact exists_congr fun t => and_congr_left' ((List.mem_toFinset (a := t)).symm.trans
        (show t ∈ s.toFinset ↔ t ∈ D x from by rw [hdom]))
    · have hbd : b ∉ D x := fun hb => hbs (List.mem_toFinset.mp (hdom.symm ▸ hb))
      simp [paddedDomain,hbs,hbd]

/-- The length of an auxiliary scope is bounded by the source scope, or one for a pin. -/
theorem pinnedBank_arity_le (domains : DomainList V A) (bank : Bank V A) (pin : Label V A) (n : Nat)
    (h : ∀ e ∈ bank, e.1.length ≤ n) : ∀ e ∈ pinnedBank f domains bank pin, e.1.length ≤ max 1 n := by
  intro e he
  rcases List.mem_append.mp he with hm | hm
  · obtain ⟨src,hsrc,hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hm
    exact (List.length_filterMap_le _ _).trans ((h src hsrc).trans (le_max_right _ _))
  · obtain ⟨p,_,hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hm
    exact le_max_left 1 n

omit [DecidableEq V] in
@[simp] theorem paddedDomain_label (fallback : A) (D : V → Finset A) (z : Expanded D) :
    paddedDomain f fallback D (label D z) = expandedDomains f D z := by
  change (if z.2.val ∈ D z.1 then (D z.1).image (f z.2.val) else {fallback}) = _
  simp [z.2.property,expandedDomains]

omit [DecidableEq V] in
theorem namedTables_solution_iff (D : V → Finset A) (rows : Tables A scope) (x : V) (d : D x)
    (g : Label V A → A) : Solution (namedTables f D rows x d) g ↔
      Solution (pinnedTables D rows f x d) (g ∘ label D) := by
  constructor
  · intro h k
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp (h k)
    change (fun z : pinnedScope D rows x k => g (label D z.val)) ∈ pinnedTables D rows f x d k
    suffices hEq : a = fun z : pinnedScope D rows x k => g (label D z.val) by rwa [← hEq]
    funext z
    have hv := congrFun he (nameCoordinate D _ z)
    change a ((nameEquiv D _).symm (nameEquiv D _ z)) = g (label D z.val) at hv
    simpa only [Equiv.symm_apply_apply] using hv
  · intro h k
    refine Finset.mem_image.mpr ⟨_,h k,?_⟩
    funext z
    exact congrArg (fun q : namedScope D rows x k => g q.val) ((nameEquiv D _).apply_symm_apply z)

omit [DecidableEq V] in
theorem namedTables_preserves {I : Type i} {op : (I → A) → A} (D : V → Finset A)
    (rows : Tables A scope) (x : V) (d : D x) (key : Key D rows x)
    (hp : IsPolymorphism op (pinnedTables D rows f x d key : Set (Tuple A (pinnedScope D rows x key)))) :
    IsPolymorphism op (namedTables f D rows x d key : Set (Tuple A (namedScope D rows x key))) := by
  classical
  intro ts ht
  choose a ha he using fun j => Finset.mem_image.mp (ht j)
  refine Finset.mem_image.mpr ⟨fun z => op (fun j => a j z),hp a ha,?_⟩
  funext z
  exact congrArg op (funext fun j => congrFun (he j) z)

omit [DecidableEq V] in
/-- Restricting a padded assignment to legal labels gives the exact typed test. -/
theorem padded_solution_iff (fallback : A) (D : V → Finset A) (rows : Tables A scope) (x : V) (d : D x)
    (g : Label V A → A) : DomainSolution (paddedDomain f fallback D) (namedTables f D rows x d) g ↔
      (DomainSolution (expandedDomains f D) (pinnedTables D rows f x d) (g ∘ label D) ∧
        ∀ p : Label V A, p.2 ∉ D p.1 → g p = fallback) := by
  constructor
  · rintro ⟨ht,hd⟩
    refine ⟨⟨(namedTables_solution_iff f D rows x d g).mp ht,fun z => ?_⟩,fun p hp => ?_⟩
    · simpa only [paddedDomain_label,Function.comp_apply] using hd (label D z)
    · simpa [paddedDomain,hp] using hd p
  · rintro ⟨⟨ht,hd⟩,hf⟩
    refine ⟨(namedTables_solution_iff f D rows x d g).mpr ht,?_⟩
    intro p
    by_cases hp : p.2 ∈ D p.1
    · have hval := hd ⟨p.1,⟨p.2,hp⟩⟩
      change g p ∈ (D p.1).image (f p.2) at hval
      simpa [paddedDomain,hp] using hval
    · simp [paddedDomain,hp,hf p hp]

def padAssignment (fallback : A) (D : V → Finset A) (g : Expanded D → A) (p : Label V A) : A :=
  if h : p.2 ∈ D p.1 then g ⟨p.1,⟨p.2,h⟩⟩ else fallback

omit [DecidableEq V] in
/-- The padding neither adds nor removes solutions of the original typed pinned test. -/
theorem padded_sat_iff (fallback : A) (D : V → Finset A) (rows : Tables A scope) (x : V) (d : D x) :
    (∃ g, DomainSolution (paddedDomain f fallback D) (namedTables f D rows x d) g) ↔
      ∃ g, AuxiliarySolution f D rows g ∧ Pinned f D g x d := by
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨_,(pinnedTables_solution_iff D rows f x d _).mp
      ((padded_solution_iff f fallback D rows x d g).mp hg).1⟩
  · rintro ⟨g,hg⟩
    let g' := padAssignment fallback D g
    have he : g' ∘ label D = g := by
      funext z
      obtain ⟨v,b⟩ := z
      change (if h : b.val ∈ D v then g ⟨v,⟨b.val,h⟩⟩ else fallback) = g ⟨v,b⟩
      simp [b.property]
    refine ⟨g',(padded_solution_iff f fallback D rows x d g').mpr ⟨?_,fun p hp => ?_⟩⟩
    · rw [he]
      exact (pinnedTables_solution_iff D rows f x d g).mpr hg
    · simp [g',padAssignment,hp]

end NspFormalization.FiniteCSPPackedMaroti
