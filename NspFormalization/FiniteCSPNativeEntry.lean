import NspFormalization.FiniteCSPPackedRelabel
import NspFormalization.FiniteCSPRelationTable

namespace NspFormalization.FiniteCSPNativeEntry

open Cslib.Complexity Cslib.Encoding Cslib.Logic Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open FiniteCSPPackedLists FiniteCSPThreeMinimal

variable {A R : Type} [Fintype A] [DecidableEq A]

/-- Read the declared arities before exposing a raw graph bank to the solver. -/
def valid (arity : R → Nat) (F : CSP R Nat) : Bool :=
  F.all fun c => decide (c.scope.length = arity c.rel)

theorem valid_iff (arity : R → Nat) (F : CSP R Nat) :
    valid arity F = true ↔ CSP.WellFormed arity F := by
  simp [valid, CSP.WellFormed, List.all_eq_true]

private noncomputable def entry {V : Type} [DecidableEq V]
    (arity : R → Nat) (sem : R → List A → Bool) (r : R) (xs : List V) : Entry V A :=
  (xs, ((FiniteCSPRelationTable.table arity sem r).map (List.zip xs)).filter (fun row => agree row row))

/-- Use the actual numeric labels. Each accepted tuple is stored as a graph,
    and incompatible values at repeated positions are discarded. -/
noncomputable def pack (alphabet : List A) (arity : R → Nat) (sem : R → List A → Bool)
    (F : CSP R Nat) : State Nat A :=
  (F.distinctVars.map (fun x => (x, alphabet)), F.map (fun c => entry arity sem c.rel c.scope))

noncomputable def compile (alphabet : List A) (arity : R → Nat) (sem : R → List A → Bool)
    (F : CSP R Nat) : Option (State Nat A) :=
  if valid arity F then some (pack alphabet arity sem F) else none

section Runtime

variable [Finite R]
variable (eA : A ↪ List Bool) (eR : R ↪ List Bool)

omit [Fintype A] [DecidableEq A] in
theorem valid_time (arity : R → Nat) : ComputableInPolyTime (valid arity) (encCSP eR encNat) encBool := by
  let eC := encConstraint eR encNat
  let eF := encCSP eR encNat
  have ht : ComputableInPolyTime (fun c : Constraint R Nat => decide (c.scope.length = arity c.rel))
      eC encBool := decide_eq'
    (length_list' (encConstraint_scope_polyTime (id' (encIn := eC))))
    ((of_finite (encIn := eR) (encOut := encUnary) arity).comp
      (encConstraint_rel_polyTime (id' (encIn := eC))))
  exact allWithInput id' (ht.comp (snd eF eC))

private theorem entry_time (arity : R → Nat) (sem : R → List A → Bool) :
    ComputableInPolyTime (fun c : Constraint R Nat => entry arity sem c.rel c.scope)
      (encConstraint eR encNat) (encEntry encNat eA) := by
  let eC := encConstraint eR encNat
  let eL := encList eA
  let er := encRow encNat eA
  have hs := encConstraint_scope_polyTime (id' (encIn := eC))
  have ht := (of_finite (encIn := eR) (encOut := encList eL)
    (FiniteCSPRelationTable.table arity sem)).comp (encConstraint_rel_polyTime (id' (encIn := eC)))
  have hz : ComputableInPolyTime (fun c : Constraint R Nat =>
      (FiniteCSPRelationTable.table arity sem c.rel).map (List.zip c.scope)) eC (encList er) :=
    mapWithInput ht ((zip encNat eA).comp ((hs.comp (fst eC eL)).prod (snd eC eL)))
  exact hs.prod (filterWithInput hz ((agree_time encNat eA).comp
    ((snd eC er).prod (snd eC er))))

theorem pack_time (alphabet : List A) (arity : R → Nat) (sem : R → List A → Bool) :
    ComputableInPolyTime (pack alphabet arity sem) (encCSP eR encNat) (encState encNat eA) := by
  let eF := encCSP eR encNat
  let eC := encConstraint eR encNat
  have hd : ComputableInPolyTime (fun F : CSP R Nat => F.distinctVars.map (fun x => (x, alphabet)))
      eF (encDomainList encNat eA) :=
    mapWithInput (CSP.computableInPolyTime_distinctVars eR encNat) ((snd eF encNat).prod (const alphabet))
  exact hd.prod (mapWithInput id' ((entry_time eA eR arity sem).comp (snd eF eC)))

theorem compile_time (alphabet : List A) (arity : R → Nat) (sem : R → List A → Bool) :
    ComputableInPolyTime (compile alphabet arity sem) (encCSP eR encNat) (Turing.MultiTapeTM.encOption (encState encNat eA)) :=
  ComputableInPolyTime.ite (valid_time eR arity)
    ((optionSome _).comp (pack_time eA eR alphabet arity sem)) (const none)

end Runtime

section ExactEntry

variable {V : Type} [DecidableEq V]

private def points (vs : List V) : List vs.toFinset :=
  vs.attach.map fun x => ⟨x.val, List.mem_toFinset.mpr x.property⟩

private def expand (vs : List V) (a : Tuple A vs.toFinset) : List A := (points vs).map a

omit [Fintype A] [DecidableEq A] in
@[simp] private theorem expand_length (vs : List V) (a : Tuple A vs.toFinset) :
    (expand vs a).length = vs.length := by simp [expand, points]

omit [Fintype A] [DecidableEq A] in
private theorem get_expand (vs : List V) (a : Tuple A vs.toFinset) (i : Nat)
    (hi : i < vs.length) :
    (expand vs a)[i]'(by simpa using hi) = a ⟨vs[i], List.mem_toFinset.mpr (List.getElem_mem hi)⟩ := by
  simp [expand, points]

omit [Fintype A] [DecidableEq A] in
private theorem graph_expand (vs : List V) (a : Tuple A vs.toFinset) :
    RowModels a (vs.zip (expand vs a)) := by
  intro v b
  constructor
  · intro hm
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
    have hl : i < vs.length := by simpa [List.length_zip] using hi
    rw [List.getElem_zip, get_expand vs a i hl] at he
    have hv : vs[i] = v := congrArg Prod.fst he
    subst v
    exact ⟨List.mem_toFinset.mpr (List.getElem_mem hl), congrArg Prod.snd he⟩
  · rintro ⟨hv, rfl⟩
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
    have hz : i < (vs.zip (expand vs a)).length := by simpa [List.length_zip] using hi
    refine List.mem_iff_getElem.mpr ⟨i, hz, ?_⟩
    rw [List.getElem_zip, get_expand vs a i hi]
    exact Prod.ext he (congrArg a (Subtype.ext he))

omit [Fintype A] in
private theorem graph_to_tuple (vs : List V) (xs : List A) (hlen : xs.length = vs.length)
    (ha : agree (vs.zip xs) (vs.zip xs) = true) :
    ∃ a : Tuple A vs.toFinset, RowModels a (vs.zip xs) ∧ expand vs a = xs := by
  have hz : (vs.zip xs).length = vs.length := by simp [List.length_zip, hlen]
  have hfst {v : V} {b : A} (h : (v, b) ∈ vs.zip xs) : v ∈ vs.toFinset := by
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
    rw [List.getElem_zip] at he
    have hv : vs[i] = v := congrArg Prod.fst he
    exact List.mem_toFinset.mpr (hv ▸ List.getElem_mem (hz ▸ hi))
  have hevery (v : vs.toFinset) : ∃ b, (v.val, b) ∈ vs.zip xs := by
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp v.property)
    refine ⟨xs[i]'(hlen.symm ▸ hi), List.mem_iff_getElem.mpr ⟨i, hz.symm ▸ hi, ?_⟩⟩
    exact List.getElem_zip.trans (Prod.ext he rfl)
  choose a has using hevery
  have hm : RowModels a (vs.zip xs) := by
    intro v b
    constructor
    · intro h
      let v' : vs.toFinset := ⟨v, hfst h⟩
      have hn := (List.all_eq_true.mp ((List.all_eq_true.mp ha) (v', a v') (has v'))) (v, b) h
      exact ⟨v'.property, by simpa [compatible, v'] using hn⟩
    · rintro ⟨hv, rfl⟩
      exact has ⟨v, hv⟩
  refine ⟨a, hm, List.ext_get (by simp [hlen]) ?_⟩
  intro i hi hx
  have hv : i < vs.length := by simpa using hi
  have hr : (vs[i], xs[i]) ∈ vs.zip xs :=
    List.mem_iff_getElem.mpr ⟨i, hz.symm ▸ hv, List.getElem_zip⟩
  obtain ⟨_, he⟩ := (hm _ _).mp hr
  simpa only [List.get_eq_getElem, get_expand vs a i hv] using he

private noncomputable def tableRows (sem : R → List A → Bool) (r : R) (vs : List V) :
    Finset (Tuple A vs.toFinset) :=
  Finset.univ.filter (fun a => sem r (expand vs a) = true)

omit [DecidableEq A] in
private theorem mem_tableRows (sem : R → List A → Bool) (r : R) (vs : List V) (a : Tuple A vs.toFinset) :
    a ∈ tableRows sem r vs ↔ sem r (expand vs a) = true := by
  simp [tableRows]

private theorem entry_models (arity : R → Nat) (sem : R → List A → Bool) (r : R) (vs : List V)
    (hlen : vs.length = arity r) : TableModels (tableRows sem r vs) (entry arity sem r vs) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro a ha
    let row := vs.zip (expand vs a)
    have hm : RowModels a row := graph_expand vs a
    have ht : expand vs a ∈ FiniteCSPRelationTable.table arity sem r := by
      apply List.contains_iff_mem.mp
      exact (FiniteCSPRelationTable.accepts_iff arity sem r _).mpr
        ⟨(expand_length vs a).trans hlen, (mem_tableRows sem r vs a).mp ha⟩
    have he : Agrees a a := fun _ => rfl
    exact ⟨row, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, ht, rfl⟩, (agree_iff hm hm).mpr he⟩, hm⟩
  · intro row hrow
    obtain ⟨hr, hcons⟩ := List.mem_filter.mp hrow
    obtain ⟨xs, ht, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hxs, hp⟩ := (FiniteCSPRelationTable.accepts_iff arity sem r xs).mp (List.contains_iff_mem.mpr ht)
    obtain ⟨a, ha, he⟩ := graph_to_tuple vs xs (hxs.trans hlen.symm) hcons
    exact ⟨a, (mem_tableRows sem r vs a).mpr (he.symm ▸ hp), ha⟩

omit [DecidableEq A] in
private theorem tableRows_preserves {I : Type*} (op : (I → A) → A)
    (arity : R → Nat) (sem : R → List A → Bool) (r : R) (vs : List V)
    (hlen : vs.length = arity r) (hp : IsPolymorphism op (CSP.relation arity sem r)) :
    IsPolymorphism op (tableRows sem r vs : Set (Tuple A vs.toFinset)) := by
  have hpoints : (points vs).length = arity r := by simpa [points]
  let coord (i : Fin (arity r)) := (points vs).get (Fin.cast hpoints.symm i)
  have he : List.ofFn coord = points vs := by
    apply List.ext_get
    · simp [hpoints]
    · intro i hi hj
      simp [coord, List.get_eq_getElem, Fin.cast]
  have hex (a : Tuple A vs.toFinset) : expand vs a = List.ofFn (a ∘ coord) := by
    change (points vs).map a = _
    rw [← List.map_ofFn, he]
  intro a ha
  have hmem (j : I) : a j ∘ coord ∈ CSP.relation arity sem r := by
    change sem r (List.ofFn (a j ∘ coord)) = true
    rw [← hex]
    exact (mem_tableRows sem r vs _).mp (ha j)
  apply (mem_tableRows sem r vs _).mpr
  rw [hex]
  exact hp _ hmem

end ExactEntry

section LiveLabels

/-- Only variable labels that occur in the input are part of the finite model. -/
abbrev Live (F : CSP R Nat) := {x : Nat // x ∈ F.distinctVars}

instance (F : CSP R Nat) : Fintype (Live F) :=
  Fintype.ofFinset (p := {x | x ∈ F.distinctVars}) F.distinctVars.toFinset (fun _ => List.mem_toFinset)

def labels (F : CSP R Nat) : Live F ↪ Nat := ⟨Subtype.val, Subtype.val_injective⟩

private def liveScope (F : CSP R Nat) (k : Fin F.length) : List (Live F) :=
  (F.get k).scope.attach.map fun x =>
    ⟨x.val, CSP.mem_distinctVars.mpr (List.mem_flatMap.mpr ⟨_, List.get_mem _ _, x.property⟩)⟩

private theorem liveScope_labels (F : CSP R Nat) (k : Fin F.length) :
    (liveScope F k).map (labels F) = (F.get k).scope := by
  simp [liveScope, labels, List.map_map, Function.comp_def]

@[simp] private theorem liveScope_length (F : CSP R Nat) (k : Fin F.length) :
    (liveScope F k).length = (F.get k).scope.length := by simp [liveScope]

def scope (F : CSP R Nat) (k : Fin F.length) : Finset (Live F) := (liveScope F k).toFinset

noncomputable def rows (sem : R → List A → Bool) (F : CSP R Nat) : Tables A (scope F) :=
  fun k => tableRows sem (F.get k).rel (liveScope F k)

/-- Typed implementation used to reason about the same raw numerical state. -/
noncomputable def packedLive (alphabet : List A) (arity : R → Nat) (sem : R → List A → Bool)
    (F : CSP R Nat) : State (Live F) A :=
  (F.distinctVars.attach.map (fun x => (x, alphabet)),
    List.ofFn fun k => entry arity sem (F.get k).rel (liveScope F k))

omit [Fintype A] in
private theorem relabel_row_agree {V W : Type} [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) (rows : Row V A) :
    agree (rows.map (Prod.map f id)) (rows.map (Prod.map f id)) = agree rows rows := by
  simp only [agree, List.all_map, Function.comp_def]
  apply congrArg (List.all rows)
  funext x
  apply congrArg (List.all rows)
  funext y
  simp [compatible]

private theorem relabel_entry {V W : Type} [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) (arity : R → Nat) (sem : R → List A → Bool) (r : R) (vs : List V) :
    relabelEntry f (entry arity sem r vs) = entry arity sem r (vs.map f) := by
  simp only [relabelEntry, entry, Prod.mk.injEq, true_and]
  rw [show List.zip (vs.map f) = List.map (Prod.map f id) ∘ List.zip vs from
    funext fun xs => List.zip_map_left]
  rw [← List.map_map]
  simp only [List.filter_map, List.map_map]
  apply congrArg (List.map (List.map (Prod.map f id) ∘ List.zip vs))
  apply List.filter_congr
  intro xs _
  exact (relabel_row_agree f (vs.zip xs)).symm

theorem relabel_packedLive (alphabet : List A) (arity : R → Nat) (sem : R → List A → Bool)
    (F : CSP R Nat) : relabelState (labels F) (packedLive alphabet arity sem F) = pack alphabet arity sem F := by
  simp only [relabelState, packedLive, pack, Prod.mk.injEq]
  constructor
  · simp [List.map_map, Function.comp_def, labels]
  · rw [List.map_ofFn]
    calc
      _ = List.ofFn (fun k : Fin F.length => entry arity sem (F.get k).rel (F.get k).scope) := by
        apply congrArg List.ofFn
        funext k
        simp only [Function.comp_apply, relabel_entry, liveScope_labels]
      _ = F.map (fun c => entry arity sem c.rel c.scope) := by
        change List.ofFn ((fun c => entry arity sem c.rel c.scope) ∘ F.get) = _
        rw [← List.map_ofFn, List.ofFn_get]

theorem packedLive_domains (alphabet : List A) (hA : ∀ a, a ∈ alphabet)
    (arity : R → Nat) (sem : R → List A → Bool) (F : CSP R Nat) :
    DomainModels (fun _ : Live F => (Finset.univ : Finset A)) (packedLive alphabet arity sem F).1 := by
  constructor
  · intro x
    exact ⟨alphabet, List.mem_map.mpr ⟨x, List.mem_attach _ _, rfl⟩⟩
  · intro x l hl
    obtain ⟨_, _, he⟩ := List.mem_map.mp hl
    have hl' : l = alphabet := (congrArg Prod.snd he).symm
    subst l
    ext a
    simp [hA a]

theorem packedLive_rows (alphabet : List A) (arity : R → Nat) (sem : R → List A → Bool)
    (F : CSP R Nat) (hf : CSP.WellFormed arity F) :
    BankModels (rows sem F) (packedLive alphabet arity sem F).2 := by
  have hm (k : Fin F.length) : TableModels (rows sem F k) (entry arity sem (F.get k).rel (liveScope F k)) :=
    entry_models arity sem _ _ ((liveScope_length F k).trans (hf _ (List.get_mem _ _)))
  constructor
  · intro k
    exact ⟨_, List.mem_ofFn.mpr ⟨k, rfl⟩, hm k⟩
  · intro e he
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp he
    exact ⟨k, hm k⟩

omit [Fintype A] [DecidableEq A] in
private theorem expand_assignment (F : CSP R Nat) (k : Fin F.length) (a : Nat → A) :
    expand (liveScope F k) (fun x : scope F k => a (labels F x.val)) = (F.get k).scope.map a := by
  change ((points (liveScope F k)).map (fun x => a (labels F x.val))) = _
  simp only [points, List.map_map, Function.comp_def]
  calc
    _ = (liveScope F k).map (fun x => a (labels F x)) := List.attach_map_val
    _ = (F.get k).scope.map a := by
      change (liveScope F k).map (a ∘ labels F) = _
      rw [← List.map_map, liveScope_labels F k]

omit [DecidableEq A] in
theorem eval_solution_iff (sem : R → List A → Bool) (F : CSP R Nat) (a : Nat → A) :
    CSP.eval sem a F = true ↔ Solution (rows sem F) (a ∘ labels F) := by
  simp only [CSP.eval, List.all_eq_true]
  constructor
  · intro h k
    exact (mem_tableRows sem _ _ _).mpr ((expand_assignment F k a).symm ▸ h _ (List.get_mem _ _))
  · intro h c hc
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hc
    change sem (F.get k).rel ((F.get k).scope.map a) = true
    exact (expand_assignment F k a) ▸ (mem_tableRows sem _ _ _).mp (h k)

omit [DecidableEq A] in
/-- Outside the live variable set the native assignment may be filled arbitrarily. -/
theorem exact_sat_iff [Inhabited A] (arity : R → Nat) (sem : R → List A → Bool) (F : CSP R Nat) :
    F ∈ ExactCSPSAT A arity sem ↔ valid arity F = true ∧ ∃ a : Live F → A, Solution (rows sem F) a := by
  constructor
  · rintro ⟨hf, a, ha⟩
    exact ⟨(valid_iff arity F).mpr hf, a ∘ labels F, (eval_solution_iff sem F a).mp ha⟩
  · rintro ⟨hf, a, ha⟩
    let b := Function.extend (labels F) a (fun _ => default)
    have hb : b ∘ labels F = a := funext fun v => (labels F).injective.extend_apply a (fun _ => default) v
    exact ⟨(valid_iff arity F).mp hf, b, (eval_solution_iff sem F b).mpr (hb.symm ▸ ha)⟩

omit [DecidableEq A] in
theorem rows_preserve_polymorphism {I : Type*} {op : (I → A) → A} (arity : R → Nat)
    (sem : R → List A → Bool) (F : CSP R Nat) (hF : CSP.WellFormed arity F)
    (hop : CSP.HasPolymorphism arity sem op) (k : Fin F.length) :
    IsPolymorphism op (rows sem F k : Set (Tuple A (scope F k))) :=
  tableRows_preserves op arity sem _ _ ((liveScope_length F k).trans (hF _ (List.get_mem _ _))) (hop _)

/-- Each packed scope retains its input length, even when it repeats variables. -/
theorem pack_scope_length_le (alphabet : List A) (arity : R → Nat)
    (sem : R → List A → Bool) (F : CSP R Nat) (hf : CSP.WellFormed arity F)
    (bound : Nat) (hbound : ∀ r, arity r ≤ bound) (e : Entry Nat A) (he : e ∈ (pack alphabet arity sem F).2) :
    e.1.length ≤ bound := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
  exact (hf c hc).trans_le (hbound c.rel)

end LiveLabels

end NspFormalization.FiniteCSPNativeEntry
