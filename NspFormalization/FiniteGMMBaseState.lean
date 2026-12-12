import NspFormalization.FiniteGMMBasePacked
import NspFormalization.FiniteCSPPackedListsRestrict
import NspFormalization.FiniteCSPPackedRelabel

namespace NspFormalization.FiniteGMMBaseState

open Cslib.Complexity Cslib.Encoding Cslib.Logic Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open FiniteCSPPackedLists FiniteCSPThreeMinimal FiniteCSPRetraction FiniteCSPConsistentDomains
open FiniteGMMBaseTables
open FiniteTermTheorem (Term)
open StandardLeafTable (indexed WNU3)

variable {A V : Type} [Fintype A] [Inhabited A] [DecidableEq A] [DecidableEq V]
variable {w : A → A → A → A} {bound : Nat}

private def reject : Symbol w bound :=
  ⟨⟨⟨0, Nat.zero_lt_succ _⟩, ∅⟩, fun a ha => (Finset.notMem_empty (a 0) (ha 0)).elim⟩

/-- Use the positions in the supplied domain list as numerical labels, as in
    dense CSP relabelling. The source bank and unary domains share this map. -/
def denseBank (vars : List V) (bank : Bank V A) : Bank Nat A :=
  bank.map (relabelEntry (fun v => vars.idxOf v))

def baseBank (s : State V A) : Bank Nat A :=
  denseBank (s.1.map Prod.fst) (attachDomains s.1 (restrictBank s.1 s.2))

section Runtime

variable (eA : A ↪ List Bool) (eV : V ↪ List Bool)

omit [Fintype A] [Inhabited A] [DecidableEq A] in
theorem denseBank_time : ComputableInPolyTime (fun p : List V × Bank V A => denseBank p.1 p.2)
    (encProd (encList eV) (encBank eV eA)) (encBank encNat eA) := by
  let evs := encList eV
  let eb := encBank eV eA
  let ep := encProd evs (encEntry eV eA)
  let er := encRow eV eA
  let er' := encRow encNat eA
  let ec := encProd eV eA
  have hentry : ComputableInPolyTime (fun p : List V × Entry V A => relabelEntry (fun x => p.1.idxOf x) p.2)
      ep (encEntry encNat eA) := by
    have hs : ComputableInPolyTime (fun p : List V × Entry V A => p.2.1.map (fun x => p.1.idxOf x))
        ep (encList encNat) := by
      apply mapWithInput (snd evs (encEntry eV eA)).fst'
      exact unary_to_binary.comp (idxOfWithInput (fst ep eV).fst' (snd ep eV))
    have hr : ComputableInPolyTime (fun p : (List V × Entry V A) × Row V A =>
        p.2.map (Prod.map (fun x => p.1.1.idxOf x) id)) (encProd ep er) er' := by
      apply mapWithInput (snd ep er)
      let e := encProd ep er
      exact (unary_to_binary.comp (idxOfWithInput (fst e ec).fst'.fst' (snd e ec).fst')).prod (snd e ec).snd'
    exact hs.prod (mapWithInput (snd evs (encEntry eV eA)).snd' hr)
  apply mapWithInput (snd evs eb)
  exact hentry.comp ((fst (encProd evs eb) (encEntry eV eA)).fst'.prod (snd _ _))

omit [Fintype A] [Inhabited A] in
theorem baseBank_time : ComputableInPolyTime (baseBank (V := V) (A := A))
    (encState eV eA) (encBank encNat eA) := by
  let ed := encDomainList eV eA
  let eb := encBank eV eA
  let ex := encState eV eA
  let pair := encProd eV (encList eA)
  have hv : ComputableInPolyTime (fun s : State V A => s.1.map Prod.fst) ex (encList eV) :=
    mapWithInput (fst ed eb) (snd ex pair).fst'
  have hb := (attachDomains_time eV eA).comp ((fst ed eb).prod (restrictBank_time eV eA))
  exact (denseBank_time eA eV).comp (hv.prod hb)

end Runtime

private noncomputable def decideBank (eA : A ↪ List Bool) (hc : Term.Conservative w) (hw : WNU3 w)
    (bound : Nat) : Bank Nat A → Bool :=
  Classical.choose (FiniteGMMBasePacked.packedLanguage_mem_P eA (reject (w := w) (bound := bound)) hc hw)

/-- The semilattice-free base solves the materialized graph bank using the
    fixed GMM language. It adds unary domains even for isolated variables. -/
noncomputable def solve (eA : A ↪ List Bool) (hc : Term.Conservative w) (hw : WNU3 w)
    (bound : Nat) (s : State V A) : Bool := decideBank eA hc hw bound (baseBank s)

theorem solve_time (eA : A ↪ List Bool) (eV : V ↪ List Bool) (hc : Term.Conservative w)
    (hw : WNU3 w) (bound : Nat) :
    ComputableInPolyTime (solve (V := V) eA hc hw bound) (encState eV eA) encBool :=
  (Classical.choose_spec (FiniteGMMBasePacked.packedLanguage_mem_P eA
    (reject (w := w) (bound := bound)) hc hw)).1.comp (baseBank_time eA eV)

section Semantics

variable {K : Type*} {scope : K → Finset V}

private noncomputable def mappedRows (f : V ↪ Nat) (rows : Tables A scope) : Tables A (fun k => (scope k).map f) :=
  fun k => (rows k).image (fun a => a ∘ (Finset.equivMap f (scope k)).symm)

omit [Fintype A] [Inhabited A] [DecidableEq A] [DecidableEq V] in
private theorem mapped_row_models (f : V ↪ Nat) {s : Finset V}
    {a : Tuple A s} {r : Row V A} (h : RowModels a r) :
    RowModels (a ∘ (Finset.equivMap f s).symm) (r.map (Prod.map f id)) := by
  intro v b
  constructor
  · intro hm
    obtain ⟨⟨x, y⟩, hxy, he⟩ := List.mem_map.mp hm
    have hx : f x = v := congrArg Prod.fst he
    have hy : y = b := congrArg Prod.snd he
    subst v
    subst b
    obtain ⟨hx, hxa⟩ := (h x y).mp hxy
    refine ⟨Finset.mem_map.mpr ⟨x, hx, rfl⟩, ?_⟩
    let x' : s := ⟨x, hx⟩
    have he : (Finset.equivMap f s) x' = ⟨f x, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩ := Subtype.ext rfl
    change a ((Finset.equivMap f s).symm ⟨f x, _⟩) = y
    rw [← he, Equiv.symm_apply_apply]
    exact hxa
  · rintro ⟨hv, hb⟩
    let x := (Finset.equivMap f s).symm ⟨v, hv⟩
    refine List.mem_map.mpr ⟨(x.val, b), (h x.val b).mpr ⟨x.property, hb⟩, ?_⟩
    exact Prod.ext (congrArg Subtype.val ((Finset.equivMap f s).apply_symm_apply ⟨v, hv⟩)) rfl

omit [Fintype A] [Inhabited A] in
private theorem mapped_entry_models (f : V ↪ Nat) {rows : Tables A scope} {k : K}
    {e : Entry V A} (he : TableModels (rows k) e) :
    TableModels (mappedRows f rows k) (relabelEntry f e) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [relabelEntry, List.toFinset_map, he.1, Finset.map_eq_image]
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨r, hr, hm⟩ := he.2.1 b hb
    exact ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, mapped_row_models f hm⟩
  · intro r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    obtain ⟨a, ha, hm⟩ := he.2.2 q hq
    exact ⟨_, Finset.mem_image.mpr ⟨a, ha, rfl⟩, mapped_row_models f hm⟩

omit [Fintype A] [Inhabited A] in
private theorem mapped_bank_models (f : V ↪ Nat) {rows : Tables A scope} {bank : Bank V A}
    (hm : BankModels rows bank) : BankModels (mappedRows f rows) (bank.map (relabelEntry f)) := by
  constructor
  · intro k
    obtain ⟨e, he, ht⟩ := hm.1 k
    exact ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, mapped_entry_models f ht⟩
  · intro e he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    obtain ⟨k, hk⟩ := hm.2 t ht
    exact ⟨k, mapped_entry_models f hk⟩

omit [Fintype A] [Inhabited A] [DecidableEq V] in
private theorem mapped_preserves (f : V ↪ Nat) {I : Type*} {op : (I → A) → A}
    {rows : Tables A scope} (h : ∀ k, IsPolymorphism op (rows k : Set (Tuple A (scope k)))) (k : K) :
    IsPolymorphism op (mappedRows f rows k : Set (Tuple A ((scope k).map f))) := by
  intro a ha
  choose b hb hb' using fun j => Finset.mem_image.mp (ha j)
  exact Finset.mem_image.mpr ⟨fun i => op (fun j => b j i), h k b hb,
    funext fun i => congrArg op (funext fun j => congrFun (hb' j) i)⟩

omit [Fintype A] [Inhabited A] [DecidableEq V] in
private theorem solution_mappedRows_iff (f : V ↪ Nat) (rows : Tables A scope) (a : Nat → A) :
    Solution (mappedRows f rows) a ↔ Solution rows (a ∘ f) := by
  constructor
  · intro h k
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp (h k)
    have hb' : b = fun x : scope k => a (f x.val) := by
      funext x
      simpa using congrFun he ((Finset.equivMap f (scope k)) x)
    exact hb' ▸ hb
  · intro h k
    refine Finset.mem_image.mpr ⟨fun x => a (f x.val), h k, funext fun x => ?_⟩
    have hx := congrArg Subtype.val ((Finset.equivMap f (scope k)).apply_symm_apply x)
    exact congrArg a hx

omit [Fintype A] [DecidableEq V] in
private theorem exists_solution_mappedRows_iff (f : V ↪ Nat) (rows : Tables A scope) :
    (∃ a : Nat → A, Solution (mappedRows f rows) a) ↔ ∃ a : V → A, Solution rows a := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨_, (solution_mappedRows_iff f rows a).mp ha⟩
  · rintro ⟨a, ha⟩
    let b := Function.extend f a (fun _ => default)
    have he : b ∘ f = a := funext fun x => f.injective.extend_apply a (fun _ => default) x
    exact ⟨b, (solution_mappedRows_iff f rows b).mpr (he.symm ▸ ha)⟩

omit [Fintype A] [Inhabited A] [DecidableEq V] in
private theorem baseRows_preserve (hc : Term.Conservative w) {D : V → Finset A}
    (hf : FiniteGMM.SemilatticeFree (fun x => (D x : Set A)) w) {rows : Tables A scope}
    (hp : ∀ k, IsPolymorphism (indexed w) (rows k : Set (Tuple A (scope k)))) (k : K ⊕ V) :
    IsPolymorphism (indexed (FiniteGMM.baseCompletion w))
      (addDomains D (restrictValues D rows) k : Set (Tuple A (withDomains scope k))) := by
  apply addDomains_preserves D
  · intro l
    have he : (restrictValues D rows l : Set (Tuple A (scope l))) =
        {a ∈ (rows l : Set (Tuple A (scope l))) | ∀ i, a i ∈ (D i.val : Set A)} := by
      ext a
      exact Finset.mem_filter
    rw [he]
    exact FiniteGMM.baseCompletion_preserves_restricted _ hc hf (hp l) Subtype.val
  · intro xs
    rcases FiniteGMM.baseCompletion_conservative hc (xs 0) (xs 1) (xs 2) with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

/-- On a free family of domains the dense GMM instance preserves satisfiability.
    No support or normalization assumption is needed on the source bank. -/
theorem baseBank_sat_iff (hc : Term.Conservative w) {D : V → Finset A}
    (hf : FiniteGMM.SemilatticeFree (fun x => (D x : Set A)) w) {rows : Tables A scope}
    (hp : ∀ k, IsPolymorphism (indexed w) (rows k : Set (Tuple A (scope k))))
    {s : State V A} (hd : DomainModels D s.1) (hb : BankModels rows s.2)
    (hl : ∀ e ∈ s.2, e.1.length ≤ max 1 bound) :
    FiniteGMMBasePacked.lower (reject (w := w) (bound := bound)) (baseBank s) ∈ ExactCSPSAT A arity sem ↔
      ∃ a : V → A, DomainSolution D rows a := by
  have hv (x : V) : x ∈ s.1.map Prod.fst := by
    obtain ⟨l, hl'⟩ := hd.1 x
    exact List.mem_map.mpr ⟨(x, l), hl', rfl⟩
  let labels : V ↪ Nat := ⟨fun x => (s.1.map Prod.fst).idxOf x,
    fun x _ h => (List.idxOf_inj (hv x)).mp h⟩
  let bs := attachDomains s.1 (restrictBank s.1 s.2)
  let ts := addDomains D (restrictValues D rows)
  have hbs : BankModels ts bs := attachDomains_refines hd (restrictBank_refines hd hb)
  have hlen (e : Entry Nat A) (he : e ∈ baseBank s) : e.1.length ≤ max 1 bound := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    change (relabelEntry labels q).1.length ≤ max 1 bound
    simp only [relabelEntry, List.length_map]
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
      exact hl t ht
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hq
      exact le_max_left 1 bound
  change FiniteGMMBasePacked.lower (reject (w := w) (bound := bound))
    (bs.map (relabelEntry labels)) ∈ ExactCSPSAT A arity sem ↔ _
  rw [FiniteGMMBasePacked.lower_sat_iff _ (mappedRows labels ts) _ (mapped_bank_models labels hbs) hlen
    (mapped_preserves labels (fun k => baseRows_preserve hc hf hp k))]
  rw [exists_solution_mappedRows_iff]
  apply exists_congr
  intro a
  exact (solution_addDomains_iff D (restrictValues D rows) a).trans
    ⟨fun h => ⟨fun k => (Finset.mem_filter.mp (h.1 k)).1, h.2⟩,
      fun h => ⟨fun k => Finset.mem_filter.mpr ⟨h.1 k, fun x => h.2 x.val⟩, h.2⟩⟩

theorem solve_spec (eA : A ↪ List Bool) (hc : Term.Conservative w) (hw : WNU3 w) {D : V → Finset A}
    (hf : FiniteGMM.SemilatticeFree (fun x => (D x : Set A)) w) {rows : Tables A scope}
    (hp : ∀ k, IsPolymorphism (indexed w) (rows k : Set (Tuple A (scope k))))
    {s : State V A} (hd : DomainModels D s.1) (hb : BankModels rows s.2)
    (hl : ∀ e ∈ s.2, e.1.length ≤ max 1 bound) :
    solve eA hc hw bound s = true ↔ ∃ a : V → A, DomainSolution D rows a := by
  have h := (Classical.choose_spec (FiniteGMMBasePacked.packedLanguage_mem_P eA
    (reject (w := w) (bound := bound)) hc hw)).2 (baseBank s)
  exact h.symm.trans (baseBank_sat_iff hc hf hp hd hb hl)

end Semantics

end NspFormalization.FiniteGMMBaseState
