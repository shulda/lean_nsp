import NspFormalization.FiniteCSPPackedDriver

namespace NspFormalization.FiniteCSPPackedPrepare

open FiniteCSPPackedLists FiniteCSPConsistentDomains FiniteCSPThreeMinimal FiniteCSPRetraction
open FiniteCSPPackedDriver FiniteCSPMarotiLevel FiniteCSPSolverTime

variable {A V K : Type} {scope : K → Finset V} [DecidableEq V] [DecidableEq A]

/-- Normalize a packed state and extract the propagated live unary domains. -/
def prepareState (alphabet : List A) (state : State V A) : State V A :=
  let bank := prepareDomains alphabet state.1 state.2
  (readDomains alphabet (state.1.map Prod.fst) bank,bank)

def hasEmptyTable (bank : Bank V A) : Bool := bank.any fun e => e.2.isEmpty

private theorem pass_width_le {bound : Nat} {bank : Bank V A}
    (h : ∀ e ∈ bank, e.1.length ≤ bound) : ∀ e ∈ FiniteCSPPackedLists.pass bank, e.1.length ≤ bound := by
  intro e he
  obtain ⟨entry,hentry,rfl⟩ := List.mem_map.mp he
  exact h entry hentry

theorem prepare_scope_le (alphabet : List A) (state : State V A) (bound : Nat) (h3 : 3 ≤ bound)
    (h : ∀ e ∈ state.2, e.1.length ≤ bound) : ∀ e ∈ (prepareState alphabet state).2, e.1.length ≤ bound := by
  let init := augment alphabet (state.1.map Prod.fst) (attachDomains state.1 state.2)
  have hi : ∀ e ∈ init, e.1.length ≤ bound := by
    intro e he
    rcases List.mem_append.mp he with hj | hj
    · rcases List.mem_append.mp hj with hb | hd
      · exact h e hb
      · obtain ⟨d,_,rfl⟩ := List.mem_map.mp hd
        exact (by decide : 1 ≤ 3).trans h3
    · obtain ⟨⟨a,b,c⟩,_,rfl⟩ := List.mem_map.mp hj
      have hm (x : Option V) : x.toList.length ≤ 1 := by cases x <;> simp
      have he : (smallVars (a,b,c)).length ≤ 3 := by
        simp only [smallVars,List.length_append]
        have := hm a
        have := hm b
        have := hm c
        omega
      exact he.trans h3
  have hn (n : Nat) : ∀ e ∈ (FiniteCSPPackedLists.pass (V := V) (A := A))^[n] init,
      e.1.length ≤ bound := by
    induction n with
    | zero => exact hi
    | succ n ih => rw [Function.iterate_succ_apply']; exact pass_width_le ih
  exact hn (mass init)

omit [DecidableEq A] in
theorem hasEmptyTable_iff {rows : Tables A scope} {bank : Bank V A} (hb : BankModels rows bank) :
    hasEmptyTable bank = true ↔ ∃ k, rows k = ∅ := by
  classical
  simp only [hasEmptyTable,List.any_eq_true,List.isEmpty_iff]
  constructor
  · rintro ⟨e,he,hEmpty⟩
    obtain ⟨k,hk⟩ := hb.2 e he
    apply Exists.intro k
    refine Finset.eq_empty_iff_forall_notMem.mpr ?_
    intro a ha
    obtain ⟨r,hr,_⟩ := hk.2.1 a ha
    simp [hEmpty] at hr
  · rintro ⟨k,hk⟩
    obtain ⟨e,he,hm⟩ := hb.1 k
    refine ⟨e,he,?_⟩
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨a,ha,_⟩ := hm.2.2 r hr
    simp [hk] at ha

variable [Fintype V] [Fintype K] [DecidableEq K] [Fintype A]

theorem prepareState_refines [Inhabited A] (alphabet : List A) (hA : ∀ a, a ∈ alphabet)
    {D : V → Finset A} {rows : Tables A scope} {state : State V A}
    (hD : DomainModels D state.1) (hb : BankModels rows state.2) :
    DomainModels (liveDomain (prepare D rows)) (prepareState alphabet state).1 ∧
      BankModels (prepare D rows) (prepareState alphabet state).2 := by
  have hm := prepareDomains_refines _ hA hD hb
  have hv (x : V) : x ∈ state.1.map Prod.fst := by
    obtain ⟨l,hl⟩ := hD.1 x
    exact List.mem_map.mpr ⟨(x,l),hl,rfl⟩
  exact ⟨readDomains_models hA hv (threeMinimal_supported _) hm,hm⟩

/-- Every solution of a prepared instance with narrower domains also
    satisfies the narrower source instance, and conversely. -/
private theorem sat_after_prepare (D : V → Finset A) (rows : Tables A scope) {E : V → Finset A}
    (hsub : ∀ x, E x ⊆ liveDomain (prepare D rows) x) : Sat E (prepare D rows) ↔ Sat E rows := by
  have hED (x : V) := (hsub x).trans (prepare_liveDomain_subset D rows x)
  constructor
  · rintro ⟨a,ha,hd⟩
    have hp := (prepare_solution_iff D rows a).mp ⟨ha,fun x => hsub x (hd x)⟩
    exact ⟨a,hp.1,hd⟩
  · rintro ⟨a,ha,hd⟩
    have hp := (prepare_solution_iff D rows a).mpr ⟨ha,fun x => hED x (hd x)⟩
    exact ⟨a,hp.1,hd⟩

theorem reactionCorrect_of_prepare (D : V → Finset A) (rows : Tables A scope)
    {r : Reaction (DomainList V A)} (h : ReactionCorrect (liveDomain (prepare D rows)) (prepare D rows) r) :
    ReactionCorrect D rows r := by
  have hs : Sat (liveDomain (prepare D rows)) (prepare D rows) ↔ Sat D rows :=
    exists_congr (prepare_solution_iff D rows)
  rcases r with ⟨answer,proposal⟩
  cases answer with
  | some b => exact Iff.trans h hs
  | none =>
    obtain ⟨E,hE,hsub,hlt,he⟩ := h
    have hl := prepare_liveDomain_subset D rows
    have hmass : domainMass (liveDomain (prepare D rows)) ≤ domainMass D :=
      Finset.sum_le_sum fun x _ => Finset.card_le_card (hl x)
    exact ⟨E,hE,fun x => (hsub x).trans (hl x),hlt.trans_le hmass,
      (sat_after_prepare D rows hsub).symm.trans (he.trans hs)⟩

section Runtime

omit [Fintype V] [Fintype A] [Fintype K] [DecidableEq K]
open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable (eA : A ↪ List Bool) (eV : V ↪ List Bool)

omit [DecidableEq V] [DecidableEq A] in
theorem hasEmptyTable_time : ComputableInPolyTime (hasEmptyTable (V := V) (A := A)) (encBank eV eA) encBool := by
  unfold hasEmptyTable
  apply anyWithInput id'
  exact (listIsEmpty (encA := encRow eV eA)).comp ((snd (encBank eV eA) (encEntry eV eA)).snd')

theorem prepareState_time (alphabet : List A) : ComputableInPolyTime (prepareState alphabet)
    (encState eV eA) (encState eV eA) := by
  let eD := encDomainList eV eA
  let eB := encBank eV eA
  let eE := encProd eV (encList eA)
  have hvars : ComputableInPolyTime (fun ds : DomainList V A => ds.map Prod.fst) eD (encList eV) :=
    mapWithInput id' ((snd eD eE).fst')
  have hn := prepareDomains_time eV eA alphabet
  exact ((readDomains_time eV eA alphabet).comp ((hvars.comp (fst eD eB)).prod hn)).prod hn

end Runtime

end NspFormalization.FiniteCSPPackedPrepare
