import NspFormalization.FiniteCSPComponentSelection
import NspFormalization.FiniteCSPMarotiLevel
import NspFormalization.FiniteCSPPackedListsDomains
import NspFormalization.FiniteDirectedReach

namespace NspFormalization.FiniteCSPDomainTests

open BulatovComponents DirectedWalks
open TransportReturns (Reach reach_refl reach_trans)
open FiniteCSPComponentSelection (domainOp)
open FiniteCSPPackedLists (DomainList DomainModels)
open FiniteCSPMarotiLevel (semilatticeLevel MaximalNonfreeConnected)
open FiniteTermTheorem (Term)
open StandardLeafTable (WNU3)

universe u v
variable {A : Type u} [DecidableEq A] {V : Type v}
variable {w : A → A → A → A} (alphabet : List A) (hA : ∀ a, a ∈ alphabet)

/-- The current-domain step test uses the ambient selector and masks out
    every edge with an endpoint outside the domain. -/
def domainEdge (w : A → A → A → A) (domain : List A) (x y : A) : Bool :=
  decide (x ∈ domain ∧ y ∈ domain ∧ w y x x = y)

def domainReach (w : A → A → A → A) (domain : List A) (x : A) : List A :=
  FiniteDirectedReach.reachable alphabet (domainEdge w domain) x

private theorem domainEdge_iff (domain : List A) (a b : A) :
    domainEdge w domain a b = true ↔ a ∈ domain ∧ b ∈ domain ∧ Step w a b := by simp [domainEdge, Step, select, BulatovPairTerms.selectionTerm, Term.eval]

include hA in
private theorem domainReach_stays (domain : List A) {x y : A} (hx : x ∈ domain)
    (hy : y ∈ domainReach alphabet w domain x) : y ∈ domain := by
  obtain ⟨n, hn⟩ := (FiniteDirectedReach.mem_reachable_iff _ _ hA x y).mp hy
  clear hy
  induction hn with
  | nil => exact hx
  | cons h _ ih => exact ih ((domainEdge_iff domain _ _).mp h).2.1

include hA in
/-- Restricted walks in the scalar domain are exactly the ambient walks
    read by the masked search from a vertex of that domain. -/
theorem mem_domainReach_iff {domain : List A} {D : Finset A} (hd : domain.toFinset = D)
    (x y : D) : y.val ∈ domainReach alphabet w domain x.val ↔
      Reach (fun a b : D => Step w a.val b.val) x y := by
  have hmem (a : A) : a ∈ domain ↔ a ∈ D := by rw [← hd, List.mem_toFinset]
  rw [domainReach, FiniteDirectedReach.mem_reachable_iff _ _ hA]
  constructor
  · rintro ⟨n, hn⟩
    have lift {a b : A} {m : Nat} (p : Directed (fun x y => domainEdge w domain x y = true) a m b)
        (ha : a ∈ D) (hb : b ∈ D) :
        Directed (fun a b : D => Step w a.val b.val) ⟨a, ha⟩ m ⟨b, hb⟩ := by
      induction p with
      | nil => exact Directed.nil _
      | cons h _ ih =>
        obtain ⟨_, hmem', hs⟩ := (domainEdge_iff domain _ _).mp h
        exact Directed.cons hs (ih ((hmem _).mp hmem') hb)
    exact ⟨n, lift hn x.property y.property⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, hn.map Subtype.val (fun a b h => (domainEdge_iff domain _ _).mpr
      ⟨(hmem _).mpr a.property, (hmem _).mpr b.property, h⟩)⟩

omit [DecidableEq A] in
private theorem domain_step_iff {D : Finset A} (hc : Term.Conservative w) (a b : D) :
    Step (domainOp hc (D : Set A)) a b ↔ Step w a.val b.val := by
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

omit [DecidableEq A] in
private theorem domain_reach_iff {D : Finset A} (hc : Term.Conservative w) (a b : D) :
    Reach (domainOp hc (D : Set A) |> Step) a b ↔
      Reach (fun x y : D => Step w x.val y.val) a b := by
  exact ⟨fun ⟨n,hn⟩ => ⟨n,hn.map id (fun x y => (domain_step_iff hc x y).mp)⟩,
    fun ⟨n,hn⟩ => ⟨n,hn.map id (fun x y => (domain_step_iff hc x y).mpr)⟩⟩

/-- Every component is obtained by an inside root whose entire reachable
    set can return to it. Equal components may occur for multiple roots. -/
def terminalCandidates (w : A → A → A → A) (domain : List A) : List (List A) :=
  (alphabet.filter (fun a => domain.contains a)).filterMap fun seed =>
    let rows := domainReach alphabet w domain seed
    if rows.all (fun a => (domainReach alphabet w domain a).contains seed) then some rows else none

include hA in
theorem terminalCandidates_sound {w : A → A → A → A} (hc : Term.Conservative w)
    {domain : List A} {D : Finset A} (hd : domain.toFinset = D) {l : List A}
    (hl : l ∈ terminalCandidates alphabet w domain) :
    l.toFinset ⊆ D ∧ IsTerminalComponent (domainOp hc (D : Set A)) {a | a.val ∈ l.toFinset} := by
  unfold terminalCandidates at hl
  obtain ⟨seed, hs, hval⟩ := List.mem_filterMap.mp hl
  have hseed : seed ∈ D := by
    rw [← hd, List.mem_toFinset]
    exact List.contains_iff_mem.mp (List.mem_filter.mp hs).2
  let root : D := ⟨seed, hseed⟩
  simp only [List.mem_filter, List.contains_iff_mem] at hs
  dsimp only at hval
  by_cases hret : (domainReach alphabet w domain seed).all
      (fun a => (domainReach alphabet w domain a).contains seed) = true
  · simp only [hret, ↓reduceIte, Option.some.injEq] at hval
    subst l
    have hlift (a : D) : a.val ∈ (domainReach alphabet w domain seed).toFinset ↔
        Reach (Step (domainOp hc (D : Set A))) root a := by
      rw [List.mem_toFinset, domain_reach_iff hc]
      exact mem_domainReach_iff alphabet hA hd root a
    refine ⟨?_, ⟨⟨root, (hlift root).mpr (reach_refl _)⟩, ?_, ?_⟩⟩
    · intro a ha
      rw [← hd, List.mem_toFinset]
      exact domainReach_stays alphabet hA domain hs.2 (List.mem_toFinset.mp ha)
    · intro a b ha hb
      have har := List.all_eq_true.mp hret a.val (List.mem_toFinset.mp ha)
      have hr := (mem_domainReach_iff alphabet hA hd a root).mp (List.contains_iff_mem.mp har)
      exact reach_trans ((domain_reach_iff hc a root).mpr hr) ((hlift b).mp hb)
    · intro a b ha hb
      exact (hlift b).mpr (reach_trans ((hlift a).mp ha) ⟨1, Directed.edge hb⟩)
  · simp only [hret, ↓reduceIte, reduceCtorEq] at hval

include hA in
theorem terminalCandidates_complete {w : A → A → A → A} (hc : Term.Conservative w)
    {domain : List A} {D : Finset A} (hd : domain.toFinset = D) {C : Set D}
    (hC : IsTerminalComponent (domainOp hc (D : Set A)) C) :
    ∃ l ∈ terminalCandidates alphabet w domain, {a : D | a.val ∈ l.toFinset} = C := by
  obtain ⟨root, hroot⟩ := hC.nonempty
  have hr : root.val ∈ domain := by rw [← List.mem_toFinset, hd]; exact root.property
  let l := domainReach alphabet w domain root.val
  have he (a : D) : a.val ∈ l ↔ a ∈ C := by
    rw [show l = domainReach alphabet w domain root.val from rfl, mem_domainReach_iff alphabet hA hd,
      ← domain_reach_iff hc]
    exact ⟨hC.reach_closed hroot, hC.connected hroot⟩
  refine ⟨l, ?_, Set.ext fun a => ?_⟩
  · apply List.mem_filterMap.mpr
    refine ⟨root.val, List.mem_filter.mpr ⟨hA _, List.contains_iff_mem.mpr hr⟩, ?_⟩
    have hret : l.all (fun a => (domainReach alphabet w domain a).contains root.val) = true := by
      apply List.all_eq_true.mpr
      intro a ha
      have had : a ∈ D := by
        rw [← hd, List.mem_toFinset]
        exact domainReach_stays alphabet hA domain hr ha
      let a' : D := ⟨a, had⟩
      exact List.contains_iff_mem.mpr ((mem_domainReach_iff alphabet hA hd a' root).mpr
        ((domain_reach_iff hc a' root).mp (hC.connected ((he a').mp ha) hroot)))
    simp only [l, hret, ↓reduceIte]
  · exact List.mem_toFinset.trans (he a)


open BulatovPairTerms (PairKind pairValue pairOp)
open FiniteGMM (OnPair SemilatticeFree Cooccurs)

/-- The two semilattice tables are checked directly on their eight Boolean inputs. -/
def pairTable (w : A → A → A → A) (a b : A) (k : PairKind) : Bool :=
  @decide (OnPair w a b k) (by unfold OnPair; infer_instance)

@[simp] theorem pairTable_iff (w : A → A → A → A) (a b : A) (k : PairKind) :
    pairTable w a b k = true ↔ OnPair w a b k := by unfold pairTable OnPair; exact decide_eq_true_iff

@[simp] theorem pairTable_eq_false (w : A → A → A → A) (a b : A) (k : PairKind) :
    pairTable w a b k = false ↔ ¬ OnPair w a b k := by
  exact Bool.eq_false_iff.trans (not_congr (pairTable_iff w a b k))

/-- Repeated values in an explicit domain do not affect its classification. -/
def domainFree (w : A → A → A → A) (domain : List A) : Bool :=
  domain.all fun a => domain.all fun b =>
    decide (a = b) || !(pairTable w a b .meet || pairTable w a b .join)

/-- Local semilattice-freeness depends only on the underlying set. -/
theorem domainFree_iff {domain : List A} {D : Finset A} (hd : domain.toFinset = D) :
    domainFree w domain = true ↔ SemilatticeFree (fun _ : Unit => (D : Set A)) w := by
  have hmem (a : A) : a ∈ D ↔ a ∈ domain := by rw [← hd, List.mem_toFinset]
  simp only [domainFree, List.all_eq_true]
  constructor
  · intro h a b hab hc
    obtain ⟨_, ha, hb⟩ := hc
    have hb' := h a ((hmem a).mp ha) b ((hmem b).mp hb)
    simpa [hab] using hb'
  · intro h a ha b hb
    by_cases hab : a = b
    · simp [hab]
    · have hp := h a b hab ⟨(), (hmem a).mpr ha, (hmem b).mpr hb⟩
      simpa [hab] using hp

/-- Deduplication of the fixed alphabet makes cardinalities independent
    of the repetitions in the current domain or the alphabet. -/
def domainSize (domain : List A) : Nat :=
  (alphabet.dedup.filter domain.contains).length

include hA in
@[simp] theorem domainSize_eq_card {domain : List A} {D : Finset A} (hd : domain.toFinset = D) :
    domainSize alphabet domain = D.card := by
  have hn := (List.nodup_dedup alphabet).filter domain.contains
  have hset : (alphabet.dedup.filter domain.contains).toFinset = D := by
    rw [← hd]
    ext a
    simp [hA]
  unfold domainSize
  rw [← List.toFinset_card_of_nodup hn, hset]

def localLevel (w : A → A → A → A) (domain : List A) : Nat :=
  if domainFree w domain then 0 else domainSize alphabet domain

def listLevel (w : A → A → A → A) (domains : DomainList V A) : Nat :=
  (domains.map (fun p => localLevel alphabet w p.2)).foldl max 0

private theorem foldl_max_le (xs : List Nat) (m n : Nat) :
    xs.foldl max m ≤ n ↔ m ≤ n ∧ ∀ x ∈ xs, x ≤ n := by
  induction xs generalizing m with
  | nil => simp
  | cons a xs ih => simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons]; aesop

include hA in
theorem listLevel_eq [Fintype V] {D : V → Finset A} {domains : DomainList V A} (hD : DomainModels D domains) :
    listLevel alphabet w domains = semilatticeLevel w D := by
  classical
  let value (x : V) := if SemilatticeFree (fun _ : Unit => (D x : Set A)) w then 0 else (D x).card
  have hval {x : V} {l : List A} (hl : (x, l) ∈ domains) : localLevel alphabet w l = value x := by
    unfold localLevel value
    split
    · rename_i h
      rw [ite_eq_left ((domainFree_iff (hD.2 x l hl)).mp h)]
    · rename_i h
      rw [ite_eq_right (fun hs => h ((domainFree_iff (hD.2 x l hl)).mpr hs))]
      exact domainSize_eq_card alphabet hA (hD.2 x l hl)
  change listLevel alphabet w domains = Finset.univ.sup value
  have hbound (n : Nat) : listLevel alphabet w domains ≤ n ↔ ∀ x, value x ≤ n := by
    unfold listLevel
    rw [foldl_max_le]
    simp only [Nat.zero_le, true_and, List.forall_mem_map]
    refine ⟨fun h x => ?_, fun h p hp => ?_⟩
    · obtain ⟨l, hl⟩ := hD.1 x
      exact hval hl ▸ h (x,l) hl
    · rw [hval hp]
      exact h p.1
  apply le_antisymm
  · apply (hbound _).mpr
    exact fun x => Finset.le_sup (Finset.mem_univ x)
  · exact Finset.sup_le fun x _ => (hbound _).mp le_rfl x

/-- Every pair of current vertices reaches one another in this domain. -/
def connectedDomain (w : A → A → A → A) (domain : List A) : Bool :=
  domain.all fun a => domain.all fun b => (domainReach alphabet w domain a).contains b

include hA in
theorem connectedDomain_iff {domain : List A} {D : Finset A} (hd : domain.toFinset = D) :
    connectedDomain alphabet w domain = true ↔ StronglyConnected (fun a b : D => Step w a.val b.val) := by
  simp only [connectedDomain, List.all_eq_true, List.contains_iff_mem]
  have he (a : A) : a ∈ domain ↔ a ∈ D := by rw [← hd, List.mem_toFinset]
  constructor
  · intro h a b
    exact (mem_domainReach_iff alphabet hA hd a b).mp
      (h a.val ((he _).mpr a.property) b.val ((he _).mpr b.property))
  · intro h a ha b hb
    exact (mem_domainReach_iff alphabet hA hd ⟨a,(he _).mp ha⟩ ⟨b,(he _).mp hb⟩).mpr (h _ _)

/-- Only maximal nonfree domains are queried for strong connectivity. -/
def maximalConnected (w : A → A → A → A) (domains : DomainList V A) : Bool :=
  let level := listLevel alphabet w domains
  domains.all fun p =>
    if !(domainFree w p.2) && decide (domainSize alphabet p.2 = level) then
      connectedDomain alphabet w p.2 else true

include hA in
theorem maximalConnected_iff [Fintype V] {D : V → Finset A} {domains : DomainList V A}
    (hD : DomainModels D domains) :
    maximalConnected alphabet w domains = true ↔ MaximalNonfreeConnected w D := by
  unfold maximalConnected MaximalNonfreeConnected
  rw [listLevel_eq alphabet hA hD, List.all_eq_true]
  have htest (x : V) (l : List A) (hl : (x,l) ∈ domains) :
      (!(domainFree w l) && decide (domainSize alphabet l = semilatticeLevel w D)) = true ↔
        ¬ SemilatticeFree (fun _ : Unit => (D x : Set A)) w ∧ (D x).card = semilatticeLevel w D := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, domainSize_eq_card alphabet hA (hD.2 x l hl)]
    have he := domainFree_iff (w := w) (hD.2 x l hl)
    simp [← he]
  constructor
  · intro h x hfree heq
    obtain ⟨l, hl⟩ := hD.1 x
    have hl' := h (x,l) hl
    rw [ite_eq_left ((htest x l hl).mpr ⟨hfree,heq⟩)] at hl'
    exact (connectedDomain_iff alphabet hA (hD.2 x l hl)).mp hl'
  · rintro h ⟨x,l⟩ hl
    by_cases ht : (!(domainFree w l) && decide (domainSize alphabet l = semilatticeLevel w D)) = true
    · rw [ite_eq_left ht]
      obtain ⟨hn,hs⟩ := (htest x l hl).mp ht
      exact (connectedDomain_iff alphabet hA (hD.2 x l hl)).mpr (h x hn hs)
    · rw [ite_eq_right ht]

end NspFormalization.FiniteCSPDomainTests
