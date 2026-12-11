import NspFormalization.StandardSearchRecursion

namespace NspFormalization.StandardProtectedOracle

open StandardIndexEncoding
open StandardRowQueries (Packet encPacket)
open StandardSearchRecursion
open StandardIndexedCertificate (Mask problem)
open Cslib.Logic.PL hiding occurrences
open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM

universe v p
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

/-- The admissibility condition concerns only the protected half. -/
def HardOK (P : StandardNetwork.Rel A → Prop) (I : Packet A) : Prop :=
  ∀ c ∈ I.2.map Constraint.rel, P c

def Agrees (P : StandardNetwork.Rel A → Prop) (f g : Packet A → Bool) : Prop :=
  ∀ I, HardOK P I → f I = g I

variable {P : StandardNetwork.Rel A → Prop}

theorem hard_relabel (f : Name → Name) (I : Packet A) :
    HardOK P (StandardParentPartitionState.relabel f I) ↔ HardOK P I := by
  simp [HardOK,StandardParentPartitionState.relabel,Constraint.relabel,List.map_map,Function.comp_def]

theorem hard_parent_initial (I : Packet A) : HardOK P (StandardParentPartitionState.initial I) ↔ HardOK P I :=
  hard_relabel _ _

theorem hard_child_initial (I : Packet A) : HardOK P (StandardRowState.initial I) ↔ HardOK P I :=
  hard_relabel _ _

theorem hard_child_merge (I : Packet A) (d : Nat) (cs : List Nat) :
    HardOK P (StandardRowState.merge I d cs) ↔ HardOK P I := hard_relabel _ _

theorem hard_child_state {J I : Packet A} (h : StandardRowStateSize.ChildState J I) :
    HardOK P I ↔ HardOK P J := by
  obtain ⟨f,rfl,_⟩ := h
  exact hard_relabel _ _

theorem hard_row (q : StandardRowQueries.Row) (I : Packet A) :
    HardOK P (StandardRowQueries.compiled q I) ↔ HardOK P I := by
  simp [HardOK,StandardRowQueries.compiled,StandardRowQueries.keepC,Constraint.relabel,List.map_map,Function.comp_def]

theorem hard_weak (q : StandardWeakRowQuery.Request A) :
    HardOK P (StandardWeakStarCompiler.compiled q) ↔ HardOK P q.2 := by
  unfold HardOK
  rw [StandardWeakStarCompiler.hard_relations]

theorem hard_final (q : StandardRowOrder.Request A) :
    HardOK P (StandardRowOrder.compiled q) ↔ HardOK P q.2 := by
  unfold HardOK
  rw [(StandardRowOrder.compiled_relations q).2]

/-- Local agreement plus closure suffices for arbitrary bounded iteration. -/
theorem iterate_agree {T : Type*} {Q : T → Prop} (f g : T → T)
    (he : ∀ s, Q s → f s = g s) (hp : ∀ s, Q s → Q (f s)) (k : Nat) (s : T) (hs : Q s) :
    f^[k] s = g^[k] s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,← he s hs]
    exact ih _ (hp s hs)

section Child
variable [DecidableEq S] {f g : Packet A → Bool} (h : Agrees P f g)
include h

theorem weak_query_agree (n : Nat) (q : StandardWeakRowQuery.Request A) (hq : HardOK P q.2) :
    StandardWeakStarCompiler.solve n f q = StandardWeakStarCompiler.solve n g q := by
  unfold StandardWeakStarCompiler.solve
  rw [h _ ((hard_weak q).mpr hq)]

theorem minimize_agree (n : Nat) (q : StandardWeakRowQuery.Request A) (hq : HardOK P q.2) :
    StandardWeakRowScan.minimize n f q = StandardWeakRowScan.minimize n g q := by
  rw [StandardWeakRowScan.minimize_eq,StandardWeakRowScan.minimize_eq]
  have he : StandardWeakRowScan.test n f q = StandardWeakRowScan.test n g q := by
    funext ts
    exact weak_query_agree h n (StandardWeakRowScan.withTargets q ts) hq
  rw [he]

theorem restart_step_agree (n : Nat) (s : StandardWeakRowRestart.State A)
    (hs : HardOK P s.1.1.2.2) :
    StandardWeakRowRestart.step n f s = StandardWeakRowRestart.step n g s := by
  unfold StandardWeakRowRestart.step
  split
  · rfl
  · dsimp only
    let q := StandardWeakRowScan.request (StandardWeakRowRestart.current s)
    change (if StandardWeakStarCompiler.solve n f q then _ else _) =
      (if StandardWeakStarCompiler.solve n g q then _ else _)
    rw [weak_query_agree h n q hs,minimize_agree h n q hs]

omit h in
theorem restart_step_keeps (n : Nat) (f : Packet A → Bool) (s : StandardWeakRowRestart.State A) :
    (StandardWeakRowRestart.step n f s).1 = s.1 := by
  unfold StandardWeakRowRestart.step
  split
  · rfl
  · dsimp only
    split
    · rfl
    · split <;> rfl

theorem restart_agree (n : Nat) (q : StandardWeakRowRestart.Input A) (hq : HardOK P q.2.2) :
    StandardWeakRowRestart.solve n f q = StandardWeakRowRestart.solve n g q := by
  unfold StandardWeakRowRestart.solve StandardWeakRowRestart.run
  have he := iterate_agree (Q := fun s : StandardWeakRowRestart.State A => HardOK P s.1.1.2.2)
    (StandardWeakRowRestart.step n f) (StandardWeakRowRestart.step n g)
    (restart_step_agree h n) (fun s hs => by rw [restart_step_keeps]; exact hs)
    ((StandardWeakRowRestart.seed q).2.length+1) (StandardWeakRowRestart.start (StandardWeakRowRestart.seed q)) hq
  rw [he]

theorem graph_agree (n : Nat) (q : StandardRowTable.Input A) (hq : HardOK P q.2.2) :
    StandardRowTable.graph (StandardWeakRowRestart.solve n f) q =
      StandardRowTable.graph (StandardWeakRowRestart.solve n g) q := by
  unfold StandardRowTable.graph StandardRowTable.tabulate
  congr 1
  apply List.map_congr_left
  intro c _
  rw [restart_agree h n (StandardRowTable.request q c) hq]

theorem round_step_agree (n : Nat) (s : StandardChildRound.State A) (hs : HardOK P s.1) :
    StandardChildRound.step (StandardWeakRowRestart.solve n f) s =
      StandardChildRound.step (StandardWeakRowRestart.solve n g) s := by
  unfold StandardChildRound.step
  rw [graph_agree h n (StandardChildRound.rowInput s) hs]

theorem round_agree (n : Nat) (I : Packet A) (hI : HardOK P I) :
    StandardChildController.nativeRound n f I = StandardChildController.nativeRound n g I := by
  unfold StandardChildController.nativeRound StandardChildRound.run
  exact iterate_agree (Q := fun s : StandardChildRound.State A => HardOK P s.1)
    _ _ (round_step_agree h n) (fun s hs => by rw [StandardChildRound.step_packet]; exact hs)
    _ _ hI

theorem base_test_agree (n : Nat) (I : Packet A) (hI : HardOK P I) :
    StandardChildController.baseTest n f I = StandardChildController.baseTest n g I := by
  unfold StandardChildController.baseTest
  rw [h _ ((hard_row _ I).mpr hI)]

theorem order_agree (n : Nat) (q : StandardRowOrder.Request A) (hq : HardOK P q.2) :
    StandardRowOrder.solve n f q = StandardRowOrder.solve n g q := by
  unfold StandardRowOrder.solve
  rw [h _ ((hard_final q).mpr hq)]

theorem dispatch_agree (n : Nat) (I : Packet A) (hI : HardOK P I)
    (r : StandardChildController.RoundResult A) :
    StandardChildController.dispatch n f I r = StandardChildController.dispatch n g I r := by
  unfold StandardChildController.dispatch
  rw [order_agree h n (r.2.1,I) hI]

theorem child_step_agree (n : Nat) (s : StandardChildController.State A) (hs : HardOK P s.2.2) :
    StandardChildController.step n f (StandardChildController.nativeRound n f) s =
      StandardChildController.step n g (StandardChildController.nativeRound n g) s := by
  unfold StandardChildController.step
  rw [base_test_agree h n s.2.2 hs,round_agree h n s.2.2 hs,dispatch_agree h n s.2.2 hs]

omit h in
theorem child_step_keeps (n : Nat) (f : Packet A → Bool) (s : StandardChildController.State A)
    (hs : HardOK P s.2.2) :
    HardOK P (StandardChildController.step n f (StandardChildController.nativeRound n f) s).2.2 := by
  unfold StandardChildController.step
  split
  · split
    · unfold StandardChildController.dispatch
      split
      · exact hs
      · split
        · exact (hard_child_merge _ _ _).mpr hs
        · exact hs
    · exact hs
  · exact hs

/-- The executable controller only sees the oracle on packets with the
    same admissible protected relations as its input, regardless of answers. -/
theorem solve_child_agree (n : Nat) (J : Packet A) (hJ : HardOK P J) :
    StandardChildController.solveNative n f J = StandardChildController.solveNative n g J := by
  unfold StandardChildController.solveNative StandardChildController.solve StandardChildController.run
  have he := iterate_agree (Q := fun s : StandardChildController.State A => HardOK P s.2.2)
    _ _ (child_step_agree h n) (child_step_keeps n f) ((StandardRowQueries.occurrences J).length+1) (StandardChildController.start J)
    ((hard_child_initial J).mpr hJ)
  rw [he]

end Child

section Parent
variable [DecidableEq S] (r : RankConfig.{v,p} A)

/-- The parent iteration needs agreement only on its admissible provisional
    packets, and only on the separation requests that occur there. -/
theorem parent_run_agree (d : Nat) (base : Packet A → Bool)
    (sep : StandardParentOracle.Request A → Bool) (f : Input A → Bool)
    (h : ∀ I : Packet A, HardOK P I → valid (d+1) (flat I) = true →
      base I = f (StandardParentQueries.relaxed r.scope I) ∧
      ∀ q ∈ StandardParentPartitionState.pairs r.scope I,
        sep (I,q) = f (StandardParentQueries.separated r.scope I q.1 q.2))
    (n : Nat) (I : Packet A) (hI : HardOK P I) (hv : valid (d+1) (flat I) = true) :
    StandardParentOracle.packetRun r.scope base sep n I = StandardParentPartitionState.run r.scope f n I := by
  induction n generalizing I with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hb,hs⟩ := h I hI hv
    simp only [StandardParentOracle.packetRun,StandardParentPartitionState.run,hb,
      StandardParentOracle.stable_agree r.scope sep f I hs]
    split
    · split
      · rfl
      · rw [StandardParentOracle.next_agree r.scope sep f I hs]
        exact ih _ ((hard_relabel _ I).mpr hI) (StandardParentPartitionState.next_valid r.scope d f I hv)
    · rfl

theorem parent_solve_agree (d : Nat) (base : Packet A → Bool)
    (sep : StandardParentOracle.Request A → Bool) (f : Input A → Bool)
    (h : ∀ I : Packet A, HardOK P I → valid (d+1) (flat I) = true →
      base I = f (StandardParentQueries.relaxed r.scope I) ∧
      ∀ q ∈ StandardParentPartitionState.pairs r.scope I,
        sep (I,q) = f (StandardParentQueries.separated r.scope I q.1 q.2))
    (J : Packet A) (hJ : HardOK P J) :
    StandardParentOracle.solvePacket r.scope d base sep J = StandardParentPartitionState.solveParent r.scope d f J := by
  by_cases hv : valid d (flat J) = true
  · simp only [StandardParentOracle.solvePacket,StandardParentPartitionState.solveParent,flat] at hv ⊢
    simp only [hv,ite_true]
    exact parent_run_agree r d base sep f h _ _ ((hard_parent_initial J).mpr hJ)
      (StandardParentPartitionState.initial_valid d J hv)
  · simp [StandardParentOracle.solvePacket,StandardParentPartitionState.solveParent,flat] at hv ⊢
    simp [hv]

variable [∀ s, Nonempty (X s)]

theorem parent_solve_correct (d : Nat) (M : Mask A d) (hp : Nonempty (Sigma X))
    (base : Packet A → Bool) (sep : StandardParentOracle.Request A → Bool)
    (hb : ∀ I : Packet A, HardOK P I → valid (d+1) (flat I) = true →
      (base I = true ↔ StandardParentQueries.relaxed r.scope I ∈ problem M))
    (hs : ∀ I : Packet A, HardOK P I → valid (d+1) (flat I) = true →
      ∀ q ∈ StandardParentPartitionState.pairs r.scope I,
        (sep (I,q) = true ↔ StandardParentQueries.separated r.scope I q.1 q.2 ∈ problem M))
    (hl : ∀ I : Packet A, valid (d+1) (flat I) = true →
      StandardParentQueries.relaxed r.scope I ∈ problem M →
        ∃ g : StandardParentQueries.Values X, StandardParentPartitionState.Least r.scope M I g)
    (J : Packet A) (hJ : HardOK P J) :
    StandardParentOracle.solvePacket r.scope d base sep J = true ↔ flat J ∈ problem M := by
  classical
  let f : Input A → Bool := fun F => decide (F ∈ problem M)
  have hf : ∀ F, f F = true ↔ F ∈ problem M := by intro F; simp [f]
  rw [parent_solve_agree r d base sep f (P := P) (fun I hI hv =>
    ⟨Bool.eq_iff_iff.mpr ((hb I hI hv).trans (hf _).symm),
      fun q hq => Bool.eq_iff_iff.mpr ((hs I hI hv q hq).trans (hf _).symm)⟩) J hJ]
  exact StandardParentPartitionState.solveParent_correct r.scope M f hf hp hl J

end Parent

section Rank

/-- At the next rank, old protected relations are retained and only tests
    of the current parent equality are added. -/
def extendHard (r : RankConfig.{v,p} A) (P : StandardNetwork.Rel A → Prop)
    (c : StandardNetwork.Rel A) : Prop :=
  P c ∨ ∃ (same : Bool) (s t : S), c = StandardParentQueries.eqRel r.scope same s t

theorem hard_compile (r : RankConfig.{v,p} A) (I : Packet A) (extra : Input A)
    (hI : HardOK P I) (he : ∀ c ∈ extra, extendHard r P c.rel) :
    HardOK (extendHard r P) (StandardDisplayPacket.compile r.scope r.component I extra) := by
  rw [StandardDisplayPacket.compile,hard_relabel]
  intro c hc
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
  change z ∈ I.2.map StandardParentQueries.stripC ++ StandardParentQueries.equalities r.scope I ++ extra at hz
  rcases List.mem_append.mp hz with hz | hz
  · rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      exact Or.inl (hI _ (List.mem_map.mpr ⟨a,ha,rfl⟩))
    · obtain ⟨a,_,b,_,_,rfl⟩ := (StandardParentQueries.equalities_mem r.scope I z).mp hz
      exact Or.inr ⟨true,a.1,b.1,rfl⟩
  · exact he z hz

theorem hard_base (r : RankConfig.{v,p} A) (I : Packet A) (hI : HardOK P I) :
    HardOK (extendHard r P) (StandardDisplayPacket.base r.scope r.component I) :=
  hard_compile r I [] hI (by simp)

theorem hard_separation (r : RankConfig.{v,p} A) (I : Packet A) (a b : Tag S) (hI : HardOK P I) :
    HardOK (extendHard r P) (StandardDisplayPacket.separation r.scope r.component I a b) := by
  apply hard_compile r I _ hI
  intro c hc
  have he := List.mem_singleton.mp hc
  subst c
  exact Or.inr ⟨false,a.1,b.1,rfl⟩

variable [DecidableEq S]

/-- The oracle contract is restricted to packets with permitted hard relations. -/
def DecidesOn (P : StandardNetwork.Rel A → Prop) {n : Nat} (M : Mask A n)
    (next : Packet A → Bool) : Prop :=
  ∀ I, HardOK P I → (next I = true ↔ flat I ∈ problem M)

theorem agrees_semantic {n : Nat} (M : Mask A n) (next : Packet A → Bool)
    (h : DecidesOn P M next) : Agrees P next (semanticOracle M) := by
  intro I hI
  exact Bool.eq_iff_iff.mpr ((h I hI).trans (semanticOracle_correct M I).symm)

theorem display_correct_on (n : Nat) (M : Mask A n) (Mnext : Mask A (n+1))
    (next : Packet A → Bool) (hn : DecidesOn P Mnext next) (J : Packet A) (F : Input A)
    (hJ : HardOK P J) (hg : DisplayGeometry n M Mnext J F) (hv : valid (n+1) (flat J) = true) :
    StandardChildController.solveNative n next J = true ↔ F ∈ problem M := by
  rw [solve_child_agree (agrees_semantic Mnext next hn) n J hJ]
  exact display_correct n M Mnext _ (semanticOracle_correct Mnext) J F hg hv

/-- Geometry is required only on valid provisional packets with admissible
    hard relations. The broad least-partition theorem is retained. -/
structure RankGeometryOn (P : StandardNetwork.Rel A → Prop) (r : RankConfig.{v,p} A)
    (n : Nat) (M : Mask A n) (Mnext : Mask A (n+1)) : Prop where
  least : ∀ I : Packet A, valid (n+1) (flat I) = true →
    StandardParentQueries.relaxed r.scope I ∈ problem M →
      ∃ g : StandardParentQueries.Values X, StandardParentPartitionState.Least r.scope M I g
  base : ∀ I : Packet A, HardOK P I → valid (n+1) (flat I) = true →
    DisplayGeometry n M Mnext (StandardDisplayPacket.base r.scope r.component I)
      (StandardParentQueries.relaxed r.scope I)
  separation : ∀ I : Packet A, HardOK P I → valid (n+1) (flat I) = true →
    ∀ q ∈ StandardParentPartitionState.pairs r.scope I,
      DisplayGeometry n M Mnext (StandardDisplayPacket.separation r.scope r.component I q.1 q.2)
        (StandardParentQueries.separated r.scope I q.1 q.2)

variable [∀ s, Nonempty (X s)]

theorem rank_correct_on (r : RankConfig.{v,p} A) (n : Nat) (M : Mask A n) (Mnext : Mask A (n+1))
    (next : Packet A → Bool) (hn : DecidesOn (extendHard r P) Mnext next)
    (hp : Nonempty (Sigma X)) (h : RankGeometryOn P r n M Mnext) :
    DecidesOn P M (rankStep r n next) := by
  intro J hJ
  apply parent_solve_correct r n M hp (base r n next) (separation r n next) (P := P)
  · intro I hI hv
    exact display_correct_on n M Mnext next hn _ _ (hard_base r I hI) (h.base I hI hv)
      (StandardDisplayPacket.base_valid r.scope r.component n I hv)
  · intro I hI hv q hq
    have hh := (StandardParentPartitionState.pairs_iff r.scope I q).mp hq
    have ha := ((StandardParentPartitionState.selected_iff r.scope I q.1).mp hh.1).1
    have hb := ((StandardParentPartitionState.selected_iff r.scope I q.2).mp hh.2).1
    exact display_correct_on n M Mnext next hn _ _ (hard_separation r I q.1 q.2 hI)
      (h.separation I hI hv q hq)
      (StandardDisplayPacket.separation_valid r.scope r.component n I q.1 q.2 ha hb hv)
  · exact h.least
  · exact hJ

/-- The protected predicate is extended alongside the actual rank schedule. -/
def RankGeometriesOn (M : (n : Nat) → Mask A n) :
    (StandardNetwork.Rel A → Prop) → Nat → List (RankConfig.{v,p} A) → Prop
  | _, _, [] => True
  | P, n, r :: rs => RankGeometryOn P r n (M n) (M (n+1)) ∧
      RankGeometriesOn M (extendHard r P) (n+1) rs

theorem solveRanks_correct_on (M : (n : Nat) → Mask A n) (leaf : Packet A → Bool)
    (hp : Nonempty (Sigma X)) (n : Nat) (rs : List (RankConfig.{v,p} A))
    (hg : RankGeometriesOn M P n rs) (hl : Decides (M (n+rs.length)) leaf) :
    DecidesOn P (M n) (solveRanks leaf n rs) := by
  induction rs generalizing n P with
  | nil => intro I _; simpa [solveRanks] using hl I
  | cons r rs ih =>
    change RankGeometryOn P r n (M n) (M (n+1)) ∧
      RankGeometriesOn M (extendHard r P) (n+1) rs at hg
    have he : n+1+rs.length = n+(r::rs).length := by simp; omega
    exact rank_correct_on r n (M n) (M (n+1)) _ (ih (P := extendHard r P) (n+1) hg.2 (he ▸ hl)) hp hg.1

section Time
variable [Finite S] [∀ s t, Finite (A.Colour s t)]

theorem mem_P_on (M : (n : Nat) → Mask A n) (hp : Nonempty (Sigma X))
    (n : Nat) (rs : List (RankConfig.{v,p} A)) (hg : RankGeometriesOn M P n rs)
    (hl : problem (M (n+rs.length)) ∈ Cslib.Complexity.P (encInput A)) :
    problem (M n) ∈ Cslib.Complexity.P (encInput A) := by
  obtain ⟨f,hf,hs⟩ := hl
  let leaf : Packet A → Bool := fun I => f (flat I)
  have ht : ComputableInPolyTime leaf encPacket Cslib.Encoding.encBool := hf.comp flat_time
  have hd : Decides (M (n+rs.length)) leaf := fun I => (hs (flat I)).symm
  have h := solveRanks_correct_on M leaf hp n rs hg hd
  refine ⟨fun F => solveRanks leaf n rs (inputPacket F), solveInput_time leaf ht n rs, ?_⟩
  intro F
  have hF : HardOK P (inputPacket F) := by simp [HardOK,inputPacket]
  simpa [inputPacket,flat] using (h (inputPacket F) hF).symm

theorem native_mem_P_on (M : (n : Nat) → Mask A n) (hp : Nonempty (Sigma X))
    (rs : List (RankConfig.{v,p} A)) (hroot : RootMask (M 0))
    (hg : RankGeometriesOn M (fun _ => False) 0 rs)
    (hl : problem (M rs.length) ∈ Cslib.Complexity.P (encInput A)) :
    StandardNetwork.problem A ∈ Cslib.Complexity.P (StandardNetwork.encoding A) := by
  obtain ⟨f,hf,hs⟩ := mem_P_on M hp 0 rs hg (by rw [Nat.zero_add]; exact hl)
  refine ⟨fun F => f (rootInput F),hf.comp rootInput_time,?_⟩
  intro F
  exact (rootInput_correct (M 0) hroot F).symm.trans (hs (rootInput F))

end Time
end Rank

end NspFormalization.StandardProtectedOracle
