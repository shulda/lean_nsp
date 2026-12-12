import NspFormalization.StandardNativeOrientedSearchTime
import NspFormalization.StandardProtectedOracle

namespace NspFormalization.StandardNativeOrientedSearchRecursion

open StandardIndexEncoding
open StandardIndexedCertificate (Mask problem)
open StandardRowQueries (Packet encPacket)
open StandardParentQueries (Values)
open StandardRowStateSize (ChildState)
open StandardChildController (LocalContracts)
open StandardSearchRecursion (Decides semanticOracle flat flat_time inputPacket rootInput RootMask rootInput_time rootInput_correct)
open StandardProtectedOracle (Agrees DecidesOn HardOK extendHard)
open StandardNativeOrientedQueries (orientedNext reflectPacket reflectName)
open StandardNativeOrientedSearchTime
open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM

universe v p
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [DecidableEq S]

/-- The oriented contracts use the same immutable display packet as the runtime. -/
def DisplayGeometry (D : S → Bool) (n : Nat) (M : Mask A n) (Mnext : Mask A (n+1))
    (J : Packet A) (F : Input A) : Prop :=
  ∃ G : Packet A → RowSearch.Assembly Nat Nat (Values X),
    (∀ I, ChildState J I → valid (n+2) (flat I) = true →
      LocalContracts G I n (orientedNext D J (semanticOracle Mnext))) ∧
    ((∃ a, (G (StandardRowState.initial J)).Full a) ↔ F ∈ problem M)

theorem display_correct_on {P : StandardNetwork.Rel A → Prop} (D : S → Bool)
    (n : Nat) (M : Mask A n) (Mnext : Mask A (n+1))
    (next : Packet A → Bool) (hn : DecidesOn P Mnext next) (J : Packet A) (F : Input A)
    (hJ : HardOK P J) (hg : DisplayGeometry D n M Mnext J F) (hv : valid (n+1) (flat J) = true) :
    solveChild D n next J = true ↔ F ∈ problem M := by
  have ha : Agrees P (orientedNext D J next) (orientedNext D J (semanticOracle Mnext)) := by
    intro K hK
    apply StandardProtectedOracle.agrees_semantic Mnext next hn
    exact (StandardProtectedOracle.hard_relabel (reflectName D J K) K).mpr hK
  unfold solveChild
  rw [StandardProtectedOracle.solve_child_agree ha n J hJ]
  obtain ⟨G,hG,hF⟩ := hg
  exact (StandardChildController.solveNative_correct G n _ J hG hv).trans hF

/-- The geometric contracts apply to the actual compiled base and separation
    requests whose protected half satisfies the rank predicate. -/
structure RankGeometryOn (P : StandardNetwork.Rel A → Prop) (r : OrientedRank.{v,p} A)
    (n : Nat) (M : Mask A n) (Mnext : Mask A (n+1)) : Prop where
  least : ∀ I : Packet A, valid (n+1) (flat I) = true →
    StandardParentQueries.relaxed r.layout.scope I ∈ problem M →
      ∃ g : Values X, StandardParentPartitionState.Least r.layout.scope M I g
  base : ∀ I : Packet A, HardOK P I → valid (n+1) (flat I) = true →
    DisplayGeometry r.direction n M Mnext (StandardDisplayPacket.base r.layout.scope r.layout.component I)
      (StandardParentQueries.relaxed r.layout.scope I)
  separation : ∀ I : Packet A, HardOK P I → valid (n+1) (flat I) = true →
    ∀ q ∈ StandardParentPartitionState.pairs r.layout.scope I,
      DisplayGeometry r.direction n M Mnext
        (StandardDisplayPacket.separation r.layout.scope r.layout.component I q.1 q.2)
        (StandardParentQueries.separated r.layout.scope I q.1 q.2)

variable [∀ s, Nonempty (X s)] {P : StandardNetwork.Rel A → Prop}

theorem rank_correct_on (r : OrientedRank.{v,p} A) (n : Nat) (M : Mask A n) (Mnext : Mask A (n+1))
    (next : Packet A → Bool) (hn : DecidesOn (extendHard r.layout P) Mnext next)
    (hp : Nonempty (Sigma X)) (h : RankGeometryOn P r n M Mnext) :
    DecidesOn P M (rankStep r n next) := by
  intro J hJ
  apply StandardProtectedOracle.parent_solve_correct r.layout n M hp (base r n next) (separation r n next) (P := P)
  · intro I hI hv
    exact display_correct_on r.direction n M Mnext next hn _ _
      (StandardProtectedOracle.hard_base r.layout I hI) (h.base I hI hv)
      (StandardDisplayPacket.base_valid r.layout.scope r.layout.component n I hv)
  · intro I hI hv q hq
    have hh := (StandardParentPartitionState.pairs_iff r.layout.scope I q).mp hq
    have ha := ((StandardParentPartitionState.selected_iff r.layout.scope I q.1).mp hh.1).1
    have hb := ((StandardParentPartitionState.selected_iff r.layout.scope I q.2).mp hh.2).1
    exact display_correct_on r.direction n M Mnext next hn _ _
      (StandardProtectedOracle.hard_separation r.layout I q.1 q.2 hI) (h.separation I hI hv q hq)
      (StandardDisplayPacket.separation_valid r.layout.scope r.layout.component n I q.1 q.2 ha hb hv)
  · exact h.least
  · exact hJ

/-- The protected predicate is extended along the oriented rank schedule. -/
def RankGeometriesOn (M : (n : Nat) → Mask A n) :
    (StandardNetwork.Rel A → Prop) → Nat → List (OrientedRank.{v,p} A) → Prop
  | _, _, [] => True
  | P, n, r :: rs => RankGeometryOn P r n (M n) (M (n+1)) ∧
      RankGeometriesOn M (extendHard r.layout P) (n+1) rs

theorem solveRanks_correct_on (M : (n : Nat) → Mask A n) (leaf : Packet A → Bool)
    (hp : Nonempty (Sigma X)) (n : Nat) (rs : List (OrientedRank.{v,p} A))
    (hg : RankGeometriesOn M P n rs) (hl : Decides (M (n+rs.length)) leaf) :
    DecidesOn P (M n) (solveRanks leaf n rs) := by
  induction rs generalizing n P with
  | nil => intro I _; simpa [solveRanks] using hl I
  | cons r rs ih =>
    change RankGeometryOn P r n (M n) (M (n+1)) ∧ RankGeometriesOn M (extendHard r.layout P) (n+1) rs at hg
    have he : n+1+rs.length = n+(r::rs).length := by simp; omega
    exact rank_correct_on r n (M n) (M (n+1)) _ (ih (P := extendHard r.layout P) (n+1) hg.2 (he ▸ hl)) hp hg.1

section Time

variable [Finite S] [∀ s t, Finite (A.Colour s t)]

theorem mem_P_on (M : (n : Nat) → Mask A n) (hp : Nonempty (Sigma X))
    (n : Nat) (rs : List (OrientedRank.{v,p} A)) (hg : RankGeometriesOn M P n rs)
    (hl : problem (M (n+rs.length)) ∈ Cslib.Complexity.P (encInput A)) :
    problem (M n) ∈ Cslib.Complexity.P (encInput A) := by
  obtain ⟨f,hf,hs⟩ := hl
  let leaf : Packet A → Bool := fun I => f (flat I)
  have ht : ComputableInPolyTime leaf encPacket encBool := hf.comp flat_time
  have hd : Decides (M (n+rs.length)) leaf := fun I => (hs (flat I)).symm
  have h := solveRanks_correct_on M leaf hp n rs hg hd
  refine ⟨fun F => solveRanks leaf n rs (inputPacket F), solveInput_time leaf ht n rs, ?_⟩
  intro F
  have hF : HardOK P (inputPacket F) := by simp [HardOK,inputPacket]
  simpa [inputPacket,flat] using (h (inputPacket F) hF).symm

theorem native_mem_P_on (M : (n : Nat) → Mask A n) (hp : Nonempty (Sigma X))
    (rs : List (OrientedRank.{v,p} A)) (hroot : RootMask (M 0))
    (hg : RankGeometriesOn M (fun _ => False) 0 rs)
    (hl : problem (M rs.length) ∈ Cslib.Complexity.P (encInput A)) :
    StandardNetwork.problem A ∈ Cslib.Complexity.P (StandardNetwork.encoding A) := by
  obtain ⟨f,hf,hs⟩ := mem_P_on M hp 0 rs hg (by rw [Nat.zero_add]; exact hl)
  refine ⟨fun F => f (rootInput F),hf.comp rootInput_time,?_⟩
  intro F
  exact (rootInput_correct (M 0) hroot F).symm.trans (hs (rootInput F))

end Time

end NspFormalization.StandardNativeOrientedSearchRecursion
