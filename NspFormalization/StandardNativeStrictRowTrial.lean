import NspFormalization.StandardStrictRowTrial
import NspFormalization.StandardStrictRowPlacement
import NspFormalization.StandardNativeReflectedWeakStar
import NspFormalization.StandardNativeOrientedRows
import NspFormalization.StandardNativeRowOrderPlacement

namespace NspFormalization.StandardNativeStrictRowTrial

open BinaryExtraction Cslib.Complexity HierarchicalProjectionReadout
open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardNativeRowFamily hiding assembly family
open StandardNativeOrientedAssembly
open StandardNativeDisplayUniformOrientation (displayDirection sortDirection)
open StandardNativeStarRowCompleteness (SpokeLists)
open StandardNativeOrientedQueries (orientedNext)
open StandardRowStateSize (ChildState)
open StandardParentQueries (Values)
open StandardProtectedLevelMotion (config)
open StandardWindowAudit (Protected ProtectedRel)
open RowSearch

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable {n : Nat} (ls : Fin n → Level (A := A)) (I : Packet A)
variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
variable (P : Packet A) (hv : valid (n+1) (P.1 ++ P.2) = true) (extra : Input A)
variable (hc : valid n (StandardParentQueries.relaxed (levelScope H p) P ++ extra) = true)
variable (he : ∀ a ∈ tags extra, a ∈ tags (StandardParentQueries.original P))
variable (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)
variable (hI : valid (n+2) (I.1 ++ I.2) = true)
variable (done : List (Level (A := A))) (hb : ∀ q ∈ done, StandardHierarchyPrefix.Before q p)
variable (hprefix : ∀ i, ls i ∈ done)
variable (hP : Protected (done.map (config H)) P)
variable (hE : ∀ b ∈ extra.map Cslib.Logic.PL.Constraint.rel, ProtectedRel ((p :: done).map (config H)) b)

include hv hc he hs hb hprefix hP hE in
theorem oriented_row_placement : (assembly H p ls I).RowPlacement := by
  intro os hv' d hd x hx T hT hn
  obtain ⟨g,hg,hsp⟩ := hn
  change ∀ y ∈ T, SpokeLists I d x y g ∧ sign H p I g d x y = .lt at hsp
  obtain ⟨z,hz,hr,hlist⟩ := StandardNativeRowOrderPlacement.place_tested_row
    H p ls I P hv extra hc he hs done hb hprefix hP hE _
    ((valid_iff H p ls I os).mp hv') d hd x hx T g hg (fun y hy => (hsp y hy).1) (by
      intro y hy
      cases e : displayDirection H p I d
      · exact Or.inr ⟨by simpa [rawOrders,e,RowSearch.Before.reverse_iff] using hT y hy,
          by simpa [sign,e] using (hsp y hy).2⟩
      · exact Or.inl ⟨by simpa [rawOrders,e] using hT y hy,
          by simpa [sign,e] using (hsp y hy).2⟩)
  exact ⟨z,hz,(realizes_iff H p ls I os z).mpr hr,hlist⟩

/-- Use the existing exact row compiler with empty temporary ties. -/
noncomputable def ask (next : Packet A → Bool) (d x : Nat) (T : List Nat) : Bool :=
  StandardWeakStarCompiler.solve n
    (orientedNext (sortDirection H p)
      (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) next)
    (((d,x,true,T),[]),I)

variable [∀ s, Nonempty (X s)] [Nonempty (Sigma X)]
variable (next : Packet A → Bool)
variable (hn : ∀ J : Packet A, next J = true ↔
  J.1 ++ J.2 ∈ StandardIndexedCertificate.problem (mask H (prepend p ls)))

include hv hc he hs hI hb hprefix hP hE hn in
theorem ask_correct (d : Nat) : (family H p ls I d).StrictOracleCorrect (ask H p (n := n) I P extra next d) := by
  intro x hx T hT
  have hx' : x ∈ active I d := hx
  have hTargets (y : Nat) (hy : y ∈ T) : y ∈ active I d ∧ y ≠ x :=
    ((family H p ls I d).targets_iff x hx y).mp (hT hy)
  have avail (y : Nat) (hy : y ∈ active I d) : StandardRowState.available I d y = true := by
    simpa [StandardRowState.available,List.any_eq_true] using (active_iff I d y).mp hy
  have hh : StandardWeakRowQuery.guard (((d,x,true,T),[]),I) = true := by
    refine (StandardWeakRowQuery.guard_iff _).mpr ⟨?_,by simp, ?_, ?_⟩
    · intro y hy
      have hyx : y = x := by simpa [StandardWeakRowQuery.group] using hy
      exact avail y (hyx.symm ▸ hx')
    · intro y hy
      exact avail y (hTargets y hy).1
    · intro y hy
      simpa [StandardWeakRowQuery.group] using (hTargets y hy).2
  rw [ask, StandardNativeReflectedWeakStar.star_solve_exact H p ls P hv extra hc done hb hprefix
    hP hE I he hs hI next hn d x [] T hx' (by simp) (fun y hy => (hTargets y hy).1) hh]
  exact ⟨fun h => ⟨⟨by simp,hT,by simp⟩,h⟩,fun h => h.2⟩

include hv hc he hs hI hb hprefix hP hE hn in
/-- On an actual windowed child packet with a feasible base, the new
    strict scan returns either certified strict rows or a forced merger. -/
theorem native_trial_correct (hbase : ∃ g, (assembly H p ls I).base g)
    (d : Nat) (hd : d ∈ (assembly H p ls I).displays) (D : List Nat)
    (hD : D ⊆ (family H p ls I d).active) :
    (family H p ls I d).TrialCorrect D
      (Family.strictTrial (ask H p (n := n) I P extra next d) D) := by
  apply (family H p ls I d).strictTrial_correct _ (ask_correct H p ls I P hv extra hc he hs hI
    done hb hprefix hP hE next hn d) _ _ _ D hD
  · exact (assembly H p ls I).strictPlacement_of_rowPlacement
      (oriented_row_placement H p ls I P hv extra hc he hs done hb hprefix hP hE) hd
  · exact StandardNativeOrientedRows.combination H p ls I P hv extra hc he hs done hb hprefix hP hE d
  · intro x hx
    obtain ⟨g,hg⟩ := hbase
    refine ⟨g,?_⟩
    change (((assembly H p ls I).family d).row x).base g
    rwa [(assembly H p ls I).base_eq d hd x hx]

end NspFormalization.StandardNativeStrictRowTrial
