import NspFormalization.StandardNativeStrictRowTrial
import NspFormalization.StandardStrictChildController

namespace NspFormalization.StandardNativeStrictChild

open BinaryExtraction Cslib.Complexity HierarchicalProjectionReadout
open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardNativeRowFamily hiding assembly family
open StandardNativeOrientedAssembly (assembly family)
open StandardNativeDisplayUniformOrientation (sortDirection)
open StandardNativeOrientedQueries (orientedNext)
open StandardRowStateSize (ChildState)
open StandardProtectedLevelMotion (config)
open StandardWindowAudit (Protected ProtectedRel)
open StandardParentQueries (Values)
open RowSearch

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable [∀ s, Nonempty (X s)] [Nonempty (Sigma X)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable {n : Nat} (ls : Fin n → Level (A := A))
variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
variable (P : Packet A) (hv : valid (n+1) (P.1 ++ P.2) = true) (extra : Input A)
variable (hc : valid n (StandardParentQueries.relaxed (levelScope H p) P ++ extra) = true)
variable (he : ∀ a ∈ tags extra, a ∈ tags (StandardParentQueries.original P))
variable (done : List (Level (A := A))) (hb : ∀ q ∈ done, StandardHierarchyPrefix.Before q p)
variable (hprefix : ∀ i, ls i ∈ done)
variable (hP : Protected (done.map (config H)) P)
variable (hE : ∀ b ∈ extra.map Cslib.Logic.PL.Constraint.rel, ProtectedRel ((p :: done).map (config H)) b)
variable (next : Packet A → Bool)
variable (hn : ∀ J : Packet A, next J = true ↔
  J.1 ++ J.2 ∈ StandardIndexedCertificate.problem (mask H (prepend p ls)))

local notation "raw" =>
  StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra
local notation "readNext" => orientedNext (sortDirection H p) raw next

include hv hc he hb hprefix hP hE hn in
/-- The complete child controller can use the strict scan with the existing
    window packet, restart loop and final-order compiler. -/
theorem solve_correct
    (hl : ∀ I, ChildState raw I → valid (n+2) (I.1 ++ I.2) = true →
      StandardChildController.LocalContracts (assembly H p ls) I n readNext)
    (hvalid : valid (n+1) (raw.1 ++ raw.2) = true) :
    StandardStrictChildController.solve n readNext raw = true ↔
      ∃ g, (assembly H p ls (StandardRowState.initial raw)).Full g := by
  apply StandardStrictChildController.solve_correct _ _ _ (assembly H p ls) hl _ hvalid
  intro I hs hI hbase d hd
  have hm := (hl I hs hI).matchKeys.2 d hd
  let D := StandardStrictChildController.blocks I d
  have hd' : D ⊆ (family H p ls I d).active := by
    intro x hx
    change x ∈ ((assembly H p ls I).family d).active
    rw [hm]
    exact List.mem_dedup.mp hx
  exact StandardNativeStrictRowTrial.native_trial_correct H p ls I P hv extra hc he hs hI done hb
    hprefix hP hE next hn hbase d hd D hd'

omit [∀ s, Nonempty (X s)] [Nonempty (Sigma X)] in
/-- One complete display trial calls the next-level row solver quadratically
    many times in the number of distinct child blocks. -/
theorem display_calls (I : Packet A) (d : Nat) :
    let D := StandardStrictChildController.blocks I d
    (Family.strictTrial (StandardStrictChildController.test n readNext I d) D).calls
      ≤ (D.length+1)*D.length + D.length :=
  Family.strictTrial_calls _ _

end NspFormalization.StandardNativeStrictChild
