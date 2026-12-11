import NspFormalization.PacketUniformMinority
import NspFormalization.PacketNativeActive
import NspFormalization.ProjectedVisibleAncestorPair

namespace NspFormalization.ProjectedPacketUniformMinority
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open TernaryObstructionTransport CanonicalCutOperations ActualCutForest
open CoordinateCharts CutGeometry PacketSwaps PacketStateTransport
open FinitaryOwnerTransport NativeSiteRecurrence Cslib.Complexity
open BooleanTerms PacketRelativeEnhancement DirectedWalks AlternatingWalks
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

private theorem lift_walk {s : S} {E : Setoid (X s)} {o : X s}
    {R : X s → X s → Prop} (hR : ∀ a b, R a b → E.r a b)
    {a b : X s} {n : Nat} (h : Directed R a n b) (ha : E.r o a) :
    ∃ hb : E.r o b, Directed (fun x y : CutClass E o => R x.val y.val) ⟨a,ha⟩ n ⟨b,hb⟩ := by
  induction h with
  | nil => exact ⟨ha,.nil _⟩
  | @cons a z b n haz _ ih =>
    obtain ⟨hb,hw⟩ := ih (E.iseqv.trans ha (hR a z haz))
    exact ⟨hb,.cons haz hw⟩

variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hret : ∀ s (r : A.Colour s s), (∃ x y : X s, A.colour s s x y = r) →
  TransversalRecurrence.Returns (fun x y : X s => A.colour s s x y = r))

include hh hret in
/-- Return in the real class with the original first-endpoint colour. -/
theorem real_class_return {s : S} (E : Setoid (X s))
    (hE : ColourInvariant (A.colour s s) E) (o : X s) (x y : CutClass E o) :
    ∃ n, Directed (fun a b : CutClass E o => A.colour s s a.val b.val = A.colour s s x.val y.val) y n x := by
  let r := A.colour s s x.val y.val
  obtain ⟨a,n,hn,hwalk⟩ := hret s r ⟨x.val,y.val,rfl⟩
  cases hwalk with
  | nil => omega
  | @cons _ b _ m hab hw =>
    obtain ⟨g,_,hg⟩ := full_edge_transitive hh s s (a,b) (x.val,y.val) hab
    have hx : g.forward s a = x.val := congrArg Prod.fst hg
    have hy : g.forward s b = y.val := congrArg Prod.snd hg
    have hback : Directed (fun a b => A.colour s s a b = r) y.val m x.val := by
      simpa only [hx,hy] using hw.map (g.forward s) (fun u v h => (g.preserves s s u v).trans h)
    have he (u v : X s) (h : A.colour s s u v = r) : E.r u v :=
      (hE _ _ _ _ h).mpr (E.iseqv.trans (E.iseqv.symm x.property) y.property)
    obtain ⟨_,hback'⟩ := lift_walk he hback y.property
    exact ⟨m,hback'⟩

variable {s : S} (P : Packet A s) (o : X s) (E : Setoid (X s))
variable (hE : ColourInvariant (A.colour s s) E) (hfloor : Refines (packetCut P) E)

include hh hret hE in
/-- The state sites are equivariantly determined by their first endpoint,
    so no mixed normality premise is needed for relative recurrence. -/
theorem packet_class_recurrent :
    Recurrent (PacketRealClass.clone (A := A) (s := s) E o)
      (word (PacketRealClass.packet P E o hfloor) (PacketRealClass.root E o)) := by
  let R := PacketRealClass.packet P E o hfloor
  let z := PacketRealClass.root E o
  let L := PacketRealClass.clone (A := A) (s := s) E o
  let Q := NativeBottomFamily.identityCoordinate (A := A) s
  have ht := RelativeNativeTransport.class_trans Q E hE o hh
  intro x y he
  obtain ⟨n,hw⟩ := real_class_return hh hret E hE o x.val.1 y.val.1
  let out (a : CutClass E o) := (site R z (state x) a).val
  have hx : out x.val.1 = x.val := congrArg Subtype.val (site_eq R z x)
  have hy : out y.val.1 = y.val := by
    change (site R z (state x) y.val.1).val = y.val
    rw [he]
    exact congrArg Subtype.val (site_eq R z y)
  have hstep (a b : CutClass E o) (hc : A.colour s s a.val b.val = A.colour s s x.val.1.val y.val.1.val) :
      PairOrbit (fun g : Action L => mapEdge g.val) x.val y.val (out a) (out b) := by
    obtain ⟨g,hg,hmap⟩ := ht () () (x.val.1,y.val.1) (a,b) hc.symm
    have ha : g.forward () x.val.1 = a := congrArg Prod.fst hmap
    have hb : g.forward () y.val.1 = b := congrArg Prod.snd hmap
    refine ⟨⟨g,hg⟩, ?_, ?_⟩
    · change mapEdge g x.val = (site R z (state x) a).val
      rw [← hx]
      change (act L (word R z) ⟨g,hg⟩ (site R z (state x) x.val.1)).val = _
      exact congrArg Subtype.val ((PacketRealClass.local_site_act P E o hfloor ⟨g,hg⟩ (state x) x.val.1).trans
        (congrArg (site R z (state x)) ha))
    · change mapEdge g y.val = (site R z (state x) b).val
      rw [← hy]
      change (act L (word R z) ⟨g,hg⟩ (site R z (state x) y.val.1)).val = _
      exact congrArg Subtype.val ((PacketRealClass.local_site_act P E o hfloor ⟨g,hg⟩ (state x) y.val.1).trans
        (congrArg (site R z (state x)) hb))
  exact ⟨n,by simpa only [hx,hy] using hw.map out hstep⟩

variable [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)]
variable [∀ t, Countable (X t)] [Infinite (X s)]
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include hh hno hret in
/-- The induction step uses only actual smaller original invariant cuts. -/
theorem class_step (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (hfloor : Refines (packetCut P) E)
    (lower : ∀ D : Setoid (X s), ColourInvariant (A.colour s s) D →
      Refines (packetCut P) D → Refines D E → ¬ Refines E D →
      ClassRule P o D minority) : ClassRule P o E minority := by
  classical
  have hbase := packet_rule P o hh hno
  by_cases hbottom : Refines E (packetCut P)
  · obtain ⟨f,hf,hpin,hbits⟩ := hbase
    exact ⟨f,hf,hpin,fun z hz => hbits z (fun i => hbottom _ _ (hz i))⟩
  let ht := full_edge_transitive hh
  let hfree := StandardNonhard.obstructionFree hno hh
  have hrec := packet_class_recurrent hh hret P o E hE hfloor
  let Q := NativeBottomFamily.identityCoordinate (A := A) s
  let R := PacketRealClass.packet P E o hfloor
  let z := PacketRealClass.root E o
  let L := PacketRealClass.clone (A := A) (s := s) E o
  let p := word R z
  have hcomp := RelativeNativeTransport.class_compact Q E hE o hh
  have htrans := RelativeNativeTransport.class_trans Q E hE o hh
  obtain ⟨U,V,htr⟩ := rigid_transport (K := L) hcomp htrans p (actual R z) hrec
    (fun f hf _ => rigid R z f (L.preserves 2 f hf))
  have hcommon := PacketRealClass.common_lifted P E o hfloor ht hE hfree htr
  have hread := PacketRealClass.effective_read P E o hfloor ht hE hfree hcommon
  by_cases hp : TopCuts.Proper (PacketRealClass.localCut P E o hfloor false)
  · let D := PacketRealClass.effective P E o hfloor ht hE
    have hD := PacketRealClass.effective_invariant P E o hfloor ht hE
    have hDE := PacketRealClass.effective_refines P E o hfloor ht hE
    have hPD := PacketRealClass.packet_refines_effective P E o hfloor ht hE hfree
    have hstrict := PacketRealClass.effective_strict P E o hfloor ht hE hbottom hp
    have hiD := PacketRealClass.effective_infinite P E o hfloor ht hE hfree hbottom hp
    have habove := PacketRealClass.effective_floor P E o hfloor ht hE hfree
    have hproper : TopCuts.Proper D := by
      by_contra hall
      apply hstrict
      intro x y _
      by_contra hxy
      exact hall ⟨x,y,hxy⟩
    have hsmall := lower D hD hPD hDE hstrict
    have hactual := actual (PacketRealClass.packet P E o hfloor) (PacketRealClass.root E o)
    obtain ⟨j,hj,hc,hi,_⟩ := NativeBottomFamily.common_of_recurrentRanks hh hno (recurrentRanks_of_self hret)
    obtain ⟨f,hf,hproj,hfi⟩ := PacketPinAlignment.projecting_common P o hj hc hi
    apply class_rule_of_alignment P o E hE hh hfloor D hD minority minority_idempotent hsmall
    intro _ M hM t htM
    exact family_alignment P E o hE D hD habove hproper hiD ht hfree hread htrans
      hactual hrec U V hf hproj hfi minority M hM t htM
  · apply class_rule_of_universal P o E hE hfloor _ minority hbase
    intro x y hxy
    exact (PacketRealClass.universal_kernel P E o hfloor ht hE hcommon hp x y).mpr hxy

include hh hno hret in
/-- Finite cut-height induction produces one actual ambient minority
    operation on every real class above the packet floor. -/
theorem class_minority : ∀ E : Setoid (X s),
    ColourInvariant (A.colour s s) E → Refines (packetCut P) E →
    ClassRule P o E minority := by
  classical
  have main : ∀ n : Nat, ∀ E : Setoid (X s),
      (RelativeResetDriver.cutColours (A := A) s E).card = n →
      ColourInvariant (A.colour s s) E → Refines (packetCut P) E →
      ClassRule P o E minority := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro E hcard hE hfloor
      apply class_step hh hret P o hno E hE hfloor
      intro D hD hPD hDE hstrict
      have hlt := RelativeResetDriver.strict_rank (A := A) s hD hDE hstrict
      rw [hcard] at hlt
      exact ih _ hlt D rfl hD hPD
  intro E hE hfloor
  exact main _ E rfl hE hfloor

include hh hno hret in
/-- The whole sort is the class of its universal cut. The resulting
    operation is a real sorted polymorphism with the global e/m table. -/
theorem native_uniform_minority : ∃ f : Operation X 3, ListPreserving A f ∧
    ∀ z : Triple (word P o), Hits (word P o) minority f z := by
  let E : Setoid (X s) := ⟨fun _ _ => True,⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩⟩
  have hE : ColourInvariant (A.colour s s) E := fun _ _ _ _ _ => Iff.rfl
  obtain ⟨f,hf,_,hbits⟩ := class_minority hh hret P o hno E hE (fun _ _ _ => trivial)
  exact ⟨f,hf,fun z => hbits z (fun _ => trivial)⟩

end
end NspFormalization.ProjectedPacketUniformMinority

namespace NspFormalization.ProjectedPacketUniformMinority
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open TernaryObstructionTransport PacketSwaps BooleanTerms
open NativeBottomFamily NativeInactiveSites NativeSiteRecurrence Cslib.Complexity
open PacketActivePairs
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)]
variable [∀ t, Countable (X t)]
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hret : ∀ s (r : A.Colour s s), (∃ x y : X s, A.colour s s x y = r) →
  TransversalRecurrence.Returns (fun x y : X s => A.colour s s x y = r))
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include hh hret hno in
/-- Self-colour returns suffice for the actual ambient phase minority. -/
theorem exists_uniform : ExistsUniform A := by
  intro s hs P
  let : Infinite (X s) := hs
  let o : X s := Classical.choice (inferInstance : Nonempty (X s))
  obtain ⟨f,hf,hbits⟩ := native_uniform_minority hh hret P o hno
  exact ⟨f,hf,uniform_of_hits P o hbits⟩

end
end NspFormalization.ProjectedPacketUniformMinority

namespace NspFormalization.ProjectedPacketUniformMinority
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open NativeBottomFamily NativeInactiveSites Cslib.Complexity
open AgeExtensionSchedule HierarchicalCopiedAge HierarchicalRankCoverage
open SafeBandProjectedAge (Scheme Copy copyLanguage copy_finite projected_finite)
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable {n : (allHierarchy hom normal nonhard).Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable (ha : ExactAge (allHierarchy hom normal nonhard) P M)
variable (homM : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette I)
local instance copiedSortFinite : Finite (Copy P) := copy_finite P
local instance copiedColourFinite (c e : Copy P) : Finite (M.palette.Colour c e) := projected_finite c.1 e.1
variable [∀ c, Countable (M.Point c)]
local notation "H" => allHierarchy hom normal nonhard
local notation "hnoM" => HierarchicalListReduction.projected_nonhard H P M ha

include ha homM in
/-- Uniform packet minority on the full copied palette, rather than only
    on an auxiliary one-sort comparison clone. -/
theorem full_uniform : PacketActivePairs.ExistsUniform M.palette :=
  exists_uniform homM (all_recurrent hom normal nonhard P M ha) hnoM

include ha homM in
/-- Actual cyclic seed whenever a colour is active at an infinite left
    endpoint of the copied palette. -/
theorem cyclic_of_left_active (p : Word M.palette) (hs : Infinite (M.Point p.s))
    (hact : ¬ LeftInactive (fun c => chooseData c homM hnoM) p.first ∨
      ¬ LeftInactive (fun c => chooseData c homM hnoM) p.second) :
    RelativeNativeTransport.CyclicTable (unrestrictedClone M.palette) p :=
  PacketActivePairs.selected_left (fun c => chooseData c homM hnoM) p hs (full_edge_transitive homM)
    (StandardNonhard.obstructionFree hnoM homM).noNAE (full_uniform P M ha homM) hact

include ha homM in
/-- Actual cyclic seed whenever a colour is active at an infinite right
    endpoint of the copied palette. -/
theorem cyclic_of_right_active (p : Word M.palette) (hp : Nonempty (Test p))
    (hs : Infinite (M.Point p.t))
    (hact : ¬ RightInactive (fun c => chooseData c homM hnoM) p.first ∨
      ¬ RightInactive (fun c => chooseData c homM hnoM) p.second) :
    RelativeNativeTransport.CyclicTable (unrestrictedClone M.palette) p :=
  PacketActivePairs.selected_right (fun c => chooseData c homM hnoM) p hp hs (full_edge_transitive homM)
    (StandardNonhard.obstructionFree hnoM homM).noNAE (full_uniform P M ha homM) hact

include ha homM in
/-- Every realized active pair with infinite endpoint sorts has its
    ambient seed, with no global projected-normality premise. -/
theorem cyclic_of_active (p : Word M.palette) (hp : Nonempty (Test p))
    (hs : Infinite (M.Point p.s)) (ht : Infinite (M.Point p.t))
    (hact : ¬ Inactive (fun c => chooseData c homM hnoM) p.first ∨
      ¬ Inactive (fun c => chooseData c homM hnoM) p.second) :
    RelativeNativeTransport.CyclicTable (unrestrictedClone M.palette) p :=
  PacketActivePairs.native_active homM hnoM p hp hs ht (full_uniform P M ha homM) hact

end
end NspFormalization.ProjectedPacketUniformMinority
