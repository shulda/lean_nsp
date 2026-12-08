import NspFormalization.InactiveNativeTransport
import NspFormalization.InactiveSupportReadout
import NspFormalization.TransportSupportCancellation

namespace NspFormalization.InactiveCommonPattern
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open FinitaryOwnerTransport OwnerSiteOrbit NativeInactiveSites NativeBottomFamily
open OwnerSupportStabilizers CanonicalCutOperations NativeSiteRecurrence Cslib.Complexity
open RelativeNativeTransport InactiveSupportReadout InactiveNativeTransport
open TransportSupportCancellation TransportQuotient
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {p : Word A} {Q : Projection p} {D : Cuts Q}
local notation "K" => unrestrictedClone A

variable (L : Bool → Pattern Q D)

/-- The state tag selects which original pattern supplied the readout.
    The coordinate itself keeps its actual canonical type. -/
abbrev Index := Σ b : Bool, Fin (L b).size

def slotRead (i : Index L) : SlotRead Q D := (L i.1).read i.2

abbrev Coord (i : Index L) := (pick (slotRead L i).kind.val).Point

def read (i : Index L) (x : Q.Sites) : Coord L i := (slotRead L i).read x

theorem kernelOn_iff (b : Bool) (x y : Q.Sites) :
    KernelOn (read L) (fun i => i.1 = b) x y ↔ Agrees (L b) x y := by
  constructor
  · intro h i
    exact h ⟨b,i⟩ rfl
  · intro h i hi
    rcases i with ⟨c,j⟩
    change c = b at hi
    subst c
    exact h j

/-- The genuine first-projecting list operation and all of its actual
    typed injections instantiate the existing padding argument. -/
def padding (hp : Nonempty (Test p)) (htrans : (full A).EdgeTransitive)
    (hL : ∀ b, HasPattern (L b) b)
    (f : Operation X 2) (hf : ListPreserving A f) (hfirst : FirstChoice K p f hf)
    (hinj : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f)) :
    Padding (Q.siteState K) (Q.siteKernel K) (read L) (fun b i => i.1 = b) where
  combine := ownerCombine Q f hf
  coord i ab := induced (pick (slotRead L i).kind.val) f (two ab.1 ab.2)
  injective i := by
    intro a b h
    have he := hinj (slotRead L i).kind h
    exact Prod.ext (congrFun he 0) (by simpa only [two_one] using congrFun he 1)
  first_state := owner_first Q f hf hfirst
  reads i a x := by
    change (slotRead L i).read (siteOp Q f hf (two a x)) =
      induced (pick (slotRead L i).kind.val) f (two ((slotRead L i).read a) ((slotRead L i).read x))
    rw [(slotRead L i).read_op htrans hf]
    congr 1
    funext j
    rcases fin2_cases j with rfl | rfl <;> simp only [two_zero,two_one]
  preserved := owner_preserved Q f hf
  kernel b x y hx hy := (hL b x y hx hy).trans (kernelOn_iff L b x y).symm
  onto := owner_onto Q hp

/-- The same readout pattern describes the actual kernel on the whole
    two-state domain, with the state bit retained. -/
def CommonKernel (R : Pattern Q D) : Prop :=
    ∀ x y : Q.Sites, (Q.siteKernel K).r x y ↔ Q.siteState K x = Q.siteState K y ∧ Agrees R x y

theorem common_of_padding (hp : Nonempty (Test p)) (htrans : (full A).EdgeTransitive)
    (hL : ∀ b, HasPattern (L b) b)
    (f : Operation X 2) (hf : ListPreserving A f) (hfirst : FirstChoice K p f hf)
    (hinj : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f)) (b : Bool) :
    CommonKernel (L b) := by
  intro x y
  have he := common_kernel (padding L hp htrans hL f hf hfirst hinj)
    (fun x y h => largest_same_state (act := Q.siteAct K) (ops := Q.siteOps K) (s := Q.siteState K) x y h) b x y
  exact he.trans (and_congr_right (fun _ => kernelOn_iff L b x y))

variable [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)] [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hre : RecurrentRanks A)
variable (p : Word A)
variable (hfirst : Inactive (fun t => chooseData t hh hno) p.first)
variable (hsecond : Inactive (fun t => chooseData t hh hno) p.second)
variable (hs : Infinite (X p.s)) (ht : Infinite (X p.t))
local notation "NQ" => selectedProjection hh hno p hfirst hsecond
local notation "ND" => selectedCuts hh hno p hfirst hsecond hs ht
local notation "htrans" => full_edge_transitive hh
local notation "hfree" => StandardNonhard.obstructionFree hno hh

include hn hre in
/-- Both original state patterns become global. Each remains irredundant
    on the state from which it was obtained. No abstract readout or
    projecting-injection assumption is left. -/
theorem selected_common (hp : Nonempty (Test p)) (rigid : ¬ MixedConstant K p) :
    ∃ L : Bool → Pattern NQ ND, (∀ b, CommonKernel (L b)) ∧
      ∀ b x, (NQ).siteState K x = b → ∀ i j : Fin (L b).size, i ≠ j →
        ¬ supportPoint (L b) htrans hfree x i ≤ supportPoint (L b) htrans hfree x j := by
  have hpat (b : Bool) : ∃ L : Pattern NQ ND, HasPattern L b ∧
      ∀ x, (NQ).siteState K x = b → ∀ i j : Fin L.size, i ≠ j →
        ¬ supportPoint L htrans hfree x i ≤ supportPoint L htrans hfree x j := by
    obtain ⟨x,hx⟩ := owner_onto NQ hp b
    exact selected_pattern hn hh hno hre p hfirst hsecond hs ht (⟨x,hx⟩ : StateFibre NQ b)
  choose L hL hind using hpat
  obtain ⟨f,hf,_,hproj,_,hinj⟩ := native_injection NQ hh hno hre hp rigid
  exact ⟨L,common_of_padding L hp htrans hL f hf hproj hinj,hind⟩

end
end NspFormalization.InactiveCommonPattern

namespace NspFormalization.InactiveCommonPattern
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open InactiveSupportReadout InactiveNativeTransport RelativeSupportOrbits NativeInactiveSites NativeBottomFamily
open NativeSiteRecurrence Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {p : Word A} {Q : Projection p} {D : Cuts Q}
variable [∀ t r, Finite (A.Colour t r)]
variable (htrans : (full A).EdgeTransitive) (hfree : CutChain.ObstructionFree A)
local notation "P" => Point A htrans hfree
local instance : PartialOrder P := OwnerSiteCoarsening.instPartialOrderPointOfFiniteColour htrans hfree
local notation "W" => OwnerSiteCoarsening.action htrans hfree
local notation "K" => unrestrictedClone A

variable (L M : Pattern Q D)
local notation "pts" => (fun R => supportPoint R htrans hfree)

def IrredundantAt (R : Pattern Q D) (x : Q.Sites) : Prop :=
  ∀ i j : Fin R.size, i ≠ j → ¬ pts R x i ≤ pts R x j

def Matched (x y : Q.Sites) : Prop :=
  ∀ g : Relabelling A, (Q.siteKernel K).r (move Q g x) x ↔ (Q.siteKernel K).r (move Q g y) y

omit [∀ t r, Finite (A.Colour t r)] in
/-- The state bit is fixed by all relabellings, hence the actual kernel
    stabilizer is exactly the pointwise stabilizer of the support. -/
theorem pattern_stabilizer (common : CommonKernel L) (x : Q.Sites) (g : Relabelling A) :
    (Q.siteKernel K).r (move Q g x) x ↔ ((W).act g Point.root = Point.root ∧
      ∀ i, (W).act g (pts L x i) = pts L x i) := by
  rw [common,agrees_iff_points L htrans hfree,move_state,act_root]
  simp only [true_and]
  constructor <;> intro h i
  · exact (supportPoint_move L htrans hfree g x i).symm.trans (h i)
  · exact (supportPoint_move L htrans hfree g x i).trans (h i)

theorem strict_root (x : Q.Sites) (i : Fin L.size) : pts L x i < Point.root :=
  lt_of_le_of_ne (by trivial) (supportPoint_nonroot L htrans hfree x i)

theorem irredundant_move (g : Relabelling A) (x : Q.Sites)
    (red : IrredundantAt htrans hfree L x) : IrredundantAt htrans hfree L (move Q g x) := by
  intro i j hne h
  change supportPoint L htrans hfree (move Q g x) i ≤ supportPoint L htrans hfree (move Q g x) j at h
  rw [supportPoint_move,supportPoint_move] at h
  exact red i j hne ((order_move htrans hfree g _ _).mp h)

theorem irredundant_state (x y : Q.Sites) (same : Q.siteState K x = Q.siteState K y)
    (red : IrredundantAt htrans hfree L x) : IrredundantAt htrans hfree L y := by
  let b := Q.siteState K x
  obtain ⟨g,hg⟩ := fibre_transitive Q htrans b ⟨x,rfl⟩ ⟨y,same.symm⟩
  have he : move Q g x = y := congrArg Subtype.val hg
  rw [← he]
  exact irredundant_move htrans hfree L g x red

variable [Finite S] [DecidableEq S] [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include hn hh hno in
/-- Recover the least support at a matched site even if the comparison
    pattern has not yet been shown irredundant there. -/
theorem matched_subset (hL : CommonKernel L) (hM : CommonKernel M)
    (x y : Q.Sites) (red : IrredundantAt htrans hfree L x) (hmatch : Matched x y) :
    Set.range (pts L x) ⊆ Set.range (pts M y) := by
  apply RelativePatternPackaging.support_subset htrans hfree hn hh hno Point.root
    (pts L x) (pts M y) (strict_root htrans hfree L x) (strict_root htrans hfree M y) red
  intro g
  exact (pattern_stabilizer htrans hfree L hL x g).symm.trans
    ((hmatch g).trans (pattern_stabilizer htrans hfree M hM y g))

include hn hh hno in
theorem matched_equal (hL : CommonKernel L) (hM : CommonKernel M)
    (x y : Q.Sites) (redL : IrredundantAt htrans hfree L x) (redM : IrredundantAt htrans hfree M y)
    (hmatch : Matched x y) : Set.range (pts L x) = Set.range (pts M y) :=
  Set.Subset.antisymm (matched_subset htrans hfree L M hn hh hno hL hM x y redL hmatch)
    (matched_subset htrans hfree M L hn hh hno hM hL y x redM (fun g => (hmatch g).symm))

include hn hh hno in
/-- Matching the two least supports forces equal length; the first
    common pattern therefore remains irredundant on the other state. -/
theorem reduced_common (hL : CommonKernel L) (hM : CommonKernel M)
    (x y : Q.Sites) (redL : IrredundantAt htrans hfree L x) (redM : IrredundantAt htrans hfree M y)
    (hmatch : Matched x y) : L.size = M.size ∧ IrredundantAt htrans hfree L y := by
  have he := matched_equal htrans hfree L M hn hh hno hL hM x y redL redM hmatch
  have hsize := size_eq_of_range_eq (pts L x) (pts M y) (antichain_injective _ redL) (antichain_injective _ redM) he
  have sub := matched_subset htrans hfree M L hn hh hno hM hL y y redM (fun _ => Iff.rfl)
  exact ⟨hsize,(antichain_of_cover (pts M y) (pts L y) redM hsize.symm sub).2⟩

include hn hh hno in
/-- For at most two support positions, a matched pair has identical
    ordered values or one simultaneous reversal. -/
theorem matched_ordered (common : CommonKernel L) (x y : Q.Sites)
    (redx : IrredundantAt htrans hfree L x) (redy : IrredundantAt htrans hfree L y)
    (hmatch : Matched x y) : Agrees L x y ∨
      (L.size = 2 ∧ ∀ i, pts L x i = pts L y (reverseIndex i)) := by
  have he := matched_equal htrans hfree L L hn hh hno common common x y redx redy hmatch
  rcases ordered_compare (pts L x) (pts L y) L.small (antichain_injective _ redx) he with h | h
  · exact Or.inl ((agrees_iff_points L htrans hfree x y).mpr h)
  · exact Or.inr h

end
end NspFormalization.InactiveCommonPattern

namespace NspFormalization.InactiveCommonPattern
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
open OwnerSupportStabilizers OwnerSiteCoarsening OwnerSiteOrbit
open FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations
open InactiveSupportReadout InactiveNativeTransport RelativeSupportOrbits NativeInactiveSites NativeBottomFamily
open NativeSiteRecurrence RelativeNativeTransport Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)] [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hre : RecurrentRanks A)
variable (p : Word A)
variable (hfirst : Inactive (fun t => chooseData t hh hno) p.first)
variable (hsecond : Inactive (fun t => chooseData t hh hno) p.second)
variable (hs : Infinite (X p.s)) (ht : Infinite (X p.t))
local notation "Q" => selectedProjection hh hno p hfirst hsecond
local notation "D" => selectedCuts hh hno p hfirst hsecond hs ht
local notation "tr" => full_edge_transitive hh
local notation "free" => StandardNonhard.obstructionFree hno hh
local notation "K" => unrestrictedClone A

include hn hre in
/-- One common pattern is irredundant on the entire original projected
    domain. An actual matched cross-state pair has the same ordered
    values or one simultaneous reversal. -/
theorem selected_reduced_common (hp : Nonempty (Test p)) (rigid : ¬ MixedConstant K p) :
    ∃ L : Pattern Q D, CommonKernel L ∧ (∀ x, IrredundantAt tr free L x) ∧
      ∃ x y : (Q).Sites, (Q).siteState K x = false ∧ (Q).siteState K y = true ∧
        Matched x y ∧ (Agrees L x y ∨
          (L.size = 2 ∧ ∀ i, supportPoint L tr free x i = supportPoint L tr free y (reverseIndex i))) := by
  obtain ⟨Ls,hL,hred⟩ := selected_common hn hh hno hre p hfirst hsecond hs ht hp rigid
  obtain ⟨U,V,hUV⟩ := InactiveNativeTransport.native_transport Q hn hh hno hre hp rigid hs ht
  obtain ⟨x,y,hx,hy,hmatch⟩ := matched_stabilizers Q hUV false
  have hy' : (Q).siteState K y = true := hy
  let L := Ls false
  let M := Ls true
  have redx : IrredundantAt tr free L x := hred false x hx
  have redyM : IrredundantAt tr free M y := hred true y hy'
  have redy : IrredundantAt tr free L y := (reduced_common tr free L M hn hh hno (hL false) (hL true) x y redx redyM hmatch).2
  refine ⟨L,hL false,?_,x,y,hx,hy',hmatch,matched_ordered tr free L hn hh hno (hL false) x y redx redy hmatch⟩
  intro z
  cases hz : (Q).siteState K z
  · exact hred false z hz
  · exact irredundant_state tr free L y z (hy'.trans hz.symm) redy

end
end NspFormalization.InactiveCommonPattern
