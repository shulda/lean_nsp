import NspFormalization.PacketStateTransport
import NspFormalization.RelativeArityCompactness

namespace NspFormalization.PacketRealClass
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open CoordinateCharts CutGeometry PacketSwaps PacketStateTransport
open FinitaryOwnerTransport NativeSiteRecurrence Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (P : Packet A s) (E : Setoid (X s)) (o : X s)
variable (hfloor : Refines (packetCut P) E)

abbrev coord := NativeBottomFamily.identityCoordinate (A := A) s
abbrev carrier := CutClass E o
abbrev palette := classPalette (StandardSortFactors.selfPalette A s) E o
abbrev clone := classClone (coord (A := A) (s := s)) E o

def root : carrier E o := ⟨o,E.iseqv.refl o⟩

/-- The selected real class contains the mate of each of its points. -/
def mate (x : carrier E o) : carrier E o :=
  ⟨P.mate x.val,E.iseqv.trans x.property (hfloor _ _ (Or.inr rfl))⟩

def packet : Packet (palette (A := A) (s := s) E o) () where
  mate := mate P E o hfloor
  involutive x := Subtype.ext (P.involutive x.val)
  fixed_free x h := P.fixed_free x.val (congrArg Subtype.val h)
  m := P.m
  reads x y := by
    change A.colour s s x.val y.val = P.m ↔ y = mate P E o hfloor x
    exact (P.reads x.val y.val).trans ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

local notation "C" => carrier E o
local notation "B" => palette (A := A) (s := s) E o
local notation "L" => clone (A := A) (s := s) E o
local notation "R" => packet P E o hfloor
local notation "p" => word R (root E o)

/-- The local operations are the actual locally realized ones, not the
    unrestricted list clone of the restricted palette. -/
theorem real_class_transport [Finite S] [DecidableEq S]
    [∀ t r, Finite (A.Colour t r)] [∀ t, Countable (X t)] [Infinite (X s)]
    (hE : ColourInvariant (A.colour s s) E)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hre : RecurrentRanks A) :
    ∃ U : FinitaryImplications.Witness L p (opposite p),
      ∃ V : FinitaryImplications.Witness L (opposite p) p, Conclusion U V := by
  have hcomp := RelativeNativeTransport.class_compact (coord (A := A) (s := s)) E hE o hh
  have htrans := RelativeNativeTransport.class_trans (coord (A := A) (s := s)) E hE o hh
  have hrec := relative_recurrent (coord (A := A) (s := s)) E hE o hn hh hno hre p
  exact rigid_transport (K := L) hcomp htrans p (actual R (root E o)) hrec
    (fun f hf _ => rigid R (root E o) f ((L).preserves 2 f hf))

open TransportQuotient TransportWitnessImage TransportReturns CoordinateForest OrbitAvoidance

/-- The statewise kernel is taken in the actual relative clone. -/
def localCut (b : Bool) : Setoid C where
  r x y := (kernel L p).r (site R (root E o) b x) (site R (root E o) b y)
  iseqv := ⟨fun _ => (kernel L p).iseqv.refl _,(kernel L p).iseqv.symm,(kernel L p).iseqv.trans⟩

theorem local_site_act (g : FinitarySiteTransport.Action L) (b : Bool) (x : C) :
    FinitarySiteTransport.act L p g (site R (root E o) b x) =
      site R (root E o) b (g.val.forward () x) := by
  exact PacketStateTransport.site_act R (root E o) g.val b x

theorem localCut_move (g : FinitarySiteTransport.Action L) (b : Bool) {x y : C}
    (h : (localCut P E o hfloor b).r x y) :
    (localCut P E o hfloor b).r (g.val.forward () x) (g.val.forward () y) := by
  change (kernel L p).r (site R (root E o) b (g.val.forward () x))
    (site R (root E o) b (g.val.forward () y))
  rw [← local_site_act P E o hfloor,← local_site_act P E o hfloor]
  exact largest_invariant g _ _ h

theorem localCut_invariant (ht : (binary L).EdgeTransitive) (b : Bool) :
    ColourInvariant (fun x y : C => A.colour s s x.val y.val) (localCut P E o hfloor b) := by
  intro x y z w hc
  constructor
  · intro h
    obtain ⟨g,hg,he⟩ := ht () () (x,y) (z,w) hc
    have hx : g.forward () x = z := congrArg Prod.fst he
    have hy : g.forward () y = w := congrArg Prod.snd he
    rw [← hx,← hy]
    exact localCut_move P E o hfloor ⟨g,hg⟩ b h
  · intro h
    obtain ⟨g,hg,he⟩ := ht () () (z,w) (x,y) hc.symm
    have hx : g.forward () z = x := congrArg Prod.fst he
    have hy : g.forward () w = y := congrArg Prod.snd he
    rw [← hx,← hy]
    exact localCut_move P E o hfloor ⟨g,hg⟩ b h

theorem local_kernel_read (x y : Domain p) : (kernel L p).r x y ↔
    state x = state y ∧ (localCut P E o hfloor (state x)).r x.val.1 y.val.1 := by
  constructor
  · intro h
    have hs := largest_same_state _ _ h
    refine ⟨hs,?_⟩
    change (kernel L p).r (site R (root E o) (state x) x.val.1) (site R (root E o) (state x) y.val.1)
    rw [site_eq R (root E o) x,hs,site_eq R (root E o) y]
    exact h
  · rintro ⟨hs,h⟩
    change (kernel L p).r (site R (root E o) (state x) x.val.1) (site R (root E o) (state x) y.val.1) at h
    rw [site_eq R (root E o) x,hs,site_eq R (root E o) y] at h
    exact h

variable (ht : (full A).EdgeTransitive) (hE : ColourInvariant (A.colour s s) E)

include ht in
theorem point_align : PointAlign (A.colour s s) := by
  intro x y
  obtain ⟨g,hg⟩ := sort_transitive ht s x y
  exact ⟨⟨g.forward s,g.backward s,g.backward_forward s,g.forward_backward s⟩,hg,g.preserves s s⟩

abbrev localTrans : (binary L).EdgeTransitive :=
  (coord (A := A) (s := s)).class_edge_transitive E o hE ht

/-- Every local invariant kernel is the restriction of one original cut
    refining the parent. -/
def lifted (b : Bool) : Setoid (X s) :=
  liftSetoid (point_align (A := A) (s := s) ht) hE o (localCut P E o hfloor b)
    (localCut_invariant P E o hfloor (localTrans E o ht hE) b)

theorem lifted_invariant (b : Bool) : ColourInvariant (A.colour s s) (lifted P E o hfloor ht hE b) :=
  lift_invariant _ _ _ _ _

theorem lifted_refines (b : Bool) : Refines (lifted P E o hfloor ht hE b) E := fun _ _ h => h.1

theorem lifted_read (b : Bool) (x y : C) :
    (lifted P E o hfloor ht hE b).r x.val y.val ↔ (localCut P E o hfloor b).r x y :=
  lift_restrict _ _ _ _ _ x y

include hE in
/-- An original automorphism either preserves this whole class or
    takes every point of the class outside it. -/
theorem parent_stab_iff (g : Relabelling A) (x : C) :
    E.r (g.forward s x.val) x.val ↔ E.r (g.forward s o) o := by
  have hx := (hE _ _ _ _ (g.preserves s s o x.val)).mpr x.property
  exact ⟨fun h => E.iseqv.trans hx (E.iseqv.trans h (E.iseqv.symm x.property)),
    fun h => E.iseqv.trans (E.iseqv.symm hx) (E.iseqv.trans h x.property)⟩

/-- Stabilizer equality in the actual relative action lifts to equality
    in the full group for the lifted original cuts. -/
theorem lifted_stab (b c : Bool) (x y : C)
    (hs : ∀ a : FinitarySiteTransport.Action L,
      (localCut P E o hfloor b).r (a.val.forward () x) x ↔
      (localCut P E o hfloor c).r (a.val.forward () y) y) :
    ∀ g : Relabelling A,
      (lifted P E o hfloor ht hE b).r (g.forward s x.val) x.val ↔
      (lifted P E o hfloor ht hE c).r (g.forward s y.val) y.val := by
  intro g
  by_cases hg : E.r (g.forward s o) o
  · let Q := coord (A := A) (s := s)
    have he : RelativeSiteRecurrence.cutAct Q E hE g (Quotient.mk E o) = Quotient.mk E o := by
      change Quotient.mk E (Q.actionMap g o) = Quotient.mk E o
      apply Quotient.sound
      have hm := Q.actionMap_eq g o
      change Q.actionMap g o = g.forward s o at hm
      rwa [hm]
    let a := classAction Q E hE o ⟨g,he⟩
    have hx (z : C) : (a.val.forward () z).val = g.forward s z.val := by
      change Q.actionMap g z.val = g.forward s z.val
      exact Q.actionMap_eq g z.val
    rw [← hx x,← hx y,lifted_read,lifted_read]
    exact hs a
  · constructor
    · intro h
      exact (hg ((parent_stab_iff E o hE g x).mp (lifted_refines P E o hfloor ht hE b _ _ h))).elim
    · intro h
      exact (hg ((parent_stab_iff E o hE g y).mp (lifted_refines P E o hfloor ht hE c _ _ h))).elim

/-- The matched values of the opposite-state transport have the same
    stabilizers even after extension to the original real action. -/
theorem matched_lifted_stab {U : FinitaryImplications.Witness L p (opposite p)}
    {V : FinitaryImplications.Witness L (opposite p) p} (h : Conclusion U V)
    (b : Bool) (x y : C)
    (hs : CrossStraight state state
      (Saturated (Quotient.mk (kernel L p)) (Quotient.mk (kernel L (opposite p))) (rel U))
      (site R (root E o) b x) (RelativeNativeTransport.oppositeSite p (site R (root E o) (!b) y))) :
    ∀ g : Relabelling A,
      (lifted P E o hfloor ht hE b).r (g.forward s x.val) x.val ↔
      (lifted P E o hfloor ht hE (!b)).r (g.forward s y.val) y.val := by
  apply lifted_stab P E o hfloor ht hE b (!b) x y
  rcases h with ⟨_,_,_,_,_,_,hstab,_⟩
  intro g
  have he := hstab _ _ hs g
  rw [local_site_act P E o hfloor g b x] at he
  have hm : FinitarySiteTransport.act L (opposite p) g
      (RelativeNativeTransport.oppositeSite p (site R (root E o) (!b) y)) =
      RelativeNativeTransport.oppositeSite p (site R (root E o) (!b) (g.val.forward () y)) := by
    change RelativeNativeTransport.oppositeSite p
      (FinitarySiteTransport.act L p g (site R (root E o) (!b) y)) = _
    rw [local_site_act]
  rw [hm,RelativeNativeTransport.opposite_kernel] at he
  exact he

variable [Finite (A.Colour s s)]

/-- The two statewise local kernels give one and the same original cut
    below the parent. The equality is obtained in the ambient cut chain. -/
theorem common_lifted (hfree : CutChain.ObstructionFree A)
    {U : FinitaryImplications.Witness L p (opposite p)}
    {V : FinitaryImplications.Witness L (opposite p) p} (h : Conclusion U V) :
    lifted P E o hfloor ht hE false = lifted P E o hfloor ht hE true := by
  obtain ⟨e,d,hr,he,hd⟩ := U.first_corner
  have h1 : site R (root E o) false e.1 = (⟨e,Or.inl he⟩ : Domain p) := by
    apply Subtype.ext
    exact Prod.ext rfl (((B).identity_iff _ _ _).mp he)
  have h2 : RelativeNativeTransport.oppositeSite p (site R (root E o) true d.1) =
      (⟨d,Or.inl hd⟩ : Domain (opposite p)) := by
    apply Subtype.ext
    exact Prod.ext rfl (((R).reads _ _).mp hd).symm
  have hs : CrossStraight state state
      (Saturated (Quotient.mk (kernel L p)) (Quotient.mk (kernel L (opposite p))) (rel U))
      (site R (root E o) false e.1) (RelativeNativeTransport.oppositeSite p (site R (root E o) true d.1)) := by
    rw [h1,h2]
    exact ⟨saturation_contains _ _ hr,((state_false _).mpr he).trans ((state_false _).mpr hd).symm⟩
  exact equal_of_matched_stab ht hfree _ _ (lifted_invariant P E o hfloor ht hE false)
    (lifted_invariant P E o hfloor ht hE true) e.1.val d.1.val
    (matched_lifted_stab P E o hfloor ht hE h false e.1 d.1 hs)

omit [Finite (A.Colour s s)] in
/-- Equality of the lifted cuts implies equality of the local kernels. -/
theorem common_local (hc : lifted P E o hfloor ht hE false = lifted P E o hfloor ht hE true) :
    localCut P E o hfloor false = localCut P E o hfloor true := by
  apply Setoid.ext
  intro x y
  rw [← lifted_read P E o hfloor ht hE false,← lifted_read P E o hfloor ht hE true,hc]

/-- The ambient cut used for cancellation. At equality the packet floor
    is necessary; at every other cut the actual common cut is used. -/
def effective : Setoid (X s) := by
  classical
  exact if ∃ x y, (lifted P E o hfloor ht hE false).r x y ∧ x ≠ y then
    lifted P E o hfloor ht hE false else packetCut P

omit [Finite (A.Colour s s)] in
theorem effective_invariant : ColourInvariant (A.colour s s) (effective P E o hfloor ht hE) := by
  classical
  unfold effective
  split
  · exact lifted_invariant P E o hfloor ht hE false
  · exact packetCut_invariant P

omit [Finite (A.Colour s s)] in
theorem effective_refines : Refines (effective P E o hfloor ht hE) E := by
  classical
  unfold effective
  split
  · exact lifted_refines P E o hfloor ht hE false
  · exact hfloor

omit [Finite (A.Colour s s)] in
theorem packet_refines_effective (hfree : CutChain.ObstructionFree A) :
    Refines (packetCut P) (effective P E o hfloor ht hE) := by
  classical
  unfold effective
  split
  · rename_i h
    exact CutChain.matching_least hfree _ _ (packetCut_invariant P)
      (lifted_invariant P E o hfloor ht hE false) (point_align (A := A) (s := s) ht) (packetCut_two P) h
  · exact fun _ _ h => h

/-- Matched local output stabilizers give agreement on a genuine
    original cut, so ambient injectivity can cancel this agreement. -/
theorem effective_read (hfree : CutChain.ObstructionFree A)
    (hc : lifted P E o hfloor ht hE false = lifted P E o hfloor ht hE true)
    (x y : Domain p)
    (hm : ∀ a : FinitarySiteTransport.Action L,
      (kernel L p).r (FinitarySiteTransport.act L p a x) x ↔
      (kernel L p).r (FinitarySiteTransport.act L p a y) y) :
    (effective P E o hfloor ht hE).r x.val.1.val y.val.1.val := by
  have hlocal := common_local P E o hfloor ht hE hc
  have hk (b : Bool) : localCut P E o hfloor b = localCut P E o hfloor false := by
    cases b
    · rfl
    · exact hlocal.symm
  have hs (a : FinitarySiteTransport.Action L) :
      (localCut P E o hfloor false).r (a.val.forward () x.val.1) x.val.1 ↔
      (localCut P E o hfloor false).r (a.val.forward () y.val.1) y.val.1 := by
    have he := hm a
    rw [local_kernel_read P E o hfloor,local_kernel_read P E o hfloor,act_state,act_state] at he
    change (state x = state x ∧ (localCut P E o hfloor (state x)).r (a.val.forward () x.val.1) x.val.1) ↔
      (state y = state y ∧ (localCut P E o hfloor (state y)).r (a.val.forward () y.val.1) y.val.1) at he
    rw [hk (state x),hk (state y)] at he
    simpa only [true_and] using he
  have hst := lifted_stab P E o hfloor ht hE false false x.val.1 y.val.1 hs
  have hread := stab_agrees_or_packet P ht hfree _ (lifted_invariant P E o hfloor ht hE false) _ _ hst
  classical
  unfold effective
  by_cases hn : ∃ a b, (lifted P E o hfloor ht hE false).r a b ∧ a ≠ b
  · rw [ite_eq_left hn]
    exact hread.elim id (CutChain.matching_least hfree _ _ (packetCut_invariant P)
      (lifted_invariant P E o hfloor ht hE false) (point_align (A := A) (s := s) ht) (packetCut_two P) hn _ _)
  · rw [ite_eq_right hn]
    rcases hread with h | h
    · have he : x.val.1.val = y.val.1.val := by by_contra he; exact hn ⟨_,_,h,he⟩
      exact Or.inl he.symm
    · exact h

omit [Finite (A.Colour s s)] in
/-- Unless the parent is itself a packet, a nonuniversal local kernel
    produces a strictly smaller ambient cut. -/
theorem effective_strict (hparent : ¬ Refines E (packetCut P))
    (hproper : TopCuts.Proper (localCut P E o hfloor false)) :
    ¬ Refines E (effective P E o hfloor ht hE) := by
  classical
  unfold effective
  split
  · intro h
    obtain ⟨x,y,hxy⟩ := hproper
    exact hxy ((lifted_read P E o hfloor ht hE false x y).mp
      (h x.val y.val (E.iseqv.trans (E.iseqv.symm x.property) y.property)))
  · exact hparent

omit [Finite (A.Colour s s)] in
/-- The universal case really means that the entire relative kernel
    is exactly equality of its two states. -/
theorem universal_kernel
    (hc : lifted P E o hfloor ht hE false = lifted P E o hfloor ht hE true)
    (hu : ¬ TopCuts.Proper (localCut P E o hfloor false)) (x y : Domain p) :
    (kernel L p).r x y ↔ state x = state y := by
  have h := common_local P E o hfloor ht hE hc
  rw [local_kernel_read P E o hfloor]
  refine ⟨And.left,fun he => ⟨he,?_⟩⟩
  have hall (b : Bool) : localCut P E o hfloor b = localCut P E o hfloor false := by
    cases b
    · rfl
    · exact h.symm
  rw [hall]
  by_contra hn
  exact hu ⟨_,_,hn⟩

omit [Finite (A.Colour s s)] in
theorem effective_floor (hfree : CutChain.ObstructionFree A) :
    TopCuts.AboveFloor A s (effective P E o hfloor ht hE) := by
  intro F hF hm
  have he := CutChain.matching_unique hfree F (packetCut P) hF (packetCut_invariant P)
    (point_align (A := A) (s := s) ht) hm (packetCut_two P)
  rw [he]
  exact packet_refines_effective P E o hfloor ht hE hfree

omit [Finite (A.Colour s s)] in
/-- Strict descent from the parent implies a genuinely infinite ambient
    quotient in the nonhard branch, including when the parent is universal. -/
theorem effective_infinite [Infinite (X s)] (hfree : CutChain.ObstructionFree A)
    (hparent : ¬ Refines E (packetCut P)) (hproper : TopCuts.Proper (localCut P E o hfloor false)) :
    Infinite (Quotient (effective P E o hfloor ht hE)) := by
  apply TopCuts.proper_quotient_infinite hfree (point_align (A := A) (s := s) ht) _ (effective_invariant P E o hfloor ht hE)
  by_contra hn
  apply effective_strict P E o hfloor ht hE hparent hproper
  intro x y _
  by_contra h
  exact hn ⟨x,y,h⟩

end
end NspFormalization.PacketRealClass

namespace NspFormalization.PacketRealClass
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open CoordinateCharts CutGeometry PacketSwaps PacketStateTransport
open FinitaryOwnerTransport NativeSiteRecurrence Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (P : Packet A s) (E : Setoid (X s)) (o : X s)
variable (hfloor : Refines (packetCut P) E)
variable [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)]
variable [∀ t, Countable (X t)] [Infinite (X s)]
variable (hE : ColourInvariant (A.colour s s) E)
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hre : RecurrentRanks A)
local notation "L" => clone (A := A) (s := s) E o
local notation "p" => word (packet P E o hfloor) (root E o)
local notation "ht" => full_edge_transitive hh
local notation "D" => effective P E o hfloor ht hE

include hn hno hre in
/-- The common cut, genuine opposite transport witnesses and effective
    readback are available together in each actual real class. -/
theorem native_relative_transport :
    ∃ U : FinitaryImplications.Witness L p (opposite p),
      ∃ V : FinitaryImplications.Witness L (opposite p) p, Conclusion U V ∧
        lifted P E o hfloor ht hE false = lifted P E o hfloor ht hE true ∧
        ∀ x y : Domain p,
          (∀ a : FinitarySiteTransport.Action L,
            (kernel L p).r (FinitarySiteTransport.act L p a x) x ↔
            (kernel L p).r (FinitarySiteTransport.act L p a y) y) → (D).r x.val.1.val y.val.1.val := by
  obtain ⟨U,V,htr⟩ := real_class_transport P E o hfloor hE hn hh hno hre
  let hfree := StandardNonhard.obstructionFree hno hh
  have hc := common_lifted P E o hfloor ht hE hfree htr
  exact ⟨U,V,htr,hc,effective_read P E o hfloor ht hE hfree hc⟩

end
end NspFormalization.PacketRealClass
