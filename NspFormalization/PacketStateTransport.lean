import NspFormalization.RelativeNativeTransport
import NspFormalization.TopCuts

namespace NspFormalization.PacketStateTransport
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open PacketSwaps CutGeometry TransportReturns TransportQuotient TransportWitnessImage
open CoordinateForest OrbitAvoidance
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X} {s : S}
variable (P : Packet A s)

/-- The two internal states are actual equality and actual mate edges. -/
def word (o : X s) : Word A where
  s := s
  t := s
  first := A.identity s
  second := P.m
  distinct h := P.fixed_free o ((P.reads o o).mp (((A.identity_iff s o o).mpr rfl).trans h)).symm

variable (o : X s)
local notation "p" => word P o
local notation "K" => unrestrictedClone A

def site (b : Bool) (x : X s) : Domain p :=
  ⟨(x,if b then P.mate x else x),by
    cases b
    · exact Or.inl ((A.identity_iff _ _ _).mpr rfl)
    · exact Or.inr ((P.reads _ _).mpr rfl)⟩

@[simp] theorem site_state (b : Bool) (x : X s) : state (site P o b x) = b := by
  cases b
  · exact (state_false _).mpr ((A.identity_iff _ _ _).mpr rfl)
  · exact (state_true _).mpr ((P.reads _ _).mpr rfl)

@[simp] theorem site_first (b : Bool) (x : X s) : (site P o b x).val.1 = x := rfl

theorem site_eq (z : Domain p) : site P o (state z) z.val.1 = z := by
  apply Subtype.ext
  cases h : state z
  · exact Prod.ext rfl ((A.identity_iff _ _ _).mp ((state_false z).mp h))
  · exact Prod.ext rfl ((P.reads _ _).mp ((state_true z).mp h)).symm

theorem site_act (g : Relabelling A) (b : Bool) (x : X s) :
    FinitarySiteTransport.act K p ⟨g,trivial⟩ (site P o b x) = site P o b (g.forward s x) := by
  apply Subtype.ext
  cases b
  · rfl
  · exact Prod.ext rfl (P.mate_relabel g x)

def test (x y : X s) : Test p :=
  ⟨(x,x),(y,P.mate y),(A.identity_iff _ _ _).mpr rfl,(P.reads _ _).mpr rfl⟩

def oppositeTest (x y : X s) : Test (opposite p) :=
  ⟨(x,P.mate x),(y,y),(P.reads _ _).mpr rfl,(A.identity_iff _ _ _).mpr rfl⟩

theorem actual : Nonempty (Test p) := ⟨test P o o o⟩

/-- Complementing both second-endpoint input phases changes the output
    by the actual partner involution, even without global canonicity. -/
theorem complementary_outputs {f : Operation X 2} (hf : ListPreserving A f) (x y : X s) :
    f s (two (P.mate x) y) = P.mate (f s (two x (P.mate y))) := by
  apply (P.reads _ _).mp
  obtain ⟨i,hi⟩ := hf (⟨s,two x (P.mate y)⟩,⟨s,two (P.mate x) y⟩)
  change A.colour s s (f s (two x (P.mate y))) (f s (two (P.mate x) y)) = _ at hi
  rw [hi]
  rcases fin2_cases i with rfl | rfl
  · exact (P.reads _ _).mpr rfl
  · exact (P.reads _ _).mpr (P.involutive y).symm

theorem rigid (f : Operation X 2) (hf : ListPreserving A f) :
    ¬ ((∀ t : Test p, t.chooses f 0) ∧ (∀ t : Test (opposite p), t.chooses f 1)) ∧
    ¬ ((∀ t : Test p, t.chooses f 1) ∧ (∀ t : Test (opposite p), t.chooses f 0)) := by
  have hcomp := complementary_outputs P hf o o
  constructor
  · rintro ⟨h,h'⟩
    have he := (A.identity_iff _ _ _).mp (h (test P o o o))
    have he' := (A.identity_iff _ _ _).mp (h' (oppositeTest P o o o))
    change f s (two o o) = f s (two o (P.mate o)) at he
    change f s (two o o) = f s (two (P.mate o) o) at he'
    exact P.fixed_free _ (hcomp.symm.trans (he'.symm.trans he))
  · rintro ⟨h,h'⟩
    have he := (P.reads _ _).mp (h (test P o o o))
    have he' := (P.reads _ _).mp (h' (oppositeTest P o o o))
    change f s (two o (P.mate o)) = P.mate (f s (two o o)) at he
    change f s (two (P.mate o) o) = P.mate (f s (two o o)) at he'
    exact P.fixed_free _ (hcomp.symm.trans (he'.trans he.symm))

/-- Pull the largest same-state congruence back to the real sort by its
    first endpoint. The two cuts need not a priori coincide. -/
def cut (b : Bool) : Setoid (X s) where
  r x y := (kernel K p).r (site P o b x) (site P o b y)
  iseqv := ⟨fun _ => (kernel K p).iseqv.refl _,(kernel K p).iseqv.symm,(kernel K p).iseqv.trans⟩

theorem cut_move (g : Relabelling A) (b : Bool) {x y : X s} (h : (cut P o b).r x y) :
    (cut P o b).r (g.forward s x) (g.forward s y) := by
  change (kernel K p).r (site P o b (g.forward s x)) (site P o b (g.forward s y))
  rw [← site_act P o g b x,← site_act P o g b y]
  exact largest_invariant ⟨g,trivial⟩ _ _ h

theorem cut_invariant (ht : (full A).EdgeTransitive) (b : Bool) :
    ColourInvariant (A.colour s s) (cut P o b) := by
  intro x y z w hc
  constructor
  · intro h
    obtain ⟨g,_,hg⟩ := ht s s (x,y) (z,w) hc
    have hx : g.forward s x = z := congrArg Prod.fst hg
    have hy : g.forward s y = w := congrArg Prod.snd hg
    rw [← hx,← hy]
    exact cut_move P o g b h
  · intro h
    obtain ⟨g,_,hg⟩ := ht s s (z,w) (x,y) hc.symm
    have hx : g.forward s z = x := congrArg Prod.fst hg
    have hy : g.forward s w = y := congrArg Prod.snd hg
    rw [← hx,← hy]
    exact cut_move P o g b h

theorem kernel_read (a b : Domain p) : (kernel K p).r a b ↔
    state a = state b ∧ (cut P o (state a)).r a.val.1 b.val.1 := by
  constructor
  · intro h
    have hs := largest_same_state _ _ h
    refine ⟨hs,?_⟩
    change (kernel K p).r (site P o (state a) a.val.1) (site P o (state a) b.val.1)
    rw [site_eq P o a,hs,site_eq P o b]
    exact h
  · rintro ⟨hs,h⟩
    change (kernel K p).r (site P o (state a) a.val.1) (site P o (state a) b.val.1) at h
    rw [site_eq P o a,hs,site_eq P o b] at h
    exact h


/-- The state in the opposite presentation exchanges equality and mate. -/
theorem opposite_state (z : Domain p) : state (RelativeNativeTransport.oppositeSite p z) = !state z := by
  cases h : state z
  · exact (state_true _).mpr ((state_false z).mp h)
  · exact (state_false _).mpr ((state_true z).mp h)

/-- A straight witness on opposite presentations gives equality of the
    stabilizers of the actual cut values of the first endpoints. -/
theorem matched_stab {W : FinitaryImplications.Witness K p (opposite p)}
    {V : FinitaryImplications.Witness K (opposite p) p} (h : Conclusion W V)
    (b : Bool) (x y : X s)
    (hs : CrossStraight state state
      (Saturated (Quotient.mk (kernel K p)) (Quotient.mk (kernel K (opposite p))) (rel W))
      (site P o b x) (RelativeNativeTransport.oppositeSite p (site P o (!b) y))) :
    ∀ g : Relabelling A, (cut P o b).r (g.forward s x) x ↔
      (cut P o (!b)).r (g.forward s y) y := by
  rcases h with ⟨_,_,_,_,_,_,hstab,_⟩
  intro g
  have he := hstab _ _ hs ⟨g,trivial⟩
  rw [site_act P o g b x] at he
  have hm : FinitarySiteTransport.act K (opposite p) ⟨g,trivial⟩
      (RelativeNativeTransport.oppositeSite p (site P o (!b) y)) =
      RelativeNativeTransport.oppositeSite p (site P o (!b) (g.forward s y)) := by
    change RelativeNativeTransport.oppositeSite p
      (FinitarySiteTransport.act K p ⟨g,trivial⟩ (site P o (!b) y)) = _
    rw [site_act]
  rw [hm,RelativeNativeTransport.opposite_kernel] at he
  exact he

variable [Finite (A.Colour s s)]

/-- Equivariantly matched invariant cuts on the same real sort coincide.
    The proof only needs finite pair colours and comparability; it does
    not assume the matching floor or that either quotient is normal. -/
theorem equal_of_matched_stab (ht : (full A).EdgeTransitive) (hfree : CutChain.ObstructionFree A)
    (E F : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (hF : ColourInvariant (A.colour s s) F) (x y : X s)
    (hs : ∀ g : Relabelling A, E.r (g.forward s x) x ↔ F.r (g.forward s y) y) : E = F := by
  let T := RootedMaps.cutAction E hE
  let U := RootedMaps.cutAction F hF
  let a := Quotient.mk E x
  let b := Quotient.mk F y
  have hfix : ∀ g, T.act g a = a ↔ U.act g b = b := by
    intro g
    change Quotient.mk E (g.forward s x) = Quotient.mk E x ↔
      Quotient.mk F (g.forward s y) = Quotient.mk F y
    exact ⟨fun h => Quotient.sound ((hs g).mp (Quotient.exact h)),
      fun h => Quotient.sound ((hs g).mpr (Quotient.exact h))⟩
  have htT : Hom.Transitive T := TopCuts.quotient_transitive ht E hE
  have htU : Hom.Transitive U := TopCuts.quotient_transitive ht F hF
  let f := Hom.ofFixed htT a b (fun g hg => (hfix g).mp hg)
  let k := Hom.ofFixed htU b a (fun g hg => (hfix g).mpr hg)
  have ha : PointAlign (A.colour s s) := by
    intro x y
    obtain ⟨g,hg⟩ := sort_transitive ht s x y
    exact ⟨⟨g.forward s,g.backward s,g.backward_forward s,g.forward_backward s⟩,hg,g.preserves s s⟩
  rcases CutChain.comparable hfree E F hE hF ha with hef | hfe
  · let r := TopCuts.project hE hF hef
    have hi : Function.Injective (k.comp r) := Hom.self_injective _ htT a
      (TopCuts.quotient_fixed_finite ht E hE a)
    apply Setoid.ext
    intro z w
    refine ⟨hef z w,?_⟩
    intro h
    apply Quotient.exact (s := E)
    apply hi
    change k (Quotient.mk F z) = k (Quotient.mk F w)
    rw [Quotient.sound h]
  · let r := TopCuts.project hF hE hfe
    have hi : Function.Injective (f.comp r) := Hom.self_injective _ htU b
      (TopCuts.quotient_fixed_finite ht F hF b)
    apply Setoid.ext
    intro z w
    refine ⟨?_,hfe z w⟩
    intro h
    apply Quotient.exact (s := F)
    apply hi
    change f (Quotient.mk E z) = f (Quotient.mk E w)
    rw [Quotient.sound h]

/-- There is an actual straight equality-to-mate witness, hence the two
    kernels on the real sort have one common cut. -/
theorem common_cut (ht : (full A).EdgeTransitive) (hfree : CutChain.ObstructionFree A)
    {W : FinitaryImplications.Witness K p (opposite p)}
    {V : FinitaryImplications.Witness K (opposite p) p} (h : Conclusion W V) :
    cut P o false = cut P o true := by
  obtain ⟨e,d,hr,he,hd⟩ := W.first_corner
  have h1 : site P o false e.1 = (⟨e,Or.inl he⟩ : Domain p) := by
    apply Subtype.ext
    exact Prod.ext rfl ((A.identity_iff _ _ _).mp he)
  have h2 : RelativeNativeTransport.oppositeSite p (site P o true d.1) =
      (⟨d,Or.inl hd⟩ : Domain (opposite p)) := by
    apply Subtype.ext
    exact Prod.ext rfl ((P.reads _ _).mp hd).symm
  have hs : CrossStraight state state
      (Saturated (Quotient.mk (kernel K p)) (Quotient.mk (kernel K (opposite p))) (rel W))
      (site P o false e.1) (RelativeNativeTransport.oppositeSite p (site P o true d.1)) := by
    rw [h1,h2]
    exact ⟨saturation_contains _ _ hr,((state_false _).mpr he).trans ((state_false _).mpr hd).symm⟩
  exact equal_of_matched_stab ht hfree _ _ (cut_invariant P o ht false)
    (cut_invariant P o ht true) e.1 d.1 (matched_stab P o h false e.1 d.1 hs)


/-- The actual matching on the real carrier, independent of the two
    internal edge presentations. -/
def packetCut : Setoid (X s) where
  r := P.Domain
  iseqv := ⟨fun _ => Or.inl rfl,by
    intro x y h
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (by rw [h,P.involutive]),by
    intro x y z h k
    rcases h with rfl | h
    · exact k
    · rw [h] at k
      rcases k with rfl | k
      · exact Or.inr rfl
      · exact Or.inl (k.trans (P.involutive x))⟩

omit [Finite (A.Colour s s)] in
theorem packetCut_invariant : ColourInvariant (A.colour s s) (packetCut P) := by
  intro x y z w hc
  change P.Domain x y ↔ P.Domain z w
  rw [P.domain_iff,P.domain_iff,hc]

omit [Finite (A.Colour s s)] in
theorem packetCut_two : TwoPointClasses (packetCut P) :=
  fun x => ⟨P.mate x,Or.inr rfl,P.fixed_free x,fun _ h => h⟩

/-- Matched cut values can differ only within the unique bottom packet.
    The finite section is read on the original real sort. -/
theorem stab_agrees_or_packet (ht : (full A).EdgeTransitive) (hfree : CutChain.ObstructionFree A)
    (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) (x y : X s)
    (hs : ∀ g : Relabelling A, E.r (g.forward s x) x ↔ E.r (g.forward s y) y) :
    E.r x y ∨ (packetCut P).r x y := by
  classical
  by_cases he : E.r x y
  · exact Or.inl he
  right
  let T := RootedMaps.cutAction E hE
  let a := Quotient.mk E x
  let F : Setoid (X s) := {
    r z w := Hom.StabEq T (Quotient.mk E z) (Quotient.mk E w)
    iseqv := ⟨fun _ => (Hom.stabSetoid T).iseqv.refl _,fun h => (Hom.stabSetoid T).iseqv.symm h,
      fun h k => (Hom.stabSetoid T).iseqv.trans h k⟩ }
  have href : Refines E F := by
    intro z w h
    change Hom.StabEq T (Quotient.mk E z) (Quotient.mk E w)
    rw [Quotient.sound h]
    exact (Hom.stabSetoid T).iseqv.refl _
  have hF : ColourInvariant (A.colour s s) F := by
    intro z w z' w' hc
    obtain ⟨g,_,hg⟩ := ht s s (z,w) (z',w') hc
    have hz : T.act g (Quotient.mk E z) = Quotient.mk E z' := congrArg (Quotient.mk E) (congrArg Prod.fst hg)
    have hw : T.act g (Quotient.mk E w) = Quotient.mk E w' := congrArg (Quotient.mk E) (congrArg Prod.snd hg)
    change Hom.StabEq T (Quotient.mk E z) (Quotient.mk E w) ↔
      Hom.StabEq T (Quotient.mk E z') (Quotient.mk E w')
    rw [← hz,← hw]
    constructor
    · exact Hom.stab_invariant T g
    · intro h
      have h' := Hom.stab_invariant T g⁻¹ h
      rwa [T.inv_act,T.inv_act] at h'
  have hxy : F.r x y := by
    intro g
    change Quotient.mk E (g.forward s x) = Quotient.mk E x ↔
      Quotient.mk E (g.forward s y) = Quotient.mk E y
    exact ⟨fun h => Quotient.sound ((hs g).mp (Quotient.exact h)),
      fun h => Quotient.sound ((hs g).mpr (Quotient.exact h))⟩
  have hstrict : ¬ Refines F E := fun h => he (h x y hxy)
  have hfin := TopCuts.quotient_fixed_finite ht E hE a
  let : Finite (CutClass (Hom.stabSetoid T) a) := Hom.stab_class_finite a hfin
  let U := CoordinateCharts.Coordinate.restrictedSetoid E F x
  let k : Quotient U → CutClass (Hom.stabSetoid T) a := Quotient.lift
    (fun z => ⟨Quotient.mk E z.val,z.property⟩)
    (fun z w h => Subtype.ext (Quotient.sound h))
  have hki : Function.Injective k := by
    intro z w h
    revert h
    refine Quotient.inductionOn₂ z w ?_
    intro z w h
    exact Quotient.sound (Quotient.exact (s := E) (congrArg Subtype.val h))
  let : Finite (Quotient U) := Finite.of_injective k hki
  have ha : PointAlign (A.colour s s) := by
    intro z w
    obtain ⟨g,hg⟩ := sort_transitive ht s z w
    exact ⟨⟨g.forward s,g.backward s,g.backward_forward s,g.forward_backward s⟩,hg,g.preserves s s⟩
  have hm := (CutChain.finite_section hfree E F hE hF ha href hstrict x).2
  have eq := CutChain.matching_unique hfree F (packetCut P) hF (packetCut_invariant P) ha hm (packetCut_two P)
  exact eq ▸ hxy

/-- Straight transport agrees on the common cut above the packet floor,
    and at equality it agrees at least on the actual owner. -/
theorem matched_read (ht : (full A).EdgeTransitive) (hfree : CutChain.ObstructionFree A)
    {W : FinitaryImplications.Witness K p (opposite p)}
    {V : FinitaryImplications.Witness K (opposite p) p} (h : Conclusion W V)
    (b : Bool) (x y : X s)
    (hs : CrossStraight state state
      (Saturated (Quotient.mk (kernel K p)) (Quotient.mk (kernel K (opposite p))) (rel W))
      (site P o b x) (RelativeNativeTransport.oppositeSite p (site P o (!b) y))) :
    (cut P o false).r x y ∨ (packetCut P).r x y := by
  have he := common_cut P o ht hfree h
  have hst := matched_stab P o h b x y hs
  have hst' : ∀ g : Relabelling A, (cut P o false).r (g.forward s x) x ↔
      (cut P o false).r (g.forward s y) y := by
    cases b
    · change ∀ g : Relabelling A, (cut P o false).r (g.forward s x) x ↔
        (cut P o true).r (g.forward s y) y at hst
      rwa [← he] at hst
    · change ∀ g : Relabelling A, (cut P o true).r (g.forward s x) x ↔
        (cut P o false).r (g.forward s y) y at hst
      rwa [← he] at hst
  exact stab_agrees_or_packet P ht hfree _ (cut_invariant P o ht false) x y hst'

theorem matched_read_nontrivial (ht : (full A).EdgeTransitive) (hfree : CutChain.ObstructionFree A)
    {W : FinitaryImplications.Witness K p (opposite p)}
    {V : FinitaryImplications.Witness K (opposite p) p} (h : Conclusion W V)
    (hn : ∃ x y, (cut P o false).r x y ∧ x ≠ y)
    (b : Bool) (x y : X s)
    (hs : CrossStraight state state
      (Saturated (Quotient.mk (kernel K p)) (Quotient.mk (kernel K (opposite p))) (rel W))
      (site P o b x) (RelativeNativeTransport.oppositeSite p (site P o (!b) y))) :
    (cut P o false).r x y := by
  have ha : PointAlign (A.colour s s) := by
    intro z w
    obtain ⟨g,hg⟩ := sort_transitive ht s z w
    exact ⟨⟨g.forward s,g.backward s,g.backward_forward s,g.forward_backward s⟩,hg,g.preserves s s⟩
  have href := CutChain.matching_least hfree (packetCut P) (cut P o false) (packetCut_invariant P)
    (cut_invariant P o ht false) ha (packetCut_two P) hn
  exact (matched_read P o ht hfree h b x y hs).elim id (href x y)

end
end NspFormalization.PacketStateTransport

namespace NspFormalization.PacketStateTransport
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open PacketSwaps NativeSiteRecurrence Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (P : Packet A s) (o : X s)
local notation "p" => word P o
local notation "K" => unrestrictedClone A

variable [Finite S] [DecidableEq S] [∀ r t, Finite (A.Colour r t)] [∀ t, Countable (X t)] [Infinite (X s)]

/-- The actual unrestricted clone supplies the opposite transport witnesses
    on the equality/mate pair in the nonhard recurrent-ranks branch. -/
theorem native_transport
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hre : RecurrentRanks A) :
    ∃ W : FinitaryImplications.Witness K p (opposite p),
      ∃ V : FinitaryImplications.Witness K (opposite p) p, Conclusion W V := by
  have ht : (binary K).EdgeTransitive := by
    intro r t e d he
    obtain ⟨g,_,hg⟩ := full_edge_transitive hh r t e d he
    exact ⟨g,trivial,hg⟩
  have hc : (binary K).ChoiceCompact := by
    intro choice hsat
    have hs : ∀ tests : Finset (AnyTest A), (full A).Feasible choice tests := by
      intro tests
      obtain ⟨f,hf,hs⟩ := hsat tests
      exact ⟨f,(full_allowed f).mpr hf,hs⟩
    obtain ⟨f,hf,h⟩ := full_compact hh choice hs
    exact ⟨f,(full_allowed f).mp hf,h⟩
  let : Infinite (X (word P o).s) := (inferInstance : Infinite (X s))
  let : Infinite (X (word P o).t) := (inferInstance : Infinite (X s))
  have hr : FinitarySiteTransport.Recurrent K p :=
    FinitaryOwnerTransport.full_recurrent hn hh hno hre p
  exact rigid_transport hc ht p (actual P o) hr (fun f hf _ => rigid P o f hf)

/-- In particular the real state kernels coincide with no assumed transport
    witness or assumed quotient recurrence. -/
theorem native_common_cut
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hre : RecurrentRanks A) : cut P o false = cut P o true := by
  obtain ⟨W,V,h⟩ := native_transport P o hn hh hno hre
  exact common_cut P o (full_edge_transitive hh) (StandardNonhard.obstructionFree hno hh) h

end
end NspFormalization.PacketStateTransport
