import NspFormalization.StandardRootedCuts
import NspFormalization.RootedMaps
import NspFormalization.TopCuts

namespace NspFormalization.RootedQuotientDescent
open Cslib.Complexity BinaryExtraction CutGeometry RootedSquares RootedCuts RootedMaps OrbitAvoidance CoordinateForest PacketSwaps
universe u v w g
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {s : S} {H : SubgroupData (Relabelling A)} {o : X s}

/-- Invariance on a restriction of an actual group action to one orbit. -/
def OrbitInvariant {G : Type g} [Group G] {Z : Type v} (T : Action G Z)
    (H : SubgroupData G) (o : Z) (K : Setoid (T.Orbit H o)) : Prop :=
  ∀ (a : G), H.mem a → ∀ x y x' y' : T.Orbit H o,
    T.act a x.val = x'.val → T.act a y.val = y'.val → K.r x y → K.r x' y'

variable (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)

/-- The actual map from a real orbit to its image orbit on a cut quotient. -/
def orbitProjection (x : (sortAction A s).Orbit H o) :
    (cutAction E hE).Orbit H (Quotient.mk E o) :=
  ⟨Quotient.mk E x.val,by
    obtain ⟨a,ha,hx⟩ := x.property
    exact ⟨a,ha,congrArg (Quotient.mk E) hx⟩⟩

theorem orbitProjection_surjective :
    Function.Surjective (orbitProjection (A := A) (H := H) (o := o) E hE) := by
  intro q
  obtain ⟨a,ha,hq⟩ := q.property
  exact ⟨⟨a.forward s o,a,ha,rfl⟩,Subtype.ext hq⟩

variable (K : Setoid ((cutAction E hE).Orbit H (Quotient.mk E o)))

/-- Pull back an equivalence on the image along the actual orbit map. -/
def pullback : Setoid ((sortAction A s).Orbit H o) where
  r x y := K.r (orbitProjection E hE x) (orbitProjection E hE y)
  iseqv := ⟨fun _ => K.iseqv.refl _,K.iseqv.symm,K.iseqv.trans⟩

theorem pullback_invariant
    (hK : OrbitInvariant (cutAction E hE) H (Quotient.mk E o) K) :
    OrbitInvariant (sortAction A s) H o (pullback E hE K) := by
  intro a ha x y x' y' hx hy he
  exact hK a ha (orbitProjection E hE x) (orbitProjection E hE y)
    (orbitProjection E hE x') (orbitProjection E hE y')
    (congrArg (Quotient.mk E) hx) (congrArg (Quotient.mk E) hy) he

/-- If the pulled-back equivalence is a cut restriction, enlarge that cut
    to the target kernel if necessary. The resulting cut is genuinely
    defined on the entire target quotient, not just on the chosen orbit. -/
theorem descend_of_cut (D : Setoid (X s))
    (hD : ColourInvariant (A.colour s s) D)
    (hcut : ∀ x y : (sortAction A s).Orbit H o,
      (pullback E hE K).r x y ↔ D.r x.val y.val)
    (chain : Refines E D ∨ Refines D E) :
    ∃ (F : Setoid (X s)) (hF : ColourInvariant (A.colour s s) F) (hEF : Refines E F),
      ∀ x y : (cutAction E hE).Orbit H (Quotient.mk E o),
        K.r x y ↔ TopCuts.project hE hF hEF x.val = TopCuts.project hE hF hEF y.val := by
  have finish (F : Setoid (X s)) (hF : ColourInvariant (A.colour s s) F) (hEF : Refines E F)
      (hcut' : ∀ x y : (sortAction A s).Orbit H o,
        (pullback E hE K).r x y ↔ F.r x.val y.val) :
      ∀ x y : (cutAction E hE).Orbit H (Quotient.mk E o),
        K.r x y ↔ TopCuts.project hE hF hEF x.val = TopCuts.project hE hF hEF y.val := by
    intro x y
    obtain ⟨a,rfl⟩ := orbitProjection_surjective E hE x
    obtain ⟨b,rfl⟩ := orbitProjection_surjective E hE y
    change (pullback E hE K).r a b ↔ Quotient.mk F a.val = Quotient.mk F b.val
    exact (hcut' a b).trans ⟨Quotient.sound,Quotient.exact⟩
  rcases chain with hED | hDE
  · exact ⟨D,hD,hED,finish D hD hED hcut⟩
  · have hcut' (x y : (sortAction A s).Orbit H o) : (pullback E hE K).r x y ↔ E.r x.val y.val := by
      refine ⟨fun h => hDE _ _ ((hcut x y).mp h),?_⟩
      intro h
      have he : orbitProjection E hE x = orbitProjection E hE y := Subtype.ext (Quotient.sound h)
      change K.r (orbitProjection E hE x) (orbitProjection E hE y)
      rw [he]
    exact ⟨E,hE,fun _ _ h => h,finish E hE (fun _ _ h => h) hcut'⟩

/-- The generic actual-orbit form of quotient descent. -/
theorem descend (hK : OrbitInvariant (cutAction E hE) H (Quotient.mk E o) K)
    (real : ∀ L : Setoid ((sortAction A s).Orbit H o), OrbitInvariant (sortAction A s) H o L →
      ∃ D : Setoid (X s), ColourInvariant (A.colour s s) D ∧
        ∀ x y : (sortAction A s).Orbit H o, L.r x y ↔ D.r x.val y.val)
    (chain : ∀ D : Setoid (X s), ColourInvariant (A.colour s s) D → Refines E D ∨ Refines D E) :
    ∃ (F : Setoid (X s)) (hF : ColourInvariant (A.colour s s) F) (hEF : Refines E F),
      ∀ x y : (cutAction E hE).Orbit H (Quotient.mk E o),
        K.r x y ↔ TopCuts.project hE hF hEF x.val = TopCuts.project hE hF hEF y.val := by
  obtain ⟨D,hD,hd⟩ := real _ (pullback_invariant E hE K hK)
  exact descend_of_cut E hE K D hD hd (chain D hD)

section Inactive
variable {t : S} (B : Setoid (X t)) (hB : ColourInvariant (A.colour t t) B)
variable (b : X t) (y : X s)

/-- The subgroup fixing the actual bottom owner of the anchor. -/
abbrev anchorFixer : SubgroupData (Relabelling A) := (cutAction B hB).stabilizer (Quotient.mk B b)

/-- Fixedness under the actual packet swap means the spoke is unchanged
    on the entire fibre of its anchor. -/
theorem inactive_fibre (two : TwoPointClasses B) (hh : (full A).EdgeTransitive)
    (inactive : (Packet.ofCut two hB hh b).swap hh (A.colour t s b y) = A.colour t s b y) :
    ∀ x z, B.r b x → A.colour t s x z = A.colour t s b y → A.colour t s b z = A.colour t s b y := by
  intro x z hx hz
  rcases (cutMate_spec two b).2.2 x hx with rfl | hx'
  · exact hz
  · let P := Packet.ofCut two hB hh b
    have hm : P.mate x = b := by
      rw [hx']; exact cutMate_involutive two b
    calc
      A.colour t s b z = P.swap hh (A.colour t s x z) := by rw [P.swap_actual,hm]
      _ = A.colour t s b y := by rw [hz]; exact inactive

/-- The real orbit of the owner stabilizer is the single real rooted type
    with that fine spoke, when the spoke is constant on the anchor fibre. -/
theorem inactive_orbit (hh : (full A).EdgeTransitive)
    (constant : ∀ x z, B.r b x → A.colour t s x z = A.colour t s b y → A.colour t s b z = A.colour t s b y)
    (z : X s) :
    (∃ a : Relabelling A, (anchorFixer B hB b).mem a ∧ a.forward s y = z) ↔
      A.colour t s b z = A.colour t s b y := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    have he : B.r (a.forward t b) b := Quotient.exact ha
    exact constant _ _ (B.iseqv.symm he) (a.preserves t s _ _)
  · intro h
    obtain ⟨a,_,he⟩ := hh t s (b,y) (b,z) h.symm
    exact ⟨a,congrArg (Quotient.mk B) (congrArg Prod.fst he),congrArg Prod.snd he⟩

end Inactive

section Native
open OrderPlacement
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s t : S} [Finite S] [DecidableEq S] [∀ r u, Finite (A.Colour r u)] [Countable (X s)]
variable (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
variable (B : Setoid (X t)) (hB : ColourInvariant (A.colour t t) B)
variable (b : X t) (y : X s)

/-- At an inactive fixed bottom owner, a single real representative
    suffices for the rooted equivalence theorem on the projected slice. -/
theorem inactive_classification (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (two : TwoPointClasses B)
    (inactive : (Packet.ofCut two hB (full_edge_transitive hh) b).swap (full_edge_transitive hh)
      (A.colour t s b y) = A.colour t s b y)
    (K : Setoid ((cutAction E hE).Orbit (anchorFixer B hB b) (Quotient.mk E y)))
    (hK : OrbitInvariant (cutAction E hE) (anchorFixer B hB b) (Quotient.mk E y) K) :
    ∃ (F : Setoid (X s)) (hF : ColourInvariant (A.colour s s) F) (hEF : Refines E F),
      ∀ x z : (cutAction E hE).Orbit (anchorFixer B hB b) (Quotient.mk E y),
        K.r x z ↔ TopCuts.project hE hF hEF x.val = TopCuts.project hE hF hEF z.val := by
  let H := anchorFixer B hB b
  let g := unaryAssignment b
  have actual (z : X s) : (∃ a : Relabelling A, H.mem a ∧ a.forward s y = z) ↔
      SameRoot (A := A) g z y := by
    rw [inactive_orbit B hB b y (full_edge_transitive hh)
      (inactive_fibre B hB b y two (full_edge_transitive hh) inactive) z]
    constructor
    · intro he r j
      rcases j with ⟨⟨rfl⟩⟩
      exact he
    · intro he
      exact he t ⟨⟨rfl⟩⟩
  have real (L : Setoid ((sortAction A s).Orbit H y))
      (hL : OrbitInvariant (sortAction A s) H y L) :
      ∃ D : Setoid (X s), ColourInvariant (A.colour s s) D ∧
        ∀ x z : (sortAction A s).Orbit H y, L.r x z ↔ D.r x.val z.val := by
    let inc (x : Root (A := A) g y) : (sortAction A s).Orbit H y := ⟨x.val,(actual x.val).mpr x.property⟩
    let R : Setoid (Root (A := A) g y) :=
      ⟨fun x z => L.r (inc x) (inc z),⟨fun _ => L.iseqv.refl _,L.iseqv.symm,L.iseqv.trans⟩⟩
    have hR : RootInvariant g R := by
      intro x z a ha x' z' hx hz he
      have hb : a.forward t b = b := ha t ⟨⟨rfl⟩⟩
      have hmem : H.mem a := congrArg (Quotient.mk B) hb
      exact hL a hmem (inc x) (inc z) (inc x') (inc z') hx hz he
    obtain ⟨D,hD,hd⟩ := StandardRootedCuts.rooted_cut g (refSlot_finite t) hn hh hno R hR
    refine ⟨D,hD,fun x z => ?_⟩
    let a : Root (A := A) g y := ⟨x.val,(actual x.val).mp x.property⟩
    let c : Root (A := A) g y := ⟨z.val,(actual z.val).mp z.property⟩
    have h1 : inc a = x := Subtype.ext rfl
    have h2 : inc c = z := Subtype.ext rfl
    have he := hd a c
    change L.r (inc a) (inc c) ↔ D.r x.val z.val at he
    rwa [h1,h2] at he
  have point : PointAlign (A.colour s s) := PointAlign.of_pair (pair_align hh)
    (fun x z => ((A.identity_iff s _ _).mpr rfl).trans (((A.identity_iff s _ _).mpr rfl).symm))
  exact descend E hE K hK real (fun D hD => CutChain.comparable
    (StandardNonhard.obstructionFree hno hh) E D hE hD point)

end Native
end NspFormalization.RootedQuotientDescent
