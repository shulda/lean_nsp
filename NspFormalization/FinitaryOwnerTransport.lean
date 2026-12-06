import NspFormalization.FinitarySiteTransport
import NspFormalization.NativeSiteRecurrence
import NspFormalization.OwnerQuotient
import NspFormalization.RelativeSiteRecurrence

namespace NspFormalization.FinitaryOwnerTransport
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open TransportReturns TransportQuotient TransportWitnessImage NativeTransportQuotient
open CutGeometry DirectedWalks AlternatingWalks
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}

structure Projection (p : Word A) where
  left : Setoid (X p.s)
  right : Setoid (X p.t)
  left_inv : ColourInvariant (A.colour p.s p.s) left
  right_inv : ColourInvariant (A.colour p.t p.t) right
  inactive : ∀ x y : Domain p, left.r x.val.1 y.val.1 → right.r x.val.2 y.val.2 → state x = state y

namespace Projection

variable {p q : Word A} (P : Projection p)

def siteSetoid : Setoid (Domain p) where
  r x y := P.left.r x.val.1 y.val.1 ∧ P.right.r x.val.2 y.val.2
  iseqv := ⟨fun _ => ⟨P.left.iseqv.refl _,P.right.iseqv.refl _⟩,
    fun h => ⟨P.left.iseqv.symm h.1,P.right.iseqv.symm h.2⟩,
    fun h g => ⟨P.left.iseqv.trans h.1 g.1,P.right.iseqv.trans h.2 g.2⟩⟩

abbrev Sites := Quotient P.siteSetoid

def project : Domain p → P.Sites := Quotient.mk P.siteSetoid

def ownerPair (x : Domain p) : Quotient P.left × Quotient P.right :=
  (Quotient.mk P.left x.val.1,Quotient.mk P.right x.val.2)

theorem pair_eq (x y : Domain p) : P.ownerPair x = P.ownerPair y ↔ P.siteSetoid.r x y := by
  constructor
  · intro h
    exact ⟨Quotient.exact (congrArg Prod.fst h),Quotient.exact (congrArg Prod.snd h)⟩
  · intro h
    exact Prod.ext (Quotient.sound h.1) (Quotient.sound h.2)

def readPair : P.Sites → Quotient P.left × Quotient P.right :=
  Quotient.lift P.ownerPair (fun x y h => (P.pair_eq x y).mpr h)

theorem readPair_injective : Function.Injective P.readPair := by
  intro x y he
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Quotient.mk_surjective y
  exact Quotient.sound ((P.pair_eq a b).mp he)

theorem readPair_range : Set.range P.readPair = Set.range P.ownerPair := by
  ext a
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := Quotient.mk_surjective x
    exact ⟨y,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨P.project x,rfl⟩

variable (K : AmbientClone A)

theorem site_invariant : Invariant (FinitarySiteTransport.act K p) P.siteSetoid.r := by
  intro a x y h
  exact ⟨(P.left_inv _ _ _ _ (a.val.preserves _ _ _ _)).mpr h.1,
    (P.right_inv _ _ _ _ (a.val.preserves _ _ _ _)).mpr h.2⟩

theorem site_preserved : Preserved (FinitarySiteTransport.ops K p) P.siteSetoid.r := by
  rintro n f ⟨g,hg,rfl⟩ x y h
  obtain ⟨i,hi⟩ := K.preserves n g hg (⟨p.s,fun j => (x j).val.1⟩,⟨p.s,fun j => (y j).val.1⟩)
  obtain ⟨j,hj⟩ := K.preserves n g hg (⟨p.t,fun j => (x j).val.2⟩,⟨p.t,fun j => (y j).val.2⟩)
  exact ⟨(P.left_inv _ _ _ _ hi).mpr (h i).1,(P.right_inv _ _ _ _ hj).mpr (h j).2⟩

theorem site_eligible : Eligible (FinitarySiteTransport.act K p) (FinitarySiteTransport.ops K p) state P.siteSetoid :=
  ⟨P.site_invariant K,P.site_preserved K,fun x y h => P.inactive x y h.1 h.2⟩

def siteAct := qAction P.siteSetoid (P.site_invariant K)

noncomputable def siteOps := qOps P.siteSetoid (FinitarySiteTransport.ops K p)

noncomputable def siteState := qState P.siteSetoid (P.site_eligible K).same_state

theorem op_project {n : Nat} {f : (Fin n → Domain p) → Domain p} (hf : FinitarySiteTransport.ops K p n f)
    (x : Fin n → Domain p) : qOp P.siteSetoid f (fun i => P.project (x i)) = P.project (f x) :=
  qOp_mk P.siteSetoid (P.site_preserved K n f hf) x

theorem projected_inputs (h : StateInputs (FinitarySiteTransport.act K p) (state (p := p))) :
    StateInputs (P.siteAct K) (P.siteState K) := by
  constructor
  · intro g x
    obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
    exact h.state_move g a
  · intro x y he
    obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Quotient.mk_surjective y
    obtain ⟨g,hg⟩ := h.trans a b he
    exact ⟨g,congrArg P.project hg⟩
  · intro x y he
    obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Quotient.mk_surjective y
    obtain ⟨n,hn⟩ := h.recur a b he
    exact ⟨n,hn.map P.project (by
      rintro u v ⟨g,hu,hv⟩
      exact ⟨g,congrArg P.project hu,congrArg P.project hv⟩)⟩
  · intro b
    obtain ⟨x,hx⟩ := h.onto b
    exact ⟨P.project x,hx⟩

noncomputable def siteKernel : Setoid P.Sites := largest (P.siteAct K) (P.siteOps K) (P.siteState K)

theorem kernel_pullback (x y : Domain p) : (P.siteKernel K).r (P.project x) (P.project y) ↔ (FinitarySiteTransport.kernel K p).r x y := by
  let R := FinitarySiteTransport.kernel K p
  let T := P.siteKernel K
  constructor
  · intro h
    let pull : Setoid (Domain p) := {
      r := fun a b => T.r (P.project a) (P.project b)
      iseqv := ⟨fun _ => T.iseqv.refl _,fun e => T.iseqv.symm e,fun e f => T.iseqv.trans e f⟩ }
    have eligible : Eligible (FinitarySiteTransport.act K p) (FinitarySiteTransport.ops K p) state pull := by
      constructor
      · intro a z w e
        exact largest_invariant a (P.project z) (P.project w) e
      · intro n f hf a b hab
        have he := (largest_preserved (act := P.siteAct K) (ops := P.siteOps K) (s := P.siteState K)) n (qOp P.siteSetoid f) ⟨f,hf,rfl⟩ _ _ hab
        rw [P.op_project K hf,P.op_project K hf] at he
        exact he
      · intro a b e
        exact largest_same_state (P.project a) (P.project b) e
    exact le_largest eligible h
  · intro h
    have below (a b : Domain p) (he : P.siteSetoid.r a b) : R.r a b := le_largest (P.site_eligible K) he
    let read : P.Sites → Quotient R := Quotient.lift (Quotient.mk R) (fun a b e => Quotient.sound (below a b e))
    let desc : Setoid P.Sites := Setoid.ker read
    have hel : Eligible (P.siteAct K) (P.siteOps K) (P.siteState K) desc := by
      constructor
      · intro a z w he
        obtain ⟨z,rfl⟩ := Quotient.mk_surjective z
        obtain ⟨w,rfl⟩ := Quotient.mk_surjective w
        change Quotient.mk R (FinitarySiteTransport.act K p a z) = Quotient.mk R (FinitarySiteTransport.act K p a w)
        exact Quotient.sound (largest_invariant a z w (Quotient.exact he))
      · rintro n f ⟨g,hg,rfl⟩ a b hab
        classical
        let aa (i : Fin n) := (a i).out
        let bb (i : Fin n) := (b i).out
        have ha : (fun i => P.project (aa i)) = a := funext fun i => Quotient.out_eq (a i)
        have hb : (fun i => P.project (bb i)) = b := funext fun i => Quotient.out_eq (b i)
        rw [← ha,← hb,P.op_project K hg,P.op_project K hg]
        apply Quotient.sound
        exact largest_preserved n g hg aa bb (fun i => by
          have he := hab i
          rw [← ha,← hb] at he
          exact Quotient.exact he)
      · intro a b he
        obtain ⟨a,rfl⟩ := Quotient.mk_surjective a
        obtain ⟨b,rfl⟩ := Quotient.mk_surjective b
        exact largest_same_state a b (Quotient.exact he)
    exact le_largest hel (Quotient.sound h)

variable {K P} (Q : Projection q)

def ownerRel (W : FinitaryImplications.Witness K p q) : P.Sites → Q.Sites → Prop :=
  Image P.project Q.project (FinitarySiteTransport.rel W)

noncomputable def coupledSites (P : Projection p) (Q : Projection q) := ImageOps P.project Q.project (FinitarySiteTransport.coupled K p q)

theorem owner_left_ops : LeftOps (coupledSites (K := K) P Q) = P.siteOps K := by
  unfold coupledSites siteOps project
  rw [left_image_ops P.siteSetoid Q.siteSetoid]
  · rw [FinitarySiteTransport.left_ops]
  · rw [FinitarySiteTransport.left_ops]; exact P.site_preserved K
  · rw [FinitarySiteTransport.right_ops]; exact Q.site_preserved K

theorem owner_right_ops : RightOps (coupledSites (K := K) P Q) = Q.siteOps K := by
  unfold coupledSites siteOps project
  rw [right_image_ops P.siteSetoid Q.siteSetoid]
  · rw [FinitarySiteTransport.right_ops]
  · rw [FinitarySiteTransport.left_ops]; exact P.site_preserved K
  · rw [FinitarySiteTransport.right_ops]; exact Q.site_preserved K

theorem owner_rel_preserved (W : FinitaryImplications.Witness K p q) :
    CrossPreserved (coupledSites (K := K) P Q) (ownerRel (P := P) Q W) :=
  image_preserved (FinitarySiteTransport.rel_preserved W)

theorem owner_rel_invariant (W : FinitaryImplications.Witness K p q) :
    ∀ a x y, ownerRel (P := P) Q W x y → ownerRel (P := P) Q W (P.siteAct K a x) (Q.siteAct K a y) :=
  image_invariant (fun _ _ => rfl) (fun _ _ => rfl) (FinitarySiteTransport.rel_invariant W)

theorem owner_rel_no01 (W : FinitaryImplications.Witness K p q) :
    ∀ x y, ownerRel (P := P) Q W x y → P.siteState K x = false → Q.siteState K y = false :=
  image_no01 (fun _ => rfl) (fun _ => rfl) (FinitarySiteTransport.rel_no01 W)

theorem owner_rel_branches (W : FinitaryImplications.Witness K p q) :
    ∀ b : Bool, ∃ x y, ownerRel (P := P) Q W x y ∧ P.siteState K x = b ∧ Q.siteState K y = b :=
  image_branches (fun _ => rfl) (fun _ => rfl) (FinitarySiteTransport.rel_branches W)

def OwnerConclusion (W : FinitaryImplications.Witness K p q) (V : FinitaryImplications.Witness K q p) : Prop :=
  ∃ (f : Quotient (P.siteKernel K) ≃ Quotient (Q.siteKernel K)) (g : Quotient (Q.siteKernel K) ≃ Quotient (P.siteKernel K)),
    (∀ x y, CrossStraight (P.siteState K) (Q.siteState K)
      (Saturated (Quotient.mk (P.siteKernel K)) (Quotient.mk (Q.siteKernel K)) (ownerRel (P := P) Q W)) x y ↔
      f (Quotient.mk (P.siteKernel K) x) = Quotient.mk (Q.siteKernel K) y) ∧
    (∀ y x, CrossStraight (Q.siteState K) (P.siteState K)
      (Saturated (Quotient.mk (Q.siteKernel K)) (Quotient.mk (P.siteKernel K)) (ownerRel (P := Q) P V)) y x ↔
      g (Quotient.mk (Q.siteKernel K) y) = Quotient.mk (P.siteKernel K) x) ∧
    (∀ a x, f (qAction (P.siteKernel K) largest_invariant a x) = qAction (Q.siteKernel K) largest_invariant a (f x)) ∧
    (∀ a x, g (qAction (Q.siteKernel K) largest_invariant a x) = qAction (P.siteKernel K) largest_invariant a (g x)) ∧
    (∀ x y, CrossStraight (P.siteState K) (Q.siteState K)
      (Saturated (Quotient.mk (P.siteKernel K)) (Quotient.mk (Q.siteKernel K)) (ownerRel (P := P) Q W)) x y →
      ∀ a, (P.siteKernel K).r (P.siteAct K a x) x ↔ (Q.siteKernel K).r (Q.siteAct K a y) y) ∧
    (∀ y x, CrossStraight (Q.siteState K) (P.siteState K)
      (Saturated (Quotient.mk (Q.siteKernel K)) (Quotient.mk (P.siteKernel K)) (ownerRel (P := Q) P V)) y x →
      ∀ a, (Q.siteKernel K).r (Q.siteAct K a y) y ↔ (P.siteKernel K).r (P.siteAct K a x) x)

theorem owner_transport (W : FinitaryImplications.Witness K p q) (V : FinitaryImplications.Witness K q p)
    (hp : StateInputs (FinitarySiteTransport.act K p) (state (p := p)))
    (hq : StateInputs (FinitarySiteTransport.act K q) (state (p := q))) : OwnerConclusion (P := P) Q W V := by
  have hswap : (fun n g f => FinitarySiteTransport.coupled K p q n f g) = FinitarySiteTransport.coupled K q p := by
    funext n g f
    apply propext
    constructor <;> rintro ⟨h,hh,hf,hg⟩ <;> exact ⟨h,hh,hg,hf⟩
  have hs : coupledSites (K := K) Q P = (fun n g f => coupledSites (K := K) P Q n f g) := by
    unfold coupledSites
    rw [← hswap, imageOps_swap]
  have hv := owner_rel_preserved (P := Q) P V
  rw [hs] at hv
  have h := transport_original (ops := coupledSites (K := K) P Q) (P.projected_inputs K hp) (Q.projected_inputs K hq)
    (owner_rel_invariant Q W) (owner_rel_invariant P V) (owner_rel_preserved Q W) hv
    (owner_rel_no01 Q W) (owner_rel_no01 P V) (owner_rel_branches Q W) (owner_rel_branches P V)
  rw [owner_left_ops Q,owner_right_ops Q] at h
  exact h

end Projection
end NspFormalization.FinitaryOwnerTransport

namespace NspFormalization.FinitaryOwnerTransport.Projection
open BinaryExtraction FinitarySiteTransport PacketSwaps CutGeometry
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}

private theorem packet_invariant {s : S} (B : Packet A s) : ColourInvariant (A.colour s s) B.setoid := by
  intro a b c d h
  change B.Domain a b ↔ B.Domain c d
  rw [B.domain_iff,B.domain_iff,h]

/-- The state bit is well defined on actual bottom packets whenever the
    two selected fine colours are fixed under both endpoint phase swaps. -/
def ofPackets {p : Word A} (B : Packet A p.s) (C : Packet A p.t)
    (hh : (full A).EdgeTransitive)
    (hl : ∀ c, (c = p.first ∨ c = p.second) → B.swap hh c = c)
    (hr : ∀ c, (c = p.first ∨ c = p.second) → C.swap hh (A.converse p.s p.t c) = A.converse p.s p.t c) : Projection p where
  left := B.setoid
  right := C.setoid
  left_inv := packet_invariant B
  right_inv := packet_invariant C
  inactive x y hx hy := by
    apply (state_eq x y).mpr
    have hl' : A.colour p.s p.t y.val.1 x.val.2 = colour A x.val := by
      change B.Domain x.val.1 y.val.1 at hx
      rcases hx with h|h
      · rw [h]; rfl
      · rw [h,← B.swap_actual hh]
        exact hl _ x.property
    have hr' : A.colour p.s p.t y.val.1 y.val.2 = A.colour p.s p.t y.val.1 x.val.2 := by
      change C.Domain x.val.2 y.val.2 at hy
      rcases hy with h|h
      · rw [h]
      · rw [h,A.colour_converse p.t p.s (C.mate x.val.2) y.val.1,A.colour_converse p.t p.s x.val.2 y.val.1,
          ← C.swap_actual hh,A.colour_converse p.s p.t y.val.1 x.val.2,hl']
        rw [hr _ x.property]
    exact (hr'.trans hl').symm

end NspFormalization.FinitaryOwnerTransport.Projection

namespace NspFormalization.FinitaryOwnerTransport
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open SiteCyclicDiagram NativeSiteRecurrence DirectedWalks AlternatingWalks Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

private def roles (s t : S) : Bool → S
  | false => s
  | true => t

private def asSite {s t : S} (e : Edge X s t) : Site X (roles s t) := fun b => by
  cases b
  · exact e.1
  · exact e.2

private theorem same_record {s t : S} (x y : Edge X s t) (h : colour A x = colour A y) :
    ∀ a b, Read A (asSite x) (asSite x) a b = Read A (asSite y) (asSite y) a b := by
  intro a b
  cases a <;> cases b
  · exact ((A.identity_iff _ _ _).mpr rfl).trans ((A.identity_iff _ _ _).mpr rfl).symm
  · exact h
  · exact (A.colour_converse _ _ _ _).trans ((congrArg (A.converse _ _) h).trans (A.colour_converse _ _ _ _).symm)
  · exact ((A.identity_iff _ _ _).mpr rfl).trans ((A.identity_iff _ _ _).mpr rfl).symm

/-- In the recurrent branch the actual full action on any two-colour
    domain of infinite endpoint sorts has the required statewise returns. -/
theorem full_recurrent [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hre : RecurrentRanks A) (p : Word A) [Infinite (X p.s)] [Infinite (X p.t)] :
    FinitarySiteTransport.Recurrent (unrestrictedClone A) p := by
  intro x y he
  let u := asSite x.val
  let a : FixedSite A u := ⟨u,fun _ _ => rfl⟩
  let b : FixedSite A u := ⟨asSite y.val,same_record y.val x.val ((state_eq x y).mp he).symm⟩
  have hi : ∀ c : Bool, Infinite (X (roles p.s p.t c)) := by
    intro c
    cases c
    · exact (inferInstance : Infinite (X p.s))
    · exact (inferInstance : Infinite (X p.t))
  obtain ⟨n,h⟩ := NativeSiteRecurrence.point_recurrence hn hh hno hre hi u a b
  let out (z : FixedSite A u) : Edge X p.s p.t := (z.val false,z.val true)
  exact ⟨n,h.map out (by
    rintro z w ⟨g,hz,hw⟩
    exact ⟨⟨g,trivial⟩,congrArg out hz,congrArg out hw⟩)⟩

end NspFormalization.FinitaryOwnerTransport

namespace NspFormalization.FinitaryOwnerTransport
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open CoordinateCharts CutGeometry NativeSiteRecurrence RelativeSiteRecurrence
open AlternatingWalks DirectedWalks Cslib.Complexity
universe v y
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} {Y : Type y} {B : Palette Unit (fun _ => Y)}
variable (Q : Coordinate A s B) (E : Setoid Y) (hE : ColourInvariant (B.colour () ()) E) (o : Y)

abbrev classClone := FinitaryImplications.localClone (Q.classChart E o) (unrestrictedClone A)
  (classPalette B E o) _ (Q.class_reads E o)

private theorem class_stable (a : ClassStabilizer Q E hE o) (x : Y) :
    E.r o x ↔ E.r o (Q.actionMap a.val x) := by
  have h : E.r (Q.actionMap a.val o) o := Quotient.exact a.property
  have he := (hE o x (Q.actionMap a.val o) (Q.actionMap a.val x) (Q.actionMap_preserves a.val o x).symm)
  constructor
  · intro hx
    exact E.iseqv.trans (E.iseqv.symm h) (he.mp hx)
  · intro hx
    exact he.mpr (E.iseqv.trans h hx)

/-- The actual class stabilizer induces a permitted action of the local clone. -/
noncomputable def classAction (a : ClassStabilizer Q E hE o) : FinitarySiteTransport.Action (classClone Q E o) := by
  let k := Coordinate.classEquiv E o (Q.actionEquiv a.val) (class_stable Q E hE o a)
  let b : Relabelling (classPalette B E o) := Coordinate.singleRelabelling k (fun x y => Q.actionMap_preserves a.val x.val y.val)
  refine ⟨b,a.val,trivial,{ maps_domain := ?_, maps_value := ?_ }⟩
  · intro t x
    cases t
    let z : X s := x.val
    change E.r o (Q.value (a.val.forward s z))
    rw [← Q.actionMap_eq a.val z]
    exact (class_stable Q E hE o a _).mp x.property
  · intro t x
    cases t
    apply Subtype.ext
    exact (Q.actionMap_eq a.val x.val).symm

theorem class_action_eq (a : ClassStabilizer Q E hE o) (x : CutClass E o) :
    (classAction Q E hE o a).val.forward () x = classPoint Q E hE o a x := rfl

include hE in
/-- The actual local clone of one owner class inherits orbital recurrence
    from the original action, without a quotient homogeneity premise. -/
theorem relative_recurrent [Finite S] [DecidableEq S] [∀ a b, Finite (A.Colour a b)]
    [∀ a, Countable (X a)] [Infinite (X s)]
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hre : RecurrentRanks A) (p : Word (classPalette B E o)) :
    FinitarySiteTransport.Recurrent (classClone Q E o) p := by
  rcases p with ⟨i,j,r,t,hd⟩
  cases i; cases j
  intro x y he
  let c := colour (classPalette B E o) x.val
  let a : ClassEdges E o c := ⟨x.val,rfl⟩
  let b : ClassEdges E o c := ⟨y.val,((state_eq x y).mp he).symm⟩
  obtain ⟨n,h⟩ := RelativeSiteRecurrence.relative Q E hE o hn hh hno hre a a b
  exact ⟨n,h.map Subtype.val (by
    rintro z w ⟨g,hz,hw⟩
    refine ⟨classAction Q E hE o g,?_ ,?_⟩
    · exact congrArg Subtype.val hz
    · exact congrArg Subtype.val hw)⟩

end NspFormalization.FinitaryOwnerTransport

namespace NspFormalization.FinitaryOwnerTransport.Projection
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {p : Word A} (P : Projection p)

/-- Changing the state labels leaves the two actual owner readouts unchanged. -/
def oppositeProjection : Projection (FinitaryImplications.opposite p) where
  left := P.left
  right := P.right
  left_inv := P.left_inv
  right_inv := P.right_inv
  inactive x y hx hy := by
    let a : Domain p := ⟨x.val,x.property.symm⟩
    let b : Domain p := ⟨y.val,y.property.symm⟩
    exact (state_eq x y).mpr ((state_eq a b).mp (P.inactive a b hx hy))

/-- Extract both actual finitary witnesses before taking their owner images. -/
theorem rigid_owner_transport (K : AmbientClone A) (hcompact : (binary K).ChoiceCompact)
    (ht : (binary K).EdgeTransitive) (hp : Nonempty (Test p)) (hr : Recurrent K p)
    (hrigid : ∀ f, K.allowed 2 f →
      (∀ q : Word A, ∃ r : Fin 2, ∀ t : Test q, t.chooses f r) →
      ¬ ((∀ t : Test p, t.chooses f 0) ∧ (∀ t : Test (opposite p), t.chooses f 1)) ∧
      ¬ ((∀ t : Test p, t.chooses f 1) ∧ (∀ t : Test (opposite p), t.chooses f 0))) :
    ∃ W : FinitaryImplications.Witness K p (opposite p), ∃ V : FinitaryImplications.Witness K (opposite p) p,
      OwnerConclusion (P := P) P.oppositeProjection W V := by
  obtain ⟨⟨W⟩,⟨V⟩⟩ := rigid_opposite K hcompact ht p hp hrigid
  exact ⟨W,V,owner_transport (P := P) P.oppositeProjection W V (state_inputs K p ht hp hr)
    (state_inputs K (opposite p) ht (opposite_actual hp) (recurrent_opposite (K := K) p hr))⟩

end NspFormalization.FinitaryOwnerTransport.Projection
