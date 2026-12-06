import NspFormalization.TopSpokeCutMaps
import NspFormalization.CutSynchronization

namespace NspFormalization.InteriorSpokeEnds
open CutRigidity TopSpokeCutMaps
universe u v w

section Rays
variable {Y : Type u} {Q : Type v} {G : Type w}
variable [LinearOrder Q] [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q]
variable (a : G → Y ≃ Y) (b : Action G Q) (V : Y → Set Q)
variable (he : FibreEquivariant a b V) (ht : ∀ y z, ∃ g, a g y = z)
variable (f : Y → OpenCut Q)
variable (unique : ∀ k : Y → OpenCut Q, (∀ g z, k (a g z) = OpenCut.map (b g) (k z)) → k = f)
include he ht unique

/-- A nonempty strict upper fibre is unbounded above and approaches its
    anchor cut arbitrarily closely. The only possible finite end is the
    unique equivariant cut reading of the anchor itself. -/
theorem upper_ray {y : Y} (hne : ∃ q, q ∈ V y)
    (side : ∀ q ∈ V y, f y < OpenCut.principal q) :
    (∀ L : OpenCut Q, ∃ q ∈ V y, L < OpenCut.principal q) ∧
    (∀ L : OpenCut Q, f y < L → ∃ q ∈ V y, OpenCut.principal q < L) := by
  constructor
  · intro L
    by_contra hn
    obtain ⟨M,hLM⟩ := exists_gt L
    obtain ⟨r,hLr,_⟩ := OpenCut.principal_dense hLM
    have hb : UpperBounded V y := ⟨r,fun q hq =>
      OpenCut.principal_strictMono.le_iff_le.mp
        ((le_of_not_gt (fun h => hn ⟨q,hq,h⟩)).trans (le_of_lt hLr))⟩
    obtain ⟨k,hk,hb'⟩ := sup_map a b V he ht hne hb
    rw [unique k hk] at hb'
    obtain ⟨q,hq⟩ := hne
    exact (not_le_of_gt (side q hq)) ((hb' y (f y)).mp le_rfl q hq)
  · intro L hL
    by_contra hn
    obtain ⟨r,_,hrL⟩ := OpenCut.principal_dense hL
    have hb : LowerBounded V y := ⟨r,fun q hq =>
      OpenCut.principal_strictMono.le_iff_le.mp
        ((le_of_lt hrL).trans (le_of_not_gt (fun h => hn ⟨q,hq,h⟩)))⟩
    obtain ⟨k,hk,hb'⟩ := inf_map a b V he ht hne hb
    rw [unique k hk] at hb'
    exact (not_le_of_gt hL) ((hb' y L).mpr (fun q hq => le_of_not_gt (fun h => hn ⟨q,hq,h⟩)))

omit [NoMaxOrder Q] in
/-- The order-dual strict lower fibre statement. -/
theorem lower_ray {y : Y} (hne : ∃ q, q ∈ V y)
    (side : ∀ q ∈ V y, OpenCut.principal q < f y) :
    (∀ L : OpenCut Q, ∃ q ∈ V y, OpenCut.principal q < L) ∧
    (∀ L : OpenCut Q, L < f y → ∃ q ∈ V y, L < OpenCut.principal q) := by
  constructor
  · intro L
    by_contra hn
    obtain ⟨M,hML⟩ := exists_lt L
    obtain ⟨r,_,hrL⟩ := OpenCut.principal_dense hML
    have hb : LowerBounded V y := ⟨r,fun q hq =>
      OpenCut.principal_strictMono.le_iff_le.mp
        ((le_of_lt hrL).trans (le_of_not_gt (fun h => hn ⟨q,hq,h⟩)))⟩
    obtain ⟨k,hk,hb'⟩ := inf_map a b V he ht hne hb
    rw [unique k hk] at hb'
    obtain ⟨q,hq⟩ := hne
    exact (not_le_of_gt (side q hq)) ((hb' y (f y)).mp le_rfl q hq)
  · intro L hL
    by_contra hn
    obtain ⟨r,hLr,_⟩ := OpenCut.principal_dense hL
    have hb : UpperBounded V y := ⟨r,fun q hq =>
      OpenCut.principal_strictMono.le_iff_le.mp
        ((le_of_not_gt (fun h => hn ⟨q,hq,h⟩)).trans (le_of_lt hLr))⟩
    obtain ⟨k,hk,hb'⟩ := sup_map a b V he ht hne hb
    rw [unique k hk] at hb'
    exact (not_le_of_gt hL) ((hb' y L).mpr (fun q hq => le_of_not_gt (fun h => hn ⟨q,hq,h⟩)))

end Rays

section Native
open CutGeometry TopCuts RankTransversal RankOrdered ReferenceRankPlacement
open OrderedRankActions CutMapFactorization BinaryExtraction
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s t : S} {E F : Setoid (X s)} {h : Adjacent (A := A) E F} {o : X s}
variable (D : Data h o) (hall : ∀ a b, F.r a b)
variable {T : Setoid (X t)} (hT : IsTop A t T) (z : X t)
variable (U : Data (topAdjacent hT) z)
variable [Finite (A.Colour s s)] [Finite (A.Colour t t)]
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)

include hT z U hh in
/-- Uniqueness on the real sort follows by factoring both readings through
    the very same actual top cut. No quotient homogeneity is used. -/
theorem unique_real_map :
    let _ := D.ownerOrder
    ∀ f g : X t → OpenCut (Owner h o),
      RealEquivariant (globalAction D hall) f → RealEquivariant (globalAction D hall) g → f = g := by
  let _ := D.ownerOrder
  let _ := D.dense
  let _ := D.noMin
  let _ := D.noMax
  let _ := U.ownerOrder
  let B := Owner (topAdjacent hT) z
  let : Nonempty B := ⟨topValue hT z z⟩
  let act := globalAction U (fun _ _ => trivial)
  let tar := globalAction D hall
  have hi := CutSynchronization.top_inputs D hh hall
  have hj := CutSynchronization.top_inputs U hh (fun _ _ => trivial)
  have factor (f : X t → OpenCut (Owner h o)) (ef : RealEquivariant tar f) :
      ∃ k : B → OpenCut (Owner h o), (∀ x, k (topValue hT z x) = f x) ∧
        Equivariant act (cutAction tar) k := by
    have hk := top_kernel tar f hh hi.transitive hi.primitive ef hT z U
    let k : B → OpenCut (Owner h o) := Quotient.lift (fun x : Point (topAdjacent hT).upper z => f x.val)
      (fun x y e => (hk x.val y.val).mpr e)
    refine ⟨k,fun _ => rfl,?_⟩
    intro a q
    refine Quotient.inductionOn q ?_
    intro x
    exact ef a x.val
  dsimp only
  intro f g ef eg
  obtain ⟨k,hk,ek⟩ := factor f ef
  obtain ⟨l,hl,el⟩ := factor g eg
  have e := CutSynchronization.unique_point act tar hj hi k l ek el
  funext x
  rw [← hk x,← hl x,e]

include hh in
omit [Finite (A.Colour s s)] [Finite (A.Colour t t)] in
/-- Both strict sides of a real spoke are read by its exact fine colour. -/
theorem side_reads :
    let _ := D.ownerOrder
    let _ := D.dense
    let _ := D.noMin
    ∀ (f : X t → OpenCut (Owner h o)), RealEquivariant (globalAction D hall) f →
      ∀ {x x' : X s} {y y' : X t}, A.colour s t x y = A.colour s t x' y' →
        (OpenCut.principal (value h o x) < f y ↔ OpenCut.principal (value h o x') < f y') ∧
        (f y < OpenCut.principal (value h o x) ↔ f y' < OpenCut.principal (value h o x')) := by
  let _ := D.ownerOrder
  let _ := D.dense
  let _ := D.noMin
  dsimp only
  intro f ef x x' y y' hc
  obtain ⟨g,_,hg⟩ := full_edge_transitive hh s t (x,y) (x',y') hc
  have hx : g.forward s x = x' := congrArg Prod.fst hg
  have hy : g.forward t y = y' := congrArg Prod.snd hg
  rw [← hx,← hy,ef g y,← value_move D hall g x,← OpenCut.map_principal]
  exact ⟨(cutAction (globalAction D hall) g).strictMono.lt_iff_lt.symm,
    (cutAction (globalAction D hall) g).strictMono.lt_iff_lt.symm⟩

include hT z U hh

/-- The exact fine state of a real interior anchor on its upper ray. -/
theorem upper_ends :
    let _ := D.ownerOrder
    let _ := D.dense
    let _ := D.noMin
    ∀ (f : X t → OpenCut (Owner h o)), RealEquivariant (globalAction D hall) f →
      ∀ (x : X s) (y : X t), f y < OpenCut.principal (value h o x) →
        (∀ L : OpenCut (Owner h o), ∃ x' : X s, A.colour s t x' y = A.colour s t x y ∧
          L < OpenCut.principal (value h o x')) ∧
        (∀ L : OpenCut (Owner h o), f y < L → ∃ x' : X s,
          A.colour s t x' y = A.colour s t x y ∧ OpenCut.principal (value h o x') < L) := by
  let _ := D.ownerOrder
  let _ := D.dense
  let _ := D.noMin
  let _ := D.noMax
  dsimp only
  intro f ef x y hs
  let p := A.colour s t x y
  let V := SpokeValues (h := h) (o := o) p
  have hne : ∃ q, q ∈ V y := ⟨value h o x,x,rfl,rfl⟩
  have hside : ∀ q ∈ V y, f y < OpenCut.principal q := by
    rintro q ⟨a,ha,rfl⟩
    exact ((side_reads D hall hh f ef ha).2).mpr hs
  have hu : ∀ k : X t → OpenCut (Owner h o),
      (∀ g y, k (realAction g t y) = OpenCut.map (globalAction D hall g) (k y)) → k = f :=
    fun k ek => unique_real_map D hall hT z U hh k f ek ef
  obtain ⟨hup,hnear⟩ := upper_ray (fun g => realAction g t) (globalAction D hall) V
    (spoke_equivariant D hall p) (real_transitive (full_edge_transitive hh) t) f hu hne hside
  constructor
  · intro L
    obtain ⟨q,⟨a,ha,rfl⟩,hq⟩ := hup L
    exact ⟨a,ha,hq⟩
  · intro L hL
    obtain ⟨q,⟨a,ha,rfl⟩,hq⟩ := hnear L hL
    exact ⟨a,ha,hq⟩

/-- The exact fine state of a real interior anchor on its lower ray. -/
theorem lower_ends :
    let _ := D.ownerOrder
    let _ := D.dense
    let _ := D.noMin
    ∀ (f : X t → OpenCut (Owner h o)), RealEquivariant (globalAction D hall) f →
      ∀ (x : X s) (y : X t), OpenCut.principal (value h o x) < f y →
        (∀ L : OpenCut (Owner h o), ∃ x' : X s, A.colour s t x' y = A.colour s t x y ∧
          OpenCut.principal (value h o x') < L) ∧
        (∀ L : OpenCut (Owner h o), L < f y → ∃ x' : X s,
          A.colour s t x' y = A.colour s t x y ∧ L < OpenCut.principal (value h o x')) := by
  let _ := D.ownerOrder
  let _ := D.dense
  let _ := D.noMin
  let _ := D.noMax
  dsimp only
  intro f ef x y hs
  let p := A.colour s t x y
  let V := SpokeValues (h := h) (o := o) p
  have hne : ∃ q, q ∈ V y := ⟨value h o x,x,rfl,rfl⟩
  have hside : ∀ q ∈ V y, OpenCut.principal q < f y := by
    rintro q ⟨a,ha,rfl⟩
    exact ((side_reads D hall hh f ef ha).1).mpr hs
  have hu : ∀ k : X t → OpenCut (Owner h o),
      (∀ g y, k (realAction g t y) = OpenCut.map (globalAction D hall g) (k y)) → k = f :=
    fun k ek => unique_real_map D hall hT z U hh k f ek ef
  obtain ⟨hdown,hnear⟩ := lower_ray (fun g => realAction g t) (globalAction D hall) V
    (spoke_equivariant D hall p) (real_transitive (full_edge_transitive hh) t) f hu hne hside
  constructor
  · intro L
    obtain ⟨q,⟨a,ha,rfl⟩,hq⟩ := hdown L
    exact ⟨a,ha,hq⟩
  · intro L hL
    obtain ⟨q,⟨a,ha,rfl⟩,hq⟩ := hnear L hL
    exact ⟨a,ha,hq⟩

/-- For any two strict same-side states at a synchronized anchor, both
    ordered pair orientations have actual real triangle witnesses. -/
theorem mixed_orders :
    let _ := D.ownerOrder
    let _ := D.dense
    let _ := D.noMin
    ∀ (f : X t → OpenCut (Owner h o)), RealEquivariant (globalAction D hall) f →
      ∀ (x w : X s) (y : X t),
        (f y < OpenCut.principal (value h o x) ∧ f y < OpenCut.principal (value h o w)) ∨
        (OpenCut.principal (value h o x) < f y ∧ OpenCut.principal (value h o w) < f y) →
        (∃ a b : X s, A.colour s t a y = A.colour s t x y ∧
          A.colour s t b y = A.colour s t w y ∧ value h o a < value h o b) ∧
        (∃ a b : X s, A.colour s t a y = A.colour s t x y ∧
          A.colour s t b y = A.colour s t w y ∧ value h o b < value h o a) := by
  let _ := D.ownerOrder
  let _ := D.dense
  let _ := D.noMin
  dsimp only
  intro f ef x w y hs
  rcases hs with ⟨hx,hw⟩ | ⟨hx,hw⟩
  · obtain ⟨b,hb,hxb⟩ := (upper_ends D hall hT z U hh f ef w y hw).1 (OpenCut.principal (value h o x))
    obtain ⟨a,ha,hwa⟩ := (upper_ends D hall hT z U hh f ef x y hx).1 (OpenCut.principal (value h o w))
    exact ⟨⟨x,b,rfl,hb,OpenCut.principal_strictMono.lt_iff_lt.mp hxb⟩,
      ⟨a,w,ha,rfl,OpenCut.principal_strictMono.lt_iff_lt.mp hwa⟩⟩
  · obtain ⟨a,ha,haw⟩ := (lower_ends D hall hT z U hh f ef x y hx).1 (OpenCut.principal (value h o w))
    obtain ⟨b,hb,hbx⟩ := (lower_ends D hall hT z U hh f ef w y hw).1 (OpenCut.principal (value h o x))
    exact ⟨⟨a,w,ha,rfl,OpenCut.principal_strictMono.lt_iff_lt.mp haw⟩,
      ⟨x,b,rfl,hb,OpenCut.principal_strictMono.lt_iff_lt.mp hbx⟩⟩

include hall in
omit hT z U hh [Finite (A.Colour s s)] [Finite (A.Colour t t)] in
/-- The order on the reference quotient is exactly the forward colour
    readout on real representatives. -/
theorem forward_read :
    let _ := D.ownerOrder
    ∀ a b : X s, value h o a < value h o b ↔ D.Forward (A.colour s s a b) := by
  let _ := D.ownerOrder
  dsimp only
  intro a b
  rw [value_of_class (hall o a),value_of_class (hall o b),D.owner_lt]
  change (¬ E.r a b ∧ D.Forward (A.colour s s a b)) ↔ D.Forward (A.colour s s a b)
  exact ⟨And.right,fun hf => ⟨(RankSigns.rank_edge h (D.forward_rank hf) rfl).2,hf⟩⟩

/-- Both signs belong to every strict same-side mixed menu, in the
    original typed palette, including when the anchor has another sort. -/
theorem mixed_menu :
    let _ := D.ownerOrder
    let _ := D.dense
    let _ := D.noMin
    ∀ (f : X t → OpenCut (Owner h o)), RealEquivariant (globalAction D hall) f →
      ∀ (x w : X s) (y : X t),
        (f y < OpenCut.principal (value h o x) ∧ f y < OpenCut.principal (value h o w)) ∨
        (OpenCut.principal (value h o x) < f y ∧ OpenCut.principal (value h o w) < f y) →
        (∃ d : A.Colour s s, D.Forward d ∧ Triangle A s s t d (A.colour s t w y) (A.colour s t x y)) ∧
        (∃ d : A.Colour s s, RankColour E F d ∧ ¬ D.Forward d ∧
          Triangle A s s t d (A.colour s t w y) (A.colour s t x y)) := by
  let _ := D.ownerOrder
  let _ := D.dense
  let _ := D.noMin
  dsimp only
  intro f ef x w y hs
  obtain ⟨⟨a,b,ha,hb,hab⟩,⟨c,d,hc,hd,hdc⟩⟩ := mixed_orders D hall hT z U hh f ef x w y hs
  refine ⟨⟨A.colour s s a b,(forward_read D hall a b).mp hab,a,b,y,rfl,hb,ha⟩,?_⟩
  have he := D.forward_rank ((forward_read D hall d c).mp hdc)
  have hr : RankColour E F (A.colour s s c d) := by
    rw [A.colour_converse]
    exact RankSigns.converse_rank he
  exact ⟨A.colour s s c d,hr,fun h => lt_asymm hdc ((forward_read D hall c d).mpr h),c,d,y,rfl,hd,hc⟩

end Native
end NspFormalization.InteriorSpokeEnds
