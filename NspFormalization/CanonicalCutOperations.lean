import NspFormalization.NativeSiteRecurrence
import NspFormalization.OwnerSupportStabilizers
import NspFormalization.TransportSupportCancellation
import NspFormalization.CoordinateCombination

namespace NspFormalization.CanonicalCutOperations
open ActualCutForest CoordinateForest OrbitAvoidance BinaryExtraction CutGeometry CoordinateCharts
open OwnerSupportStabilizers
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Induced
variable (c : CutIndex A)

noncomputable def rep (q : c.Point) : X c.sort := Classical.choose (Quotient.mk_surjective q)

theorem rep_eq (q : c.Point) : Quotient.mk c.cut (rep c q) = q :=
  Classical.choose_spec (Quotient.mk_surjective q)

/-- The descended operation is defined by real representatives, without a
    fine-colour interpretation on quotient pairs. -/
noncomputable def induced {n : Nat} (f : Operation X n) (x : Fin n → c.Point) : c.Point :=
  Quotient.mk c.cut (f c.sort (fun i => rep c (x i)))

theorem compatible {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (x y : Fin n → X c.sort) (h : ∀ i, c.cut.r (x i) (y i)) :
    c.cut.r (f c.sort x) (f c.sort y) := by
  obtain ⟨i,hi⟩ := hf (⟨c.sort,x⟩,⟨c.sort,y⟩)
  exact (c.invariant _ _ _ _ hi).mpr (h i)

theorem induced_eq {n : Nat} {f : Operation X n} (hf : ListPreserving A f) (x : Fin n → X c.sort) :
    induced c f (fun i => Quotient.mk c.cut (x i)) = Quotient.mk c.cut (f c.sort x) := by
  apply Quotient.sound
  exact compatible c hf _ _ (fun i => Quotient.exact (rep_eq c _))

theorem induced_projection {n : Nat} (i : Fin n) (x : Fin n → c.Point) :
    induced c (projection i) x = x i := rep_eq c _

theorem induced_compose {n m : Nat} {f : Operation X n} {fs : Fin n → Operation X m}
    (hf : ListPreserving A f) (x : Fin m → c.Point) :
    induced c (compose f fs) x = induced c f (fun i => induced c (fs i) x) := by
  let r (i : Fin m) := rep c (x i)
  change Quotient.mk c.cut (f c.sort (fun i => fs i c.sort r)) =
    induced c f (fun i => Quotient.mk c.cut (fs i c.sort r))
  exact (induced_eq c hf _).symm

/-- A graph of an actual equivariant map, pulled back to the real sorts,
    is a list of fine colours. -/
theorem graph_invariant {d : CutIndex A} (hh : (full A).EdgeTransitive) (m : CutIndex.Map c d)
    (x x' : X c.sort) (y y' : X d.sort)
    (he : A.colour c.sort d.sort x y = A.colour c.sort d.sort x' y') :
    (m (Quotient.mk c.cut x) = Quotient.mk d.cut y ↔
      m (Quotient.mk c.cut x') = Quotient.mk d.cut y') := by
  obtain ⟨g,_,hg⟩ := hh c.sort d.sort (x,y) (x',y') he
  have hx : c.action.act g (Quotient.mk c.cut x) = Quotient.mk c.cut x' :=
    congrArg (Quotient.mk c.cut) (congrArg Prod.fst hg)
  have hy : d.action.act g (Quotient.mk d.cut y) = Quotient.mk d.cut y' :=
    congrArg (Quotient.mk d.cut) (congrArg Prod.snd hg)
  rw [← hx,← hy,m.equivariant]
  exact ⟨congrArg (d.action.act g),fun e => d.action.act_injective g e⟩

/-- Naturality holds even between different real sorts or different
    representatives of a single owner kind. -/
theorem map_commutes {d : CutIndex A} (hh : (full A).EdgeTransitive) (m : CutIndex.Map c d)
    {n : Nat} {f : Operation X n} (hf : ListPreserving A f) (x : Fin n → c.Point) :
    m (induced c f x) = induced d f (fun i => m (x i)) := by
  let r (i : Fin n) := rep c (x i)
  let t (i : Fin n) := rep d (m (x i))
  have h (i : Fin n) : m (Quotient.mk c.cut (r i)) = Quotient.mk d.cut (t i) := by
    rw [rep_eq,rep_eq]
  obtain ⟨i,hi⟩ := hf (⟨c.sort,r⟩,⟨d.sort,t⟩)
  exact (graph_invariant c hh m _ _ _ _ hi).mpr (h i)

omit c in
theorem injective_of_alias {c d : CutIndex A} (hh : (full A).EdgeTransitive)
    (m : CutIndex.Map c d) (hm : Function.Bijective m) {n : Nat} {f : Operation X n}
    (hf : ListPreserving A f) :
    Function.Injective (induced c f) ↔ Function.Injective (induced d f) := by
  constructor
  · intro hi x y he
    let e := Equiv.ofBijective m hm
    let a (i : Fin n) := e.symm (x i)
    let b (i : Fin n) := e.symm (y i)
    have ha : (fun i => m (a i)) = x := funext (fun i => e.apply_symm_apply _)
    have hb : (fun i => m (b i)) = y := funext (fun i => e.apply_symm_apply _)
    have h := map_commutes c hh m hf a
    have k := map_commutes c hh m hf b
    rw [ha] at h; rw [hb] at k
    have hab := hi (hm.1 (h.trans (he.trans k.symm)))
    rw [← ha,← hb,hab]
  · intro hi x y he
    have h := congrArg (fun q => m q) he
    rw [map_commutes c hh m hf,map_commutes c hh m hf] at h
    have e := hi h
    exact funext (fun i => hm.1 (congrFun e i))

end Induced

section OrbitPalette
variable (c : CutIndex A)

/-- The pair colours on a cut quotient are its actual orbitals under the
    original real group, not the fine colours of arbitrary representatives. -/
def pairOrbit : Setoid (c.Point × c.Point) where
  r p q := ∃ g : Relabelling A, c.action.act g p.1 = q.1 ∧ c.action.act g p.2 = q.2
  iseqv := by
    refine ⟨fun p => ⟨1,c.action.one_act _,c.action.one_act _⟩,?_,?_⟩
    · rintro a b ⟨g,h₁,h₂⟩
      exact ⟨g⁻¹,by rw [← h₁,c.action.inv_act],by rw [← h₂,c.action.inv_act]⟩
    · rintro a b d ⟨g,h₁,h₂⟩ ⟨k,j₁,j₂⟩
      exact ⟨k*g,by rw [c.action.mul_act,h₁,j₁],by rw [c.action.mul_act,h₂,j₂]⟩

abbrev orbitColour := Quotient (pairOrbit c)

def colourOf (a b : c.Point) : orbitColour c := Quotient.mk _ (a,b)

theorem colourOf_iff (a b d e : c.Point) : colourOf c a b = colourOf c d e ↔
    ∃ g : Relabelling A, c.action.act g a = d ∧ c.action.act g b = e :=
  ⟨fun h => Quotient.exact (s := pairOrbit c) h,fun h => Quotient.sound (s := pairOrbit c) h⟩

noncomputable def orbitPalette (hh : (full A).EdgeTransitive) : Palette Unit (fun _ => c.Point) where
  Colour _ _ := orbitColour c
  colour _ _ := colourOf c
  identity _ := colourOf c (Classical.choice c.nonempty) (Classical.choice c.nonempty)
  identity_iff _ a b := by
    constructor
    · intro he
      obtain ⟨g,h,k⟩ := (colourOf_iff c _ _ _ _).mp he
      exact c.action.act_injective g (h.trans k.symm)
    · rintro rfl
      obtain ⟨g,h⟩ := c.transitive hh a (Classical.choice c.nonempty)
      exact (colourOf_iff c _ _ _ _).mpr ⟨g,h,h⟩
  converse _ _ := Quotient.lift (fun p : c.Point × c.Point => colourOf c p.2 p.1) (by
    rintro a b ⟨g,h,k⟩
    exact (colourOf_iff c _ _ _ _).mpr ⟨g,k,h⟩)
  colour_converse _ _ _ _ := rfl

/-- Fine colours that never occur may use any readout; all realized
    colours have a unique actual orbital readout. -/
noncomputable def read (p : A.Colour c.sort c.sort) : orbitColour c := by
  classical
  exact if h : ∃ e : Edge X c.sort c.sort, BinaryExtraction.colour A e = p then
    colourOf c (Quotient.mk c.cut h.choose.1) (Quotient.mk c.cut h.choose.2)
  else colourOf c (Classical.choice c.nonempty) (Classical.choice c.nonempty)

theorem reads (hh : (full A).EdgeTransitive) (x y : X c.sort) :
    colourOf c (Quotient.mk c.cut x) (Quotient.mk c.cut y) = read c (A.colour c.sort c.sort x y) := by
  classical
  let p := A.colour c.sort c.sort x y
  have h : ∃ e : Edge X c.sort c.sort, BinaryExtraction.colour A e = p := ⟨(x,y),rfl⟩
  change _ = read c p
  rw [read,dite_eq_left h]
  obtain ⟨g,_,hg⟩ := hh c.sort c.sort (x,y) h.choose h.choose_spec.symm
  exact (colourOf_iff c _ _ _ _).mpr ⟨g,
    congrArg (Quotient.mk c.cut) (congrArg Prod.fst hg),
    congrArg (Quotient.mk c.cut) (congrArg Prod.snd hg)⟩

noncomputable def coordinate (hh : (full A).EdgeTransitive) :
    Coordinate A c.sort (orbitPalette c hh) where
  value := Quotient.mk c.cut
  onto := Quotient.mk_surjective
  read := read c
  reads := reads c hh
  lift_edges a b d e he := by
    obtain ⟨g,h,k⟩ := (colourOf_iff c _ _ _ _).mp he
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective a
    obtain ⟨y,rfl⟩ := Quotient.mk_surjective b
    exact ⟨x,y,g.forward c.sort x,g.forward c.sort y,rfl,rfl,h,k,(g.preserves _ _ _ _).symm⟩

theorem finite_colours [Finite (A.Colour c.sort c.sort)] (hh : (full A).EdgeTransitive) :
    Finite (orbitColour c) := by
  apply Finite.of_surjective (read c)
  intro q
  obtain ⟨⟨a,b⟩,rfl⟩ := Quotient.mk_surjective q
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective a
  obtain ⟨y,rfl⟩ := Quotient.mk_surjective b
  exact ⟨A.colour c.sort c.sort x y,(reads c hh x y).symm⟩

theorem coordinate_induced_eq (hh : (full A).EdgeTransitive) {n : Nat} {f : Operation X n}
    (hf : ListPreserving A f) (x : Fin n → c.Point) :
    (coordinate c hh).induced f () x = induced c f x := by
  let z (i : Fin n) := rep c (x i)
  have he : (fun i => Quotient.mk c.cut (z i)) = x := funext (fun i => rep_eq c _)
  rw [← he]
  exact ((coordinate c hh).induced_eq hf z).trans (induced_eq c hf z).symm

end OrbitPalette

section Common
variable [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]

noncomputable def family (hh : (full A).EdgeTransitive) : CoordinateCharts.Family A (InfiniteKind A) where
  sort k := (pick k.val).sort
  carrier k := (pick k.val).Point
  palette k := orbitPalette (pick k.val) hh
  coord k := coordinate (pick k.val) hh

/-- Simultaneous fine canonicity on all canonical owner types follows
    from the already established individual injective witnesses. -/
theorem common_injection (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
    (hi : ∀ k : InfiniteKind A, ∃ f : Operation X 2, ListPreserving A f ∧
      Function.Injective (induced (pick k.val) f)) :
    ∃ f : Operation X 2, ListPreserving A f ∧ Canonical A f ∧
      ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f) := by
  classical
  let : Countable S := inferInstance
  let : Finite (CutIndex.Kind A) := CutIndex.kind_finite
  let : Finite (InfiniteKind A) := Finite.of_injective Subtype.val Subtype.val_injective
  let : Fintype (InfiniteKind A) := Fintype.ofFinite _
  let ht := full_edge_transitive hh
  let F := family ht
  obtain ⟨f,hf,hcan,hinj⟩ := F.common_injection hh (Finset.univ.toList) (by
    intro k _
    obtain ⟨f,hf,hi⟩ := hi k
    refine ⟨f,hf,fun x y h => hi ?_⟩
    change (Fin 2 → (pick k.val).Point) at x y
    exact (coordinate_induced_eq (pick k.val) ht hf x).symm.trans
      (h.trans (coordinate_induced_eq (pick k.val) ht hf y)))
  refine ⟨f,hf,hcan,fun k x y h => ?_⟩
  apply hinj k (Finset.mem_toList.mpr (Finset.mem_univ _))
  exact (coordinate_induced_eq (pick k.val) ht hf x).trans
    (h.trans (coordinate_induced_eq (pick k.val) ht hf y).symm)

end Common
end NspFormalization.CanonicalCutOperations


namespace NspFormalization.CanonicalCutOperations
open ActualCutForest CoordinateForest OrbitAvoidance BinaryExtraction CutGeometry CoordinateCharts
open OwnerSupportStabilizers DirectedWalks
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Sections
variable (c : CutIndex A)

def pullback (E : Setoid c.Point) : Setoid (X c.sort) where
  r x y := E.r (Quotient.mk c.cut x) (Quotient.mk c.cut y)
  iseqv := ⟨fun _ => E.iseqv.refl _,E.iseqv.symm,E.iseqv.trans⟩

theorem pullback_invariant (hh : (full A).EdgeTransitive) (E : Setoid c.Point)
    (hE : ColourInvariant ((orbitPalette c hh).colour () ()) E) :
    ColourInvariant (A.colour c.sort c.sort) (pullback c E) := by
  intro x y z w he
  apply hE
  change colourOf c (Quotient.mk c.cut x) (Quotient.mk c.cut y) =
    colourOf c (Quotient.mk c.cut z) (Quotient.mk c.cut w)
  rw [reads c hh,reads c hh,he]

theorem cut_refines_pullback (E : Setoid c.Point) : Refines c.cut (pullback c E) := by
  intro x y he
  change E.r (Quotient.mk c.cut x) (Quotient.mk c.cut y)
  rw [Quotient.sound he]

/-- A finite section on the orbital palette pulls back to an equally
    finite section of the real invariant cuts. -/
theorem pullback_section_finite (F E : Setoid c.Point) (o : X c.sort)
    (hf : Finite (Quotient (Coordinate.restrictedSetoid F E (Quotient.mk c.cut o)))) :
    Finite (Quotient (Coordinate.restrictedSetoid (pullback c F) (pullback c E) o)) := by
  let r (x : CutClass (pullback c E) o) : CutClass E (Quotient.mk c.cut o) :=
    ⟨Quotient.mk c.cut x.val,x.property⟩
  let lift : Quotient (Coordinate.restrictedSetoid (pullback c F) (pullback c E) o) →
      Quotient (Coordinate.restrictedSetoid F E (Quotient.mk c.cut o)) :=
    Quotient.lift (fun x => Quotient.mk _ (r x)) (fun _ _ h => Quotient.sound h)
  have hi : Function.Injective lift := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y he
    exact Quotient.sound (Quotient.exact (s := Coordinate.restrictedSetoid F E (Quotient.mk c.cut o)) he)
  let : Finite (Quotient (Coordinate.restrictedSetoid F E (Quotient.mk c.cut o))) := hf
  exact Finite.of_injective lift hi

/-- A strict finite section above the matching floor would contradict
    the actual real cut-chain classification. -/
theorem noFiniteSections (hh : (full A).EdgeTransitive) (hfree : CutChain.ObstructionFree A)
    (ha : PointAlign (A.colour c.sort c.sort)) : Coordinate.NoFiniteSections (orbitPalette c hh) := by
  intro F E hF hE href q hf a b
  by_contra hn
  obtain ⟨o,rfl⟩ := Quotient.mk_surjective q
  let F' := pullback c F
  let E' := pullback c E
  have hFinv := pullback_invariant c hh F hF
  have hEinv := pullback_invariant c hh E hE
  have hr : Refines F' E' := fun x y h => href _ _ h
  have hs : ¬ Refines E' F' := by
    intro h
    apply hn
    have hab : E.r a.val b.val := E.iseqv.trans (E.iseqv.symm a.property) b.property
    obtain ⟨x,hx⟩ := Quotient.mk_surjective a.val
    obtain ⟨y,hy⟩ := Quotient.mk_surjective b.val
    have hx' : E'.r x y := by change E.r (Quotient.mk c.cut x) (Quotient.mk c.cut y); rwa [hx,hy]
    have he := h x y hx'
    change F.r (Quotient.mk c.cut x) (Quotient.mk c.cut y) at he
    rwa [hx,hy] at he
  let : Finite (Quotient (Coordinate.restrictedSetoid F' E' o)) := pullback_section_finite c F E o hf
  obtain ⟨_,hm⟩ := CutChain.finite_section hfree F' E' hFinv hEinv ha hr hs o
  exact hs (fun x y h => cut_refines_pullback c F x y (c.floor E' hEinv hm x y h))

/-- Orbital return paths on the real sort project to genuine returns on
    the quotient palette, independently of representative choices. -/
theorem recurrent_of_real (hh : (full A).EdgeTransitive)
    (hr : ∀ x y : X c.sort, ∃ n, Directed (fun a b => A.colour c.sort c.sort a b =
      A.colour c.sort c.sort x y) y n x) :
    ∀ x y : c.Point, ∃ n, Directed (fun a b => (orbitPalette c hh).colour () () a b =
      (orbitPalette c hh).colour () () x y) y n x := by
  intro x y
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Quotient.mk_surjective y
  obtain ⟨n,h⟩ := hr a b
  refine ⟨n,h.map (Quotient.mk c.cut) ?_⟩
  intro x y he
  change colourOf c (Quotient.mk c.cut x) (Quotient.mk c.cut y) = colourOf c (Quotient.mk c.cut a) (Quotient.mk c.cut b)
  rw [reads c hh,reads c hh,he]

end Sections

section Native
open Cslib.Complexity
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)]

/-- At every separated pair there is an actual adjacent rank above the
    given cut, so only the ranks above the matching floor must recur. -/
theorem recurrent_of_ranks (c : CutIndex A)
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hr : NativeSiteRecurrence.RecurrentRanks A) :
    ∀ x y : c.Point, ∃ n, Directed (fun a b => (orbitPalette c (full_edge_transitive hh)).colour () () a b =
      (orbitPalette c (full_edge_transitive hh)).colour () () x y) y n x := by
  intro x y
  by_cases he : x = y
  · subst y; exact ⟨0,.nil _⟩
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Quotient.mk_surjective y
  have hsep : ¬ c.cut.r a b := fun h => he (Quotient.sound h)
  obtain ⟨E,H,k,hE,hH,hn⟩ := ExteriorRankMenu.adjacent_of_pair
    (fun F G hF hG => StandardNonhard.comparable hno hh F G hF hG) c.invariant hsep
  have hfloor : TopCuts.AboveFloor A c.sort E := fun F hF hm x y h => hE x y (c.floor F hF hm x y h)
  have hret := hr c.sort E H k hfloor (A.colour c.sort c.sort a b) ⟨a,b,rfl,hH,hn⟩
  let ht := full_edge_transitive hh
  let P : SiteReturnRamsey.PairData (fun (g : Relabelling A) (x : X c.sort) => g.forward c.sort x)
      (A.colour c.sort c.sort) := {
    transitive := sort_transitive ht c.sort
    invariant := fun g x y => g.preserves _ _ _ _
    align := fun x y z w hc => by
      obtain ⟨g,_,hg⟩ := ht c.sort c.sort (x,y) (z,w) hc
      exact ⟨g,congrArg Prod.fst hg,congrArg Prod.snd hg⟩ }
  obtain ⟨n,hw⟩ := SiteReturnRamsey.back_of_return P hret (x := a) (y := b) rfl
  refine ⟨n,hw.map (Quotient.mk c.cut) ?_⟩
  intro x y hxy
  change colourOf c (Quotient.mk c.cut x) (Quotient.mk c.cut y) = colourOf c (Quotient.mk c.cut a) (Quotient.mk c.cut b)
  rw [reads c ht,reads c ht,hxy]

variable [∀ s, Countable (X s)]

/-- On recurrent owner orbitals, native nonhardness supplies every required
    individual witness and hence one common canonical owner injection. -/
theorem common_recurrent (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hr : ∀ k : InfiniteKind A, ∀ x y : (pick k.val).Point,
      ∃ n, Directed (fun a b => (orbitPalette (pick k.val) (full_edge_transitive hh)).colour () () a b =
        (orbitPalette (pick k.val) (full_edge_transitive hh)).colour () () x y) y n x) :
    ∃ f : Operation X 2, ListPreserving A f ∧ Canonical A f ∧
      ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f) := by
  classical
  let : Countable S := inferInstance
  apply common_injection hh
  intro k
  let c := pick k.val
  let ht := full_edge_transitive hh
  let : Finite ((orbitPalette c ht).Colour () ()) := finite_colours c ht
  obtain ⟨a,b,hab⟩ := c.proper
  have hne : ∃ a b : c.Point, a ≠ b := ⟨Quotient.mk c.cut a,Quotient.mk c.cut b,fun h => hab (Quotient.exact h)⟩
  have hfree := StandardNonhard.obstructionFree hno hh
  rcases (coordinate c ht).recurrent_injection_or_obstruction hh hne
      (noFiniteSections c ht hfree (BinarySections.pointAlign_of_homogeneous hh c.sort))
      (hr k) with ⟨f,hf,_,hi⟩ | ho
  · refine ⟨f,hf,fun x y he => hi ?_⟩
    rw [coordinate_induced_eq c ht hf,coordinate_induced_eq c ht hf,he]
  · exact (hfree.noNAE ho).elim

theorem common_of_recurrentRanks (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hr : NativeSiteRecurrence.RecurrentRanks A) :
    ∃ f : Operation X 2, ListPreserving A f ∧ Canonical A f ∧
      ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f) :=
  common_recurrent hh hno (fun k => recurrent_of_ranks (pick k.val) hh hno hr)

end Native
end NspFormalization.CanonicalCutOperations

namespace NspFormalization.CanonicalCutOperations
open ActualCutForest CoordinateForest OrbitAvoidance BinaryExtraction CutGeometry CoordinateCharts
open OwnerSupportStabilizers TransportSupportCancellation
universe v i j
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Encoding

abbrev Carrier (k : InfiniteKind A) := (pick k.val).Point

noncomputable def binary (f : Operation X 2) (k : InfiniteKind A) : Carrier k × Carrier k → Carrier k :=
  fun p => induced (pick k.val) f (two p.1 p.2)

theorem binary_injective (f : Operation X 2) (k : InfiniteKind A)
    (hi : Function.Injective (induced (pick k.val) f)) : Function.Injective (binary f k) := by
  intro x y he
  have h := hi he
  exact Prod.ext (congrFun h 0) (by simpa using congrFun h 1)

/-- Read an actual positive-arity term formed by iterating the same
    ambient binary operation on the input tuple. -/
def iteratedOp (f : Operation X 2) (n : Nat) : Operation X (n+1) :=
  fun s => iterated (fun p => f s (two p.1 p.2)) n

theorem iterated_preserves {f : Operation X 2} (hf : ListPreserving A f) (n : Nat) :
    ListPreserving A (iteratedOp f n) := by
  induction n with
  | zero => exact projection_preserves 0
  | succ n ih =>
    rintro ⟨⟨s,x⟩,⟨t,y⟩⟩
    let x' (i : Fin (n+1)) := x i.succ
    let y' (i : Fin (n+1)) := y i.succ
    obtain ⟨r,hr⟩ := hf (⟨s,two (x 0) (iteratedOp f n s x')⟩,
      ⟨t,two (y 0) (iteratedOp f n t y')⟩)
    change A.colour s t (iteratedOp f (n+1) s x) (iteratedOp f (n+1) t y) =
      A.colour s t (two (x 0) (iteratedOp f n s x') r)
        (two (y 0) (iteratedOp f n t y') r) at hr
    rcases fin2_cases r with rfl | rfl
    · exact ⟨0,hr⟩
    · obtain ⟨r,he⟩ := ih (⟨s,x'⟩,⟨t,y'⟩)
      exact ⟨r.succ,(by simpa only [two_one] using hr : _ = A.colour s t (iteratedOp f n s x') (iteratedOp f n t y')).trans he⟩

theorem iterated_induced {f : Operation X 2} (hf : ListPreserving A f) (n : Nat)
    (k : InfiniteKind A) (x : Fin (n+1) → Carrier k) :
    induced (pick k.val) (iteratedOp f n) x = iterated (binary f k) n x := by
  let c := pick k.val
  let r (i : Fin (n+1)) := rep c (x i)
  have he : (fun i => Quotient.mk c.cut (r i)) = x := funext (fun i => rep_eq c _)
  change Quotient.mk c.cut (iteratedOp f n c.sort r) = _
  unfold iteratedOp
  rw [iterated_read (Quotient.mk c.cut) (fun p => f c.sort (two p.1 p.2)) (binary f k) ?_ n r,he]
  intro a b
  unfold binary
  have e : (fun i => Quotient.mk c.cut (two a b i)) = two (Quotient.mk c.cut a) (Quotient.mk c.cut b) := by
    funext i; rcases fin2_cases i with rfl | rfl <;> simp
  rw [← e,induced_eq c hf]

theorem iterated_injective_on_kind {f : Operation X 2} (hf : ListPreserving A f) (n : Nat)
    (k : InfiniteKind A) (hi : Function.Injective (induced (pick k.val) f)) :
    Function.Injective (induced (pick k.val) (iteratedOp f n)) := by
  intro x y he
  rw [iterated_induced hf,iterated_induced hf] at he
  exact iterated_injective (binary f k) (binary_injective f k hi) n he

/-- Any existing positive-arity operation can be made injective on the
    owner kinds by one genuine ambient composition. -/
def enhance (f : Operation X 2) (n : Nat) (g : Operation X (n+1)) : Operation X (n+1) :=
  compose f (two g (iteratedOp f n))

theorem enhance_preserves {f : Operation X 2} (hf : ListPreserving A f) (n : Nat)
    {g : Operation X (n+1)} (hg : ListPreserving A g) : ListPreserving A (enhance f n g) :=
by
  apply compose_preserves hf
  intro i
  rcases fin2_cases i with rfl | rfl
  · exact hg
  · simpa only [two_one] using iterated_preserves hf n

theorem enhance_injective_on_kind {f : Operation X 2} (hf : ListPreserving A f) (n : Nat)
    (g : Operation X (n+1)) (k : InfiniteKind A) (hi : Function.Injective (induced (pick k.val) f)) :
    Function.Injective (induced (pick k.val) (enhance f n g)) := by
  intro x y he
  unfold enhance at he
  rw [induced_compose _ hf,induced_compose _ hf] at he
  have h := congrFun (hi he) 1
  have he' : induced (pick k.val) (iteratedOp f n) x = induced (pick k.val) (iteratedOp f n) y := by simpa only [two_one] using h
  exact iterated_injective_on_kind hf n k hi he'

/-- The actual canonical owner values retain a single common matching of
    positions after cancellation of the whole argument product. -/
theorem cancel_owner_support {I : Type i} {J : Type j} {n : Nat}
    {f : Operation X 2} (hf : ListPreserving A f)
    (hi : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f))
    (x : I → Σ k : InfiniteKind A, Fin (n+1) → Carrier k)
    (y : J → Σ k : InfiniteKind A, Fin (n+1) → Carrier k)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (h : Set.range (pack (fun k => induced (pick k.val) (iteratedOp f n)) ∘ x) =
      Set.range (pack (fun k => induced (pick k.val) (iteratedOp f n)) ∘ y)) :
    ∃ e : I ≃ J, (∀ a, x a = y (e a)) ∧ (∀ a r, atArgument r (x a) = atArgument r (y (e a))) :=
  cancel_support _ (fun k => iterated_injective_on_kind hf n k (hi k)) x y hx hy h

end Encoding
end NspFormalization.CanonicalCutOperations
