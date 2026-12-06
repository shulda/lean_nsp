import NspFormalization.OrderedRankActions

namespace NspFormalization.CutMapFactorization
open CutRigidity
universe u v w

section Hulls
variable {B : Type u} {R : Type v} {G : Type w}
variable [LinearOrder R] [DenselyOrdered R] [NoMinOrder R] [NoMaxOrder R]
variable (E : Setoid B) (f : B → OpenCut R)

/-- The open convex hull in the reference order of the image of a class. -/
def Hull (x : B) (a : R) : Prop :=
  ∃ y z, E.r x y ∧ E.r x z ∧ f y < OpenCut.principal a ∧ OpenCut.principal a < f z

/-- Distinct classes have uniformly separated images. -/
def Separated : Prop := ∀ x y z w, E.r x y → E.r z w → ¬ E.r x z →
  (f x < f z ↔ f y < f w)

omit [NoMaxOrder R] in
theorem hull_class {x y : B} (h : E.r x y) (a : R) : Hull E f x a ↔ Hull E f y a := by
  constructor <;> rintro ⟨l,r,hl,hr,ha,hb⟩
  · exact ⟨l,r,E.iseqv.trans (E.iseqv.symm h) hl,E.iseqv.trans (E.iseqv.symm h) hr,ha,hb⟩
  · exact ⟨l,r,E.iseqv.trans h hl,E.iseqv.trans h hr,ha,hb⟩

omit [NoMaxOrder R] in
theorem hull_disjoint (sep : Separated E f) {x y : B} {a : R}
    (hx : Hull E f x a) (hy : Hull E f y a) : E.r x y := by
  by_contra hn
  obtain ⟨l,r,hl,hr,hla,har⟩ := hx
  obtain ⟨l',r',hl',hr',hla',har'⟩ := hy
  have h₁ := (sep x l y r' hl hr' hn).mpr (hla.trans har')
  have h₂ := (sep x r y l' hr hl' hn).mp h₁
  exact lt_asymm h₂ (hla'.trans har)

variable (act : G → B ≃ B) (tar : CutRigidity.Action G R)
variable (ei : ∀ g x y, E.r (act g x) (act g y) ↔ E.r x y)
variable (ef : ∀ g x, f (act g x) = cutAction tar g (f x))
include ei ef

omit [NoMaxOrder R] in
theorem hull_move (g : G) (x : B) (a : R) : Hull E f (act g x) (tar g a) ↔ Hull E f x a := by
  have cmp (y : B) :
      (f (act g y) < OpenCut.principal (tar g a) ↔ f y < OpenCut.principal a) ∧
      (OpenCut.principal (tar g a) < f (act g y) ↔ OpenCut.principal a < f y) := by
    rw [ef g y]
    rw [← OpenCut.map_principal (tar g) a]
    exact ⟨(cutAction tar g).strictMono.lt_iff_lt,(cutAction tar g).strictMono.lt_iff_lt⟩
  constructor
  · rintro ⟨l,r,hl,hr,ha,hb⟩
    obtain ⟨l',rfl⟩ := (act g).surjective l
    obtain ⟨r',rfl⟩ := (act g).surjective r
    exact ⟨l',r',(ei g x l').mp hl,(ei g x r').mp hr,(cmp l').1.mp ha,(cmp r').2.mp hb⟩
  · rintro ⟨l,r,hl,hr,ha,hb⟩
    exact ⟨act g l,act g r,(ei g x l).mpr hl,(ei g x r).mpr hr,(cmp l).1.mpr ha,(cmp r).2.mpr hb⟩

/-- Primitivity of the reference action collapses the image of every class,
    if images of different classes are separated. -/
theorem constant_on_class (hp : Primitive tar) (sep : Separated E f)
    (proper : ∀ x, ∃ y, ¬ E.r x y) (distinct : ∀ x y, ¬ E.r x y → f x ≠ f y)
    {x y : B} (hxy : E.r x y) : f x = f y := by
  by_contra hne
  have hpair : ∃ l r, E.r x l ∧ E.r x r ∧ f l < f r := by
    rcases lt_or_gt_of_ne hne with hl|hr
    · exact ⟨x,y,E.iseqv.refl x,hxy,hl⟩
    · exact ⟨y,x,hxy,E.iseqv.refl x,hr⟩
  obtain ⟨l,r,hl,hr,hlr⟩ := hpair
  obtain ⟨a,ha,ha'⟩ := OpenCut.principal_dense hlr
  obtain ⟨b,hb,hb'⟩ := OpenCut.principal_dense ha'
  have hxa : Hull E f x a := ⟨l,r,hl,hr,ha,ha'⟩
  have hxb : Hull E f x b := ⟨l,r,hl,hr,ha.trans hb,hb'⟩
  let K : Setoid R := ⟨fun a b => ∀ z, Hull E f z a ↔ Hull E f z b,
    ⟨fun _ _ => Iff.rfl,fun h z => (h z).symm,fun h k z => (h z).trans (k z)⟩⟩
  have hi : Invariant tar K.r := by
    intro g a b
    constructor
    · intro h z
      exact (hull_move E f act tar ei ef g z a).symm.trans
        ((h (act g z)).trans (hull_move E f act tar ei ef g z b))
    · intro h z
      obtain ⟨z',rfl⟩ := (act g).surjective z
      exact (hull_move E f act tar ei ef g z' a).trans
        ((h z').trans (hull_move E f act tar ei ef g z' b).symm)
  have hab : K.r a b := by
    intro z
    constructor
    · intro hz
      exact (hull_class E f (hull_disjoint E f sep hz hxa) b).mpr hxb
    · intro hz
      exact (hull_class E f (hull_disjoint E f sep hz hxb) a).mpr hxa
  have hall := hp K hi ⟨a,b,hab,fun h => (lt_irrefl (OpenCut.principal a)) (h ▸ hb)⟩
  obtain ⟨z,hz⟩ := proper x
  have hnot : ∃ c : R, ¬ Hull E f x c := by
    rcases lt_or_gt_of_ne (distinct x z hz) with h|h
    · obtain ⟨c,hc⟩ := exists_gt (f z)
      obtain ⟨d,hd,_⟩ := OpenCut.principal_dense hc
      refine ⟨d,?_⟩
      rintro ⟨l',r',hl',hr',_,hdr⟩
      exact lt_asymm ((sep x r' z z hr' (E.iseqv.refl z) hz).mp h) (hd.trans hdr)
    · obtain ⟨c,hc⟩ := exists_lt (f z)
      obtain ⟨d,_,hd⟩ := OpenCut.principal_dense hc
      refine ⟨d,?_⟩
      rintro ⟨l',r',hl',hr',hld,_⟩
      exact lt_asymm ((sep z z x l' (E.iseqv.refl z) hl' (fun h => hz (E.iseqv.symm h))).mp h) (hld.trans hd)
  obtain ⟨c,hc⟩ := hnot
  exact hc ((hall a c x).mp hxa)

end Hulls

section Native
open CutGeometry TopCuts RankTransversal RankOrdered RankSigns
open ReferenceRankPlacement ExteriorSpokeExtrema ExteriorSpokeCuts
open BinaryExtraction Cslib.Complexity
universe z
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {s : S}
variable {R : Type z} [LinearOrder R] [DenselyOrdered R] [NoMinOrder R] [NoMaxOrder R]
variable (tar : CutRigidity.Action (Relabelling A) R) (f : X s → OpenCut R)

def RealEquivariant : Prop := ∀ g x, f (g.forward s x) = cutAction tar g (f x)

/-- The full invariant cut on the source sort. -/
def FullCut (s : S) : Setoid (X s) := ⟨fun _ _ => True,⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩⟩

theorem topAdjacent {E : Setoid (X s)} (hE : IsTop A s E) : Adjacent (A := A) E (FullCut (X := X) s) := by
  refine ⟨hE.invariant,fun _ _ _ _ _ => Iff.rfl,fun _ _ _ => trivial,?_,?_⟩
  · intro href
    obtain ⟨a,b,hab⟩ := hE.proper
    exact hab (href a b trivial)
  · intro F hF _ hp
    apply hE.largest F hF
    by_contra hn
    exact hp (fun x y _ => by by_contra h; exact hn ⟨x,y,h⟩)

/-- The actual map of the real sort into its top owners. -/
def topValue {E : Setoid (X s)} (hE : IsTop A s E) (o x : X s) : Owner (topAdjacent hE) o :=
  Quotient.mk _ (ofClass (topAdjacent hE).upper o ⟨x,trivial⟩)

theorem topValue_eq {E : Setoid (X s)} (hE : IsTop A s E) (o x y : X s) :
    topValue hE o x = topValue hE o y ↔ E.r x y :=
  ⟨fun h => Quotient.exact (s := lowerCut (topAdjacent hE).upper o E) h,
    fun h => Quotient.sound (s := lowerCut (topAdjacent hE).upper o E) h⟩

omit [DenselyOrdered R] [NoMinOrder R] [NoMaxOrder R] in
/-- Actual fine pair alignment reads comparisons and equality of cuts. -/
theorem reads (hh : (full A).EdgeTransitive) (ef : RealEquivariant tar f)
    {a b c d : X s} (hc : A.colour s s a b = A.colour s s c d) :
    (f a < f b ↔ f c < f d) ∧ (f a = f b ↔ f c = f d) := by
  obtain ⟨g,_,hg⟩ := hh s s (a,b) (c,d) hc
  have ha : g.forward s a = c := congrArg Prod.fst hg
  have hb : g.forward s b = d := congrArg Prod.snd hg
  rw [← ha,← hb,ef g a,ef g b]
  exact ⟨(cutAction tar g).strictMono.lt_iff_lt.symm,(cutAction tar g).injective.eq_iff.symm⟩

omit [DenselyOrdered R] [NoMinOrder R] [NoMaxOrder R] in
theorem kernel_proper (tt : Transitive tar) (ef : RealEquivariant tar f) (o : X s) :
    Proper (Setoid.ker f) := by
  obtain ⟨a,ha⟩ := (f o).nonempty
  obtain ⟨b,hb⟩ := (f o).proper
  obtain ⟨g,hg⟩ := tt a b
  refine ⟨g.forward s o,o,?_⟩
  intro he
  have hfix : OpenCut.map (tar g) (f o) = f o := (ef g o).symm.trans he
  have hmem : tar g a ∈ OpenCut.map (tar g) (f o) := by
    rw [OpenCut.mem_map,(tar g).symm_apply_apply]
    exact ha
  rw [hfix,hg] at hmem
  exact hb hmem

omit [DenselyOrdered R] [NoMinOrder R] [NoMaxOrder R] in
theorem separates_top (hh : (full A).EdgeTransitive) (tt : Transitive tar) (ef : RealEquivariant tar f)
    {E : Setoid (X s)} (hE : IsTop A s E) {x y : X s} (hxy : ¬ E.r x y) : f x ≠ f y := by
  have hi : ColourInvariant (A.colour s s) (Setoid.ker f) := by
    intro a b c d hc
    exact (reads tar f hh ef hc).2
  exact fun he => hxy (hE.largest _ hi (kernel_proper tar f tt ef x) _ _ he)

section Ordered
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)] [Infinite (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (tt : Transitive tar) (tp : Primitive tar) (ef : RealEquivariant tar f)
variable {E : Setoid (X s)} (hE : IsTop A s E) (o : X s)
include hn hh hno tt ef

omit [DenselyOrdered R] [NoMinOrder R] [NoMaxOrder R] in
/-- The existence of a cut map rules out recurrence at the actual top rank. -/
theorem ordered_top : Nonempty (Data (topAdjacent hE) o) := by
  let H := FullCut (X := X) s
  let h := topAdjacent hE
  obtain ⟨x,y,hxy⟩ := hE.proper
  have neq := separates_top tar f (full_edge_transitive hh) tt ef hE hxy
  have pair : ∃ a b : X s, ¬ E.r a b ∧ f a < f b := by
    rcases lt_or_gt_of_ne neq with he|he
    · exact ⟨x,y,hxy,he⟩
    · exact ⟨y,x,fun he => hxy (E.iseqv.symm he),he⟩
  obtain ⟨a,b,hab,hf⟩ := pair
  have hrank : RankColour E H (A.colour s s a b) := ⟨a,b,rfl,trivial,hab⟩
  rcases RankRecurrent.rank_cases hn hh hno h o (top_above_floor hE) with hr|hd
  · obtain ⟨i,j,k,hij,hjk,hik⟩ := (RankRecurrent.mono_and_cyclic hn hh hno h o (top_above_floor hE) hr hrank).2
    have hki : A.colour s s k i = A.colour s s a b := by
      rw [A.colour_converse s s i k,hik]
      exact DiagramGlue.converse_twice ⟨a,b,rfl⟩
    have h₁ := (reads tar f (full_edge_transitive hh) ef hij).1.mpr hf
    have h₂ := (reads tar f (full_edge_transitive hh) ef hjk).1.mpr hf
    have h₃ := (reads tar f (full_edge_transitive hh) ef hki).1.mpr hf
    exact (lt_irrefl (f i) (h₁.trans (h₂.trans h₃))).elim
  · exact hd

omit [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)] [Infinite (X s)]
  [DenselyOrdered R] [NoMinOrder R] [NoMaxOrder R] hn hno tt in
/-- Comparison of cuts has the same sign on every two forward fine colours. -/
theorem same_sign (D : Data (topAdjacent hE) o)
    {a b c d : X s} (hab : ¬ E.r a b) (hcd : ¬ E.r c d)
    (hs : D.Forward (A.colour s s a b) ↔ D.Forward (A.colour s s c d)) :
    f a < f b ↔ f c < f d := by
  have hp : RankColour E (FullCut (X := X) s) (A.colour s s a b) := ⟨a,b,rfl,trivial,hab⟩
  have hq : RankColour E (FullCut (X := X) s) (A.colour s s c d) := ⟨c,d,rfl,trivial,hcd⟩
  constructor
  · intro h
    obtain ⟨x,y,z,hxy,hyz,hxz⟩ := uniform_triangle D hh hp hp hq Iff.rfl hs
    exact (reads tar f (full_edge_transitive hh) ef hxz).1.mp
      (((reads tar f (full_edge_transitive hh) ef hxy).1.mpr h).trans
        ((reads tar f (full_edge_transitive hh) ef hyz).1.mpr h))
  · intro h
    obtain ⟨x,y,z,hxy,hyz,hxz⟩ := uniform_triangle D hh hq hq hp Iff.rfl hs.symm
    exact (reads tar f (full_edge_transitive hh) ef hxz).1.mp
      (((reads tar f (full_edge_transitive hh) ef hxy).1.mpr h).trans
        ((reads tar f (full_edge_transitive hh) ef hyz).1.mpr h))

omit [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)] [Infinite (X s)]
  [DenselyOrdered R] [NoMinOrder R] [NoMaxOrder R] hn hno tt in
theorem top_separated (D : Data (topAdjacent hE) o) : Separated E f := by
  let Q := Owner (topAdjacent hE) o
  let : LinearOrder Q := D.ownerOrder
  let q (x : X s) : Q := topValue hE o x
  have qlt (x y : X s) : q x < q y ↔ ¬ E.r x y ∧ D.Forward (A.colour s s x y) :=
    D.owner_lt (ofClass (topAdjacent hE).upper o ⟨x,trivial⟩) (ofClass (topAdjacent hE).upper o ⟨y,trivial⟩)
  intro a b c d hab hcd hac
  have hbd : ¬ E.r b d := fun h => hac (E.iseqv.trans hab (E.iseqv.trans h (E.iseqv.symm hcd)))
  have h₁ : q a = q b := (topValue_eq hE o a b).mpr hab
  have h₂ : q c = q d := (topValue_eq hE o c d).mpr hcd
  have h₃ : q a < q c ↔ q b < q d := by rw [h₁,h₂]
  rw [qlt,qlt] at h₃
  exact same_sign tar f hh ef hE o D hac hbd ⟨fun h => (h₃.mp ⟨hac,h⟩).2,fun h => (h₃.mpr ⟨hbd,h⟩).2⟩

include tp
omit [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)] [Infinite (X s)] hn hno in
/-- Every actual invariant top class has a single image cut. -/
theorem top_kernel (D : Data (topAdjacent hE) o) : ∀ x y, f x = f y ↔ E.r x y := by
  let act (g : Relabelling A) : X s ≃ X s :=
    ⟨g.forward s,g.backward s,g.backward_forward s,g.forward_backward s⟩
  have ei (g : Relabelling A) (x y : X s) : E.r (act g x) (act g y) ↔ E.r x y :=
    hE.invariant _ _ _ _ (g.preserves s s x y)
  have proper (x : X s) : ∃ y, ¬ E.r x y := by
    obtain ⟨a,b,hab⟩ := hE.proper
    by_cases h : E.r x a
    · exact ⟨b,fun h' => hab (E.iseqv.trans (E.iseqv.symm h) h')⟩
    · exact ⟨a,h⟩
  have hd (x y : X s) (he : ¬ E.r x y) := separates_top tar f (full_edge_transitive hh) tt ef hE he
  intro x y
  exact ⟨fun he => by by_contra hn; exact hd x y hn he,
    fun he => constant_on_class E f act tar ei ef tp (top_separated tar f hh ef hE o D) proper hd he⟩

/-- The map factors through the actual ordered top as a dense equivariant injection. -/
theorem factor_top : ∃ D : Data (topAdjacent hE) o,
    ∃ k : Owner (topAdjacent hE) o → OpenCut R,
    (∀ x, k (topValue hE o x) = f x) ∧ Function.Injective k ∧ DenseImage k ∧
    (let _ := D.ownerOrder
     Equivariant (OrderedRankActions.globalAction D (fun _ _ => trivial)) (cutAction tar) k ∧
       (StrictMono k ∨ StrictAnti k)) := by
  obtain ⟨D⟩ := ordered_top tar f hn hh hno tt ef hE o
  let Q := Owner (topAdjacent hE) o
  let : LinearOrder Q := D.ownerOrder
  have hk := top_kernel tar f hh tt tp ef hE o D
  let k : Q → OpenCut R := Quotient.lift (fun x : Point (topAdjacent hE).upper o => f x.val)
    (fun x y h => (hk x.val y.val).mpr h)
  have hi : Function.Injective k := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y h
    exact Quotient.sound ((hk x.val y.val).mp h)
  let act := OrderedRankActions.globalAction D (fun _ _ => trivial)
  have he : Equivariant act (cutAction tar) k := by
    intro g a
    refine Quotient.inductionOn a ?_
    intro x
    change f (g.forward s x.val) = cutAction tar g (f x.val)
    exact ef g x.val
  let : Nonempty Q := ⟨topValue hE o o⟩
  have hd := dense_cut_of_primitive act tar tp k he
  obtain ⟨_,_,_,hu⟩ := OrderedRankActions.global_inputs D hh (fun _ _ => trivial)
  exact ⟨D,k,fun _ => rfl,hi,hd,he,monotone_or_antitone act (cutAction tar) hu k hi he⟩

end Ordered
end Native
end NspFormalization.CutMapFactorization
