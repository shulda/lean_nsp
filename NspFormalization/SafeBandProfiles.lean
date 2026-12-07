import NspFormalization.SafeNativeRowCompiler
import NspFormalization.ProfileNormalization

namespace NspFormalization.SafeBandProfiles
open OrderPlacement OrderPlacement.LocalOrder SafeNativeRowCompiler
open ExteriorProfiles ProfileNormalization TwoBlockRepair ComponentRepair
universe v a
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {J : S → Type v} {g : Assignment J X} {Q : Type a} [LinearOrder Q]
variable (L : LocalOrder A g Q) (D : DomainReader L)

/-- The two actual domain tests make the exterior rule symmetric, even
    on palette entries which are not realized by a strict edge. -/
def exteriorRule : Rule A Unit where
  outside _ s t e := ¬ (D.allowed s e.1 e.2.1 ∧ D.allowed t e.1 e.2.2)
  symmetric _ s t e := by
    change ¬ (D.allowed t e.1 e.2.2 ∧ D.allowed s e.1 e.2.1) ↔ _
    rw [and_comm]

theorem exactOutside : ExactOutside L (exteriorRule L D) () := by
  intro s t r x y z hx hy _
  change ¬ (D.allowed s r (A.colour s r x z) ∧ D.allowed t r (A.colour t r y z)) ↔ _
  rw [D.reads s r x z hx,D.reads t r y z hy,and_self]

/-- Any participating sort can provide the actual anchor for repair. -/
def fibreLink (ref : S) : L.FibreLink ref where
  sameList t c := D.allowed ref t (A.converse t ref c)
  reads t x y hy := by
    rw [← A.colour_converse]
    exact (D.reads ref t y x hy).symm

/-- Exact profile witnesses at the given actual edge. -/
theorem profile_iff_exterior (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    {s t : S} {x : X s} {y : X t} (hx : L.Domain s x) (hy : L.Domain t y)
    (hne : L.value s x ≠ L.value t y) (e : Entry A s t) :
    (exteriorRule L D).Profile () (A.colour s t x y) e ↔
    ∃ z : X e.1, ¬ L.Domain e.1 z ∧ A.colour s e.1 x z = e.2.1 ∧ A.colour t e.1 y z = e.2.2 := by
  constructor
  · intro h
    obtain ⟨z,hx',hy'⟩ := (exteriorRule L D).witness () hh x y h
    refine ⟨z,(exactOutside L D s t e.1 x y z hx hy hne).mp ?_,hx',hy'⟩
    change ¬ (D.allowed s e.1 (A.colour s e.1 x z) ∧ D.allowed t e.1 (A.colour t e.1 y z))
    rw [hx',hy']; exact h.1
  · rintro ⟨z,hz,hx',hy'⟩
    have hp := (exteriorRule L D).actual_entry () x y z ((exactOutside L D s t e.1 x y z hx hy hne).mpr hz)
    have he : Rule.spokes (A := A) x y z = e := by
      cases e with
      | mk r pair => cases pair; simp_all [Rule.spokes]
    rwa [he] at hp


section Normalize
variable {E : S → Type v} {B : Type v} [LinearOrder B] {V : B → S → Type v}
variable (band : B → Nat)

/-- Only strict pairs in the same band are hidden. The partition and the
    order of blocks are fixed; exterior and tied edges stay visible. -/
noncomputable def bandLayout : Layout (All E V) Unit := by
  classical
  intro e
  exact match e.1.2,e.2.2 with
    | .inr p,.inr q => if p.1 ≠ q.1 ∧ band p.1 = band q.1 then some () else none
    | _,_ => none

theorem hidden_iff {s t : S} {i j : B} (x : V i s) (y : V j t) :
    bandLayout (E := E) band (⟨s,.inr ⟨i,x⟩⟩,⟨t,.inr ⟨j,y⟩⟩) = some () ↔
      i ≠ j ∧ band i = band j := by
  classical
  simp [bandLayout]

theorem affected_hidden {i j : B} (hne : i ≠ j) (hb : band i = band j)
    (e : Edge (All E V)) (he : affected (V := V) (E := E) i j e) :
    bandLayout band e = some () := by
  rcases e with ⟨⟨s,x⟩,⟨t,y⟩⟩
  cases x with
  | inl x => exact False.elim he
  | inr x =>
    cases y with
    | inl y => exact False.elim he
    | inr y =>
      obtain ⟨i',x⟩ := x
      obtain ⟨j',y⟩ := y
      change selectedPair i j i' j' at he
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (hidden_iff (E := E) band x y).mpr ⟨hne,hb⟩
      · exact (hidden_iff (E := E) band x y).mpr ⟨Ne.symm hne,hb.symm⟩

variable (frame : Assignment E X)

/-- The actual ordered component, including every exterior variable. -/
def Eligible (f : Assignment (All E V) X) : Prop :=
  (∀ s x, f s (.inl x) = frame s x) ∧
  ∃ val : B → Q, StrictMono val ∧ ∀ i s (x : V i s),
    L.Domain s (f s (.inr ⟨i,x⟩)) ∧ L.value s (f s (.inr ⟨i,x⟩)) = val i

omit [LinearOrder B] in
def allowed (e : Edge (All E V)) (c : Colour A e) : Prop :=
  ∃ b : Bool, SignRealized L b c

variable [Finite S] [∀ s t, Finite (A.Colour s t)]
variable [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q]
variable {ref : S} (P : SafeComponentIndependence.Geometry L ref)
variable (hn : ∀ F : S → Type v, TriangleNormal A F)
variable (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (hf : Component.MixedFreedom (C := L))
variable (hE : FiniteFamily E) (hV : ∀ b, FiniteFamily (V b))
variable (hblocks : FiniteFamily (Vertices V)) (hne : ∀ b, Nonempty (Sigma (V b)))
variable (hext : ∀ s x, ¬ L.Domain s (frame s x))

include P hn hh hf hE hV hblocks hne hext in
/-- Construct the eligible improvement required by the finite potential,
    using actual pair repair, not an abstract normalization hypothesis. -/
theorem repair_complete : RepairComplete (exteriorRule L D) (bandLayout band)
    (Eligible L frame) (allowed (E := E) (V := V) L) := by
  intro f hgood e k hk c hc hinc _
  obtain ⟨hfixed,val,hord,hm⟩ := hgood
  let C : Component L (exteriorRule L D) () E B V := {
    frame := fun s x => f s (.inl x)
    point := fun i s x => f s (.inr ⟨i,x⟩)
    finiteFrame := hE
    finiteBlocks := hV
    finiteVertices := hblocks
    nonemptyBlock := hne
    value := val
    distinct := hord.injective
    domain := fun i s x => (hm i s x).1
    same := fun i s x => (hm i s x).2
    exterior := by intro s x; rw [hfixed]; exact hext s x
    outside_iff := by
      intro i j hij s t r x y z
      exact exactOutside L D s t r _ _ z (hm i s x).1 (hm j t y).1
        (by rw [(hm i s x).2,(hm j t y).2]; exact fun he => hij (hord.injective he)) }
  have oldEq : old C = f := by
    funext s x
    cases x <;> rfl
  have good (charts : C.Charts) (F : C.Assembly charts) : Eligible L frame F.actual :=
    ⟨fun s x => (F.frameFixed s x).trans (hfixed s x),F.values,F.ordered,
      fun i s x => ⟨F.domain i s x,F.same i s x⟩⟩
  cases k
  rcases e with ⟨⟨s,x⟩,⟨t,y⟩⟩
  cases x with
  | inl x => simp [bandLayout] at hk
  | inr x =>
    cases y with
    | inl y => simp [bandLayout] at hk
    | inr y =>
      obtain ⟨i,x⟩ := x
      obtain ⟨j,y⟩ := y
      obtain ⟨hij,hb⟩ := (hidden_iff (E := E) band x y).mp hk
      rcases lt_or_gt_of_ne hij with h | h
      · obtain ⟨charts,F,hed,hp⟩ := improve_component C (exactOutside L D) hord (bandLayout band) h
          (affected_hidden band hij hb) x y c hc hinc hf hn hh (fibreLink L D) P.triangles P.colour P.forward P.menu P.dense
        exact ⟨F.actual,good charts F,oldEq ▸ hed,hp⟩
      · obtain ⟨charts,F,hed,hp⟩ := improve_component_reverse C (exactOutside L D) hord (bandLayout band) h
          (affected_hidden band hij.symm hb.symm) y x c hc hinc hf hn hh (fibreLink L D) P.triangles P.colour P.forward P.menu P.dense
        exact ⟨F.actual,good charts F,oldEq ▸ hed,hp⟩

include P hn hh hf hE hV hblocks hne hext in
/-- Simultaneous maximality of every hidden strict edge, retaining the
    complete finite exterior and the strict order of the child blocks. -/
theorem normalize_bands (f : Assignment (All E V) X) (hgood : Eligible L frame f) :
    ∃ z, Eligible L frame z ∧ Extends (exteriorRule L D) (bandLayout band) f z ∧
      Normalized (exteriorRule L D) (bandLayout band) (allowed L) z :=
  ProfileNormalization.normalize (exteriorRule L D) (bandLayout band) (Eligible L frame) (allowed L)
    (hE.sum hblocks) (repair_complete L D band frame P hn hh hf hE hV hblocks hne hext) f hgood

end Normalize


section Freedom
open SafeComponentIndependence SafeNativeRowPlacement BinaryExtraction
variable [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q]
variable {ref : S} (P : Geometry L ref)
variable (hn : ∀ F : S → Type v, TriangleNormal A F)
variable (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)

include P hn hh in
/-- Every participating image is cofinal, by actual placement over the
    empty exterior. -/
theorem image_cofinal (s : S) (b : Q) (h : ∃ x, L.Domain s x) :
    ∃ x, L.Domain s x ∧ b < L.value s x := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨r,hr⟩ := exists_gt b
  let e : Assignment (EmptyFamily S) X := fun _ z => nomatch z.down
  have he : FiniteFamily (EmptyFamily.{0,v} S) := ⟨[],by rintro ⟨t,⟨z⟩⟩; cases z⟩
  obtain ⟨m,_,hm⟩ := move_block L ref P hn hh e he (fun _ : PUnit.{v+1} => s)
    (fun _ => x) (L.value s x) b r hr (fun _ => hx) (fun _ => rfl)
    (Or.inl (by intro t z; cases z.down))
  exact ⟨m.forward s x,(hm PUnit.unit).1,(hm PUnit.unit).2.1⟩

include P hn hh D in
/-- Each forward mixed spoke is unbounded over any actual fixed vertex of
    its starting sort. Align the initial endpoint, then move one block
    within the open ray over that singleton. -/
theorem above_spoke {s t : S} (z : X s) (hz : L.Domain s z)
    {c : A.Colour s t} (hc : L.MixedForward s t c) : L.AboveSpoke z c := by
  obtain ⟨x,y,hx,hy,hxy,hc⟩ := hc
  obtain ⟨m,hm⟩ := CoordinateForest.sort_transitive (full_edge_transitive hh) s x z
  change m.forward s x = z at hm
  let y' := m.forward t y
  have hcol : A.colour s t z y' = A.colour s t x y := by
    rw [← hm]; exact m.preserves s t x y
  have hd : L.Domain t y' := (D.reads s t z y' hz).mp
    (hcol.symm ▸ (D.reads s t x y hx).mpr hy)
  have hl : L.value s z < L.value t y' := (L.reads s t z y' hz hd).mpr
    (hcol.symm ▸ (L.reads s t x y hx hy).mp hxy)
  intro b
  obtain ⟨l,hl'⟩ := exists_gt (max (L.value s z) b)
  obtain ⟨r,hr⟩ := exists_gt l
  have hzl : L.value s z ≤ l := (le_max_left _ _).trans (le_of_lt hl')
  have hbl : b < l := lt_of_le_of_lt (le_max_right _ _) hl'
  obtain ⟨a,ha,hmove⟩ := move_block L ref P hn hh (unaryAssignment z) (refSlot_finite s)
    (fun _ : PUnit.{v+1} => t) (fun _ => y') (L.value t y') l r hr
    (fun _ => hd) (fun _ => rfl)
    (Or.inr ⟨L.value s z,by rintro u ⟨⟨h⟩⟩ _; subst u; rfl,Or.inl ⟨hl,hzl⟩⟩)
  have hfix : a.forward s z = z := ha s ⟨⟨rfl⟩⟩
  refine ⟨a.forward t y',(hmove PUnit.unit).1,lt_trans hbl (hmove PUnit.unit).2.1,?_⟩
  rw [← hfix]
  exact (a.preserves s t z y').trans (hcol.trans hc)

include P hn hh D in
theorem freedom_of_prepend (hJ : FiniteFamily J) (hpre : (L.reference ref P.dense).PrependRule) :
    Component.MixedFreedom (C := L) :=
  Component.mixedFreedom_of_reference P.link hn hh P.triangles P.colour P.forward P.dense hJ hpre
    (fun _ _ z hz _ hc => above_spoke L D P hn hh z hz hc) (image_cofinal L P hn hh)

end Freedom

section Reverse
open SafeComponentIndependence
/-- Reversal uses the genuine converse lists, keeping all actual domains. -/
abbrev reverseOrder : LocalOrder A g Qᵒᵈ where
  value := L.value
  domainList := L.domainList
  lessList s t c := L.lessList t s (A.converse s t c)
  reads s t x y hx hy := by
    change L.value t y < L.value s x ↔ _
    rw [← A.colour_converse]
    exact L.reads t s y x hy hx

def reverseReader : DomainReader (reverseOrder L) where
  allowed := D.allowed
  reads := D.reads

theorem forward_reverse {s t : S} {c : A.Colour s t} (h : L.MixedForward s t c) :
    (reverseOrder L).MixedForward t s (A.converse s t c) := by
  obtain ⟨x,y,hx,hy,hxy,hc⟩ := h
  exact ⟨y,x,hy,hx,hxy,(A.colour_converse s t x y).trans (congrArg (A.converse s t) hc)⟩

theorem reverse_forward {s t : S} {c : A.Colour s t} (h : (reverseOrder L).MixedForward s t c) :
    L.MixedForward t s (A.converse s t c) := by
  obtain ⟨x,y,hx,hy,hxy,hc⟩ := h
  exact ⟨y,x,hy,hx,hxy,(A.colour_converse s t x y).trans (congrArg (A.converse s t) hc)⟩

theorem reverse_freedom (h : Component.MixedFreedom (C := L)) : Component.MixedFreedom (C := reverseOrder L) := by
  intro s t r p q d hp hq hd
  obtain ⟨a,b,c,hab,hbc,hac⟩ := h r t s _ _ _
    (reverse_forward L hq) (reverse_forward L hp) (reverse_forward L hd)
  have real {s t : S} {p : A.Colour s t} (hp : (reverseOrder L).MixedForward s t p) : ∃ x y, A.colour s t x y = p := by
    obtain ⟨x,y,_,_,_,hc⟩ := hp; exact ⟨x,y,hc⟩
  refine ⟨c,b,a,?_,?_,?_⟩
  · rw [A.colour_converse,hbc,DiagramGlue.converse_twice (real hp)]
  · rw [A.colour_converse,hab,DiagramGlue.converse_twice (real hq)]
  · rw [A.colour_converse,hac,DiagramGlue.converse_twice (real hd)]

theorem freedom_of_reverse (h : Component.MixedFreedom (C := reverseOrder L)) : Component.MixedFreedom (C := L) := by
  intro s t r p q d hp hq hd
  obtain ⟨a,b,c,hab,hbc,hac⟩ := h r t s _ _ _
    (forward_reverse L hq) (forward_reverse L hp) (forward_reverse L hd)
  have real {s t : S} {p : A.Colour s t} (hp : L.MixedForward s t p) : ∃ x y, A.colour s t x y = p := by
    obtain ⟨x,y,_,_,_,hc⟩ := hp; exact ⟨x,y,hc⟩
  refine ⟨c,b,a,?_,?_,?_⟩
  · rw [A.colour_converse,hbc,DiagramGlue.converse_twice (real hp)]
  · rw [A.colour_converse,hab,DiagramGlue.converse_twice (real hq)]
  · rw [A.colour_converse,hac,DiagramGlue.converse_twice (real hd)]

variable {ref : S} (P : Geometry L ref)

def reverseGeometry : Geometry (reverseOrder L) ref where
  link := ⟨P.link.sameList,P.link.reads⟩
  triangles := by
    intro p q d hp hq hd
    obtain ⟨a,b,c,hab,hbc,hac⟩ := P.triangles _ _ _
      (reverse_forward L hq) (reverse_forward L hp) (reverse_forward L hd)
    refine ⟨c,b,a,?_,?_,?_⟩
    · rw [A.colour_converse,hbc,DiagramGlue.converse_twice (hp.realized (reverseOrder L))]
    · rw [A.colour_converse,hab,DiagramGlue.converse_twice (hq.realized (reverseOrder L))]
    · rw [A.colour_converse,hac,DiagramGlue.converse_twice (hd.realized (reverseOrder L))]
  colour := A.converse ref ref P.colour
  forward := forward_reverse L P.forward
  menu := by
    intro t z x y hx hy hs
    have hs' : L.SameSide t z x y := by
      change ¬ L.Domain t z ∨ (L.value t z < L.value ref x ∧ L.value t z < L.value ref y) ∨
        (L.value ref x < L.value t z ∧ L.value ref y < L.value t z)
      exact hs.elim Or.inl (fun h => h.elim (fun h => Or.inr (Or.inr h)) (fun h => Or.inr (Or.inl h)))
    have hm := P.menu t z x y hx hy hs'
    exact ⟨hm.2,by rw [DiagramGlue.converse_twice (P.forward.realized L)]; exact hm.1⟩
  dense a b hab := by
    obtain ⟨x,hx,hb,ha⟩ := P.dense b a hab
    exact ⟨x,hx,ha,hb⟩

end Reverse


section NativeFreedom
open SafeComponentIndependence Cslib.Complexity
variable [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q]
variable [Finite S] [DecidableEq S] [∀ t, Countable (X t)] [∀ t r, Finite (A.Colour t r)]
variable {ref : S} (P : Geometry L ref)
variable (hn : ∀ F : S → Type v, TriangleNormal A F)
variable (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include P hn hh D hno in
/-- The actual safe geometry and nonhardness imply mixed triangle freedom.
    The choice of prepend orientation is not a new hypothesis. -/
theorem freedom_of_nonhard (hJ : FiniteFamily J) : Component.MixedFreedom (C := L) := by
  obtain ⟨x,_,hx,_,_,_⟩ := P.forward
  let R := L.reference ref P.dense
  rcases R.uniform_orientation hJ hh ⟨x,hx⟩ with h | h | hbad
  · exact freedom_of_prepend L D P hn hh hJ h
  · apply freedom_of_reverse L
    exact freedom_of_prepend (reverseOrder L) (reverseReader L D) (reverseGeometry L P) hn hh hJ h
  · exact (StandardNonhard.no_nae hno (fun _ => relocates_of_homogeneous hh) hbad).elim

variable {E : S → Type v} {B : Type v} [LinearOrder B] {V : B → S → Type v}
include P hn hh D hno in
/-- The band normalization uses only actual safe geometry, nonhardness,
    and the finite typed partition into strictly ordered child blocks. -/
theorem normalize_of_nonhard (hJ : FiniteFamily J) (band : B → Nat) (frame : Assignment E X)
    (hE : FiniteFamily E) (hV : ∀ b, FiniteFamily (V b))
    (hblocks : FiniteFamily (Vertices V)) (hne : ∀ b, Nonempty (Sigma (V b)))
    (hext : ∀ s x, ¬ L.Domain s (frame s x))
    (f : Assignment (All E V) X) (hgood : Eligible L frame f) :
    ∃ z, Eligible L frame z ∧ Extends (exteriorRule L D) (bandLayout band) f z ∧
      Normalized (exteriorRule L D) (bandLayout band) (allowed L) z :=
  normalize_bands L D band frame P hn hh (freedom_of_nonhard L D P hn hh hno hJ) hE hV hblocks hne hext f hgood

end NativeFreedom

section SafeSelf
variable {ref : S} {d : A.Colour ref ref}
variable (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
include hh in
/-- The safe reference colour and its converse dominate every strict
    reference self profile, using actual exterior witnesses. -/
theorem safe_self_includes (hm : L.SafeMenu d) {c : A.Colour ref ref}
    (hc : ∃ b : Bool, SignRealized L b c) :
    (exteriorRule L D).Includes () c d ∧ (exteriorRule L D).Includes () c (A.converse ref ref d) := by
  obtain ⟨b,x,y,hx,hy,hs,hc⟩ := hc
  have hne : L.value ref x ≠ L.value ref y := by
    cases b
    · exact ne_of_gt hs
    · exact ne_of_lt hs
  rw [← hc]
  have both (e : Entry A ref ref) (he : (exteriorRule L D).Profile () (A.colour ref ref x y) e) :
      (exteriorRule L D).Profile () d e ∧ (exteriorRule L D).Profile () (A.converse ref ref d) e := by
    obtain ⟨z,hz,hxz,hyz⟩ := (profile_iff_exterior L D hh hx hy hne e).mp he
    have h := hm e.1 z x y hx hy (Or.inl hz)
    have hp := h.1.swap12.swap23
    have hq := h.2.swap12.swap23
    rw [← A.colour_converse, ← A.colour_converse,hxz,hyz] at hp hq
    exact ⟨⟨he.1,hp⟩,⟨he.1,hq⟩⟩
  exact ⟨fun e he => (both e he).1,fun e he => (both e he).2⟩

include hh in
/-- Maximal strict self profiles coincide with the safe profile. -/
theorem safe_self_maximal (hm : L.SafeMenu d) (hd : L.Forward d)
    {c : A.Colour ref ref} (hc : ∃ b : Bool, SignRealized L b c)
    (hmax : ∀ z, (∃ b : Bool, SignRealized L b z) →
      (exteriorRule L D).Includes () c z → (exteriorRule L D).Includes () z c) :
    (exteriorRule L D).Includes () c d ∧ (exteriorRule L D).Includes () d c := by
  have h := (safe_self_includes L D hh hm hc).1
  exact ⟨h,hmax d ⟨true,hd⟩ h⟩

end SafeSelf


section NativeReader
open TopSlice SafeComponentOrder CutGeometry RankTransversal RankOrdered ReferenceRankPlacement
open TopCuts CutMapFactorization BinaryExtraction OrbitAvoidance CoordinateForest RankSigns
open SafeComponentIndependence Cslib.Complexity
universe y
variable {Y : Type y} (C : Chart A Y) (q : Y)
variable {s : S} {E F : Setoid (X s)} (h : Adjacent (A := A) E F) (o : X s)
variable (hf : ∀ x : X s, C.value s x = some q ↔ F.r o x)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (U : SafeSliceAnchorApplication.SliceData C q h o hf hh)

/-- The concrete native component reads membership from any of its
    participating real points, not necessarily its reference sort. -/
noncomputable abbrev componentReader : let _ := U.ownerOrder;
    DomainReader (SafeNativeMenu.component C q h o hf hh U) := by
  let _ := U.ownerOrder
  let K := SafeSliceRank.top C q h o hf hh
  let p := SafeSliceRank.base C q o hf
  exact nativeReader C q (nativeAct C q K p U) (nativeBase C q K p U) p hh

end NativeReader

section NativeParent
open TopSlice SafeComponentOrder CutGeometry RankTransversal RankOrdered ReferenceRankPlacement
open TopCuts CutMapFactorization BinaryExtraction OrbitAvoidance CoordinateForest RankSigns
open SafeComponentIndependence Cslib.Complexity
variable {s : S} {E F : Setoid (X s)} (h : Adjacent (A := A) E F) (o : X s)
variable [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)] [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (D₀ : Data h o) (floorE : AboveFloor A s E) (floorF : AboveFloor A s F)
variable {H : S → Type v} {B : Type v} [LinearOrder B] {V : B → S → Type v}
include hn hh hno D₀ floorE floorF in
/-- Native normalization at a named actual above-floor parent. Every
    geometric input is obtained from the checked native parent library. -/
theorem parent_normalize
    (U : SafeSliceAnchorApplication.SliceData (SafeParentChart.chart h.upper) (Quotient.mk F o) h o
      (SafeSliceAnchorApplication.parentFibre h o hh hno floorF) hh)
    (band : B → Nat) (frame : Assignment H X) (hH : FiniteFamily H) (hV : ∀ b, FiniteFamily (V b))
    (hblocks : FiniteFamily (Vertices V)) (hne : ∀ b, Nonempty (Sigma (V b))) :
    let _ := U.ownerOrder;
    let C := SafeParentChart.chart h.upper;
    let q := Quotient.mk F o;
    let hf := SafeSliceAnchorApplication.parentFibre h o hh hno floorF;
    let L := SafeNativeMenu.component C q h o hf hh U;
    let D := componentReader C q h o hf hh U;
    ∀ f : Assignment (All H V) X, Eligible L frame f → (∀ s x, ¬ L.Domain s (frame s x)) →
      ∃ z, Eligible L frame z ∧ Extends (exteriorRule L D) (bandLayout band) f z ∧
        Normalized (exteriorRule L D) (bandLayout band) (allowed L) z := by
  let _ := U.ownerOrder
  let _ := U.dense
  let _ := U.noMin
  let _ := U.noMax
  let C := SafeParentChart.chart h.upper
  let q := Quotient.mk F o
  let hf := SafeSliceAnchorApplication.parentFibre h o hh hno floorF
  let L := SafeNativeMenu.component C q h o hf hh U
  let D := componentReader C q h o hf hh U
  change ∀ f : Assignment (All H V) X, Eligible L frame f → (∀ s x, ¬ L.Domain s (frame s x)) →
    ∃ z, Eligible L frame z ∧ Extends (exteriorRule L D) (bandLayout band) f z ∧
      Normalized (exteriorRule L D) (bandLayout band) (allowed L) z
  intro f hgood hext
  obtain ⟨P⟩ := parent_geometry h o hn hh hno D₀ floorE floorF U
  exact normalize_of_nonhard L D P hn hh hno (refSlot_finite s) band frame hH hV hblocks hne hext f hgood

end NativeParent

end NspFormalization.SafeBandProfiles
