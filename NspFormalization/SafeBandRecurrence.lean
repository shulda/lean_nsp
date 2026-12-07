import NspFormalization.SafeBandListReduction
import NspFormalization.TransversalRecurrence

set_option maxHeartbeats 1500000

namespace NspFormalization.SafeBandRecurrence
open AgeExtensionSchedule SafeBandCorrespondence SafeBandProjectedAP SafeBandProjectedAge
open SafeBandListReduction SafeBandProfiles SafeBandUniform ExteriorProfiles ProfileNormalization
open TwoBlockRepair OrderPlacement OrderPlacement.LocalOrder SafeComponentIndependence TopSlice
open BinaryExtraction Cslib.Complexity DirectedWalks TransversalRecurrence
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y T : Type v} {C : Chart A Y} {n : T → Nat}
attribute [local instance] Atlas.order

section Finite
variable {B : Type} {Z : B → Type v}
/-- A finite family of indices concentrated at a single sort. -/
abbrev Single (c : B) (I : Type v) (d : B) := I × ULift.{v} (PLift (d = c))

def slot (c : B) {I : Type v} (i : I) : Single c I c := (i,⟨⟨rfl⟩⟩)

def display {c : B} {I : Type v} (f : I → Z c) : Assignment (Single c I) Z :=
  fun _ x => x.2.down.down.symm ▸ f x.1

@[simp] theorem display_slot {c : B} {I : Type v} (f : I → Z c) (i : I) :
    display f c (slot c i) = f i := rfl

theorem single_finite (c : B) (I : Type v) [Finite I] : FiniteFamily (Single c I) := by
  let : Finite (Sigma (Single c I)) := Finite.of_surjective
    (fun i : I => (⟨c,slot c i⟩ : Sigma (Single c I))) (by
      rintro ⟨d,i,⟨⟨h⟩⟩⟩
      subst d
      exact ⟨i,rfl⟩)
  exact FiniteFamily.of_finite

end Finite

section Pairs
variable (H : Atlas C T)

/-- The visible fine label can be recovered without any realizability premise. -/
theorem visible_read {s u : S} {l m : T → Nat} {x : X s} {y : X u} {p : A.Colour s u}
    (h : H.project l m x y = Sum.inl p) :
    (¬ ∃ k, H.HiddenAt k l m x y) ∧ A.colour s u x y = p := by
  have hv : ¬ ∃ k, H.HiddenAt k l m x y := by
    rintro ⟨k,hk⟩
    rw [H.project_hidden hk] at h
    cases h
  exact ⟨hv,Sum.inl.inj ((H.project_visible hv).symm.trans h)⟩

/-- A maximal strict profile has a maximal representative of either sign. -/
theorem maximal_sign [Finite S] [∀ s u, Finite (A.Colour s u)]
    (G : AtlasGeometry H) (normal : ∀ F : S → Type v, TriangleNormal A F)
    (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (k : T × Y) {s u : S} {p : A.Colour s u}
    (hp : StrictPalette (H.chart k.1 k.2) s u p)
    (hm : BlockPair.Maximal (C := H.chart k.1 k.2)
      (R := exteriorRule (H.chart k.1 k.2) (H.reader k.1 k.2)) (level := ()) p)
    (b : Bool) :
    ∃ d : A.Colour s u, SignRealized (H.chart k.1 k.2) b d ∧
      H.profile k d = H.profile k p ∧ BlockPair.Maximal (C := H.chart k.1 k.2)
        (R := exteriorRule (H.chart k.1 k.2) (H.reader k.1 k.2)) (level := ()) d := by
  let : DenselyOrdered (H.Value k.1 k.2) := G.dense k.1 k.2
  let : NoMinOrder (H.Value k.1 k.2) := G.noMin k.1 k.2
  let : NoMaxOrder (H.Value k.1 k.2) := G.noMax k.1 k.2
  let L := H.chart k.1 k.2
  let R := exteriorRule L (H.reader k.1 k.2)
  let g := G.geo k.1 k.2
  obtain ⟨d,hd,hi⟩ := sign_enlarge (exactOutside L (H.reader k.1 k.2)) b
    ((strict_iff_sign L).mp hp) normal hom g.link g.triangles g.colour g.forward g.menu g.dense
  have hj : R.Includes () d p := hm d ⟨b,hd⟩ hi
  refine ⟨d,hd,?_,?_⟩
  · ext e
    exact ⟨hj e,hi e⟩
  · intro e he hde
    exact R.includes_trans () (hm e he (R.includes_trans () hi hde)) hi

/-- Reversing the endpoints preserves maximality among realized strict
    candidates, with the appropriate converse operation on colours. -/
theorem maximal_converse_at (k : T × Y) {s u : S} {p : A.Colour s u}
    (hp : StrictPalette (H.chart k.1 k.2) s u p)
    (hm : BlockPair.Maximal (C := H.chart k.1 k.2)
      (R := exteriorRule (H.chart k.1 k.2) (H.reader k.1 k.2)) (level := ()) p) :
    BlockPair.Maximal (C := H.chart k.1 k.2)
      (R := exteriorRule (H.chart k.1 k.2) (H.reader k.1 k.2)) (level := ()) (A.converse s u p) := by
  let L := H.chart k.1 k.2
  let R := exteriorRule L (H.reader k.1 k.2)
  obtain ⟨x,y,hx,hy,hne,hxy⟩ := hp
  intro d hd hi
  obtain ⟨z,w,hz,hw,hn,he⟩ := (strict_iff_sign L).mpr hd
  have hrev : StrictPalette L s u (A.converse u s d) := by
    refine ⟨w,z,hw,hz,hn.symm,?_⟩
    rw [A.colour_converse,he]
  have hinc := R.includes_converse () (show ∃ a b, A.colour u s a b = A.converse s u p from
    ⟨y,x,by rw [A.colour_converse,hxy]⟩) hi
  rw [DiagramGlue.converse_twice (show ∃ a b, A.colour s u a b = p from ⟨x,y,hxy⟩)] at hinc
  have hback := hm _ ((strict_iff_sign L).mp hrev) hinc
  have hc := R.includes_converse () (show ∃ a b, A.colour s u a b = A.converse u s d from
    ⟨w,z,by rw [A.colour_converse,he]⟩) hback
  rw [DiagramGlue.converse_twice (show ∃ a b, A.colour u s a b = d from ⟨z,w,he⟩)] at hc
  exact hc

theorem pairMaximal_symm {l m : T → Nat} {s u : S} {x : X s} {y : X u}
    (h : PairMaximal H l m x y) : PairMaximal H m l y x := by
  intro k hk
  have hj := (hidden_swap H).mp hk
  have hs : StrictPalette (H.chart k.1 k.2) s u (A.colour s u x y) :=
    ⟨x,y,hj.1,hj.2.1,hj.2.2.1,rfl⟩
  rw [A.colour_converse]
  exact maximal_converse_at H k hs (h k hj)

/-- On one copied sort band comparisons are vacuous. -/
theorem self_pairValid (l : T → Nat) {s : S} (x y : X s) : PairValid H l l x y := by
  intro k _ _ h
  exact (lt_irrefl _ h).elim

theorem self_pairMaximal_diag (l : T → Nat) {s : S} (x : X s) : PairMaximal H l l x x := by
  intro k h
  exact (h.2.2.1 rfl).elim

/-- A realized maximal signed representative supplies a valid maximal
    hidden edge on any fixed band of its own sort. -/
theorem self_hidden_representative (k : T × Y) (l : T → Nat) {s : S} {p : A.Colour s s}
    (hp : StrictPalette (H.chart k.1 k.2) s s p)
    (hm : BlockPair.Maximal (C := H.chart k.1 k.2)
      (R := exteriorRule (H.chart k.1 k.2) (H.reader k.1 k.2)) (level := ()) p) :
    ∃ x y : X s, A.colour s s x y = p ∧ PairMaximal H l l x y ∧
      H.project l l x y = Sum.inr (H.profile k p) := by
  obtain ⟨x,y,hx,hy,hne,he⟩ := hp
  have hk : H.HiddenAt k l l x y := ⟨hx,hy,hne,rfl⟩
  refine ⟨x,y,he,?_,?_⟩
  · intro j hj
    have e := H.hidden_unique hj hk
    subst j
    rwa [he]
  · rw [H.project_hidden hk,he]

/-- Homogeneity transports both maximality and the projected label to
    every actual edge of the same fine colour. -/
theorem self_hidden_transport (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (l : T → Nat) {s : S} {p : A.Colour s s} {e : Set (Entry A s s)}
    (h : ∃ x y : X s, A.colour s s x y = p ∧ PairMaximal H l l x y ∧ H.project l l x y = Sum.inr e)
    {x y : X s} (he : A.colour s s x y = p) :
    PairMaximal H l l x y ∧ H.project l l x y = Sum.inr e := by
  obtain ⟨z,w,hc,hm,hpr⟩ := h
  obtain ⟨a,_,ha⟩ := full_edge_transitive hom s s (z,w) (x,y) (hc.trans he.symm)
  have hx : a.forward s z = x := congrArg Prod.fst ha
  have hy : a.forward s w = y := congrArg Prod.snd ha
  rw [← hx,← hy]
  exact ⟨pair_maximal_move H hom a hm,(project_move H a hom l l z w).trans hpr⟩

end Pairs

section Normalize
open SafeBandCharts SafeBandFamily SafeBandAlignmentFamily
variable (H : Atlas C T) (G : AtlasGeometry H)
variable [Finite T] [Finite S] [DecidableEq S] [∀ s u, Finite (A.Colour s u)] [∀ s, Countable (X s)]
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include G normal hom nonhard in
/-- Normalize any finite indexed lift while keeping every visible edge exact.
    The initial strict order of the represented children is retained. -/
theorem normalize_indexed {V : S → Type v} (hV : FiniteFamily V)
    (lab : ∀ t : T, Sigma V → Fin (n t)) (f : Assignment V X)
    (hv : LiftValid H (fun t i => (lab t i).val) f) :
    ∃ z : Assignment V X, LiftValid H (fun t i => (lab t i).val) z ∧
      LiftMaximal H (fun t i => (lab t i).val) z ∧
      ∀ i j : Sigma V, (¬ ∃ k, H.HiddenAt k (fun t => (lab t i).val) (fun t => (lab t j).val)
        (f i.1 i.2) (f j.1 j.2)) →
        H.project (fun t => (lab t i).val) (fun t => (lab t j).val) (z i.1 i.2) (z j.1 j.2) =
        H.project (fun t => (lab t i).val) (fun t => (lab t j).val) (f i.1 i.2) (f j.1 j.2) := by
  let w : ∀ d : Bool, Assignment V X := fun _ => f
  let lb (t : T) (_ : Bool) (i : Sigma V) : Fin (n t) := lab t i
  let K := Key (C := C) (T := T) w
  let ky := key (C := C) (T := T) w
  let L := FChart H w
  let D := FReader H w
  let tag := fun k : K => FTag H w k false
  let band := SafeBandPlacementFamily.natBands (FBand H w lb) false
  let : Finite K := finite_key w (fun _ => hV)
  let : ∀ k : K, DenselyOrdered (FValue H w k) := fun k => G.dense k.1 k.2.val
  let : ∀ k : K, NoMinOrder (FValue H w k) := fun k => G.noMin k.1 k.2.val
  let : ∀ k : K, NoMaxOrder (FValue H w k) := fun k => G.noMax k.1 k.2.val
  have hw : BandGood L tag band f := family_good H w lb (fun _ => hv) false
  have hl : LabelsAt (fun t i => (lab t i).val) ky tag band := family_labels H w lb (fun _ => hv) false
  have hc : Covered H ky f := covered H w false
  have hf : SafeBandFamily.Good L tag f := by
    intro k
    refine ⟨(hw k).1,Subtype.val,fun _ _ h => h,?_⟩
    intro s i b hb
    exact classified L w k false ⟨s,i⟩ b hb
  obtain ⟨z,hz,he,hm⟩ := normalize_family L D tag band (separated H w)
    (fun k => G.ref k.1) (fun k => G.geo k.1 k.2.val) normal hom nonhard
    (fun k => G.frameFinite k.1 k.2.val) hV (fun k b => represented_children L w k false b) f hf
  have hgood : BandGood L tag band z := by
    intro k
    obtain ⟨val,hmono,hread⟩ := (hz k).2
    refine ⟨(hz k).1,val,hmono.injective,?_,hread⟩
    intro b c hbc
    apply hmono
    obtain ⟨i,hi⟩ := represented_children L w k false b
    obtain ⟨j,hj⟩ := represented_children L w k false c
    have hb := classified L w k false i b hi
    have hc' := classified L w k false j c hj
    have hlt : (lab (ky k).1 i).val < (lab (ky k).1 j).val := by
      have hbi : band k b = (lab (ky k).1 i).val := hl k i b hi
      have hcj : band k c = (lab (ky k).1 j).val := hl k j c hj
      rwa [hbi,hcj] at hbc
    have h := hv (ky k) i j hb.1 hc'.1 hlt
    change (L k).value i.1 (f i.1 i.2) < (L k).value j.1 (f j.1 j.2) at h
    rw [hb.2,hc'.2] at h
    exact h
  have hcov := covered_after H ky tag band hw hgood (full_edge_transitive hom) hc
  refine ⟨z,valid_of_tags H _ ky tag band hgood hl hcov,normal_of_tags H _ ky tag band hgood hl hcov hm,?_⟩
  intro i j hnot
  let e : Edge V := (i,j)
  have hvis : ∀ k, ¬ Hidden (tag k) (band k) e := fun k h => hnot ⟨ky k,(tag_hidden H _ ky tag band hw hl k e).mp h⟩
  have hzvis : ¬ ∃ k, H.HiddenAt k (fun t => (lab t i).val) (fun t => (lab t j).val) (z i.1 i.2) (z j.1 j.2) := by
    rintro ⟨k,hk⟩
    obtain ⟨l,hl'⟩ := hcov k i hk.1
    subst k
    exact hvis l ((tag_hidden H _ ky tag band hgood hl l e).mpr hk)
  rw [H.project_visible hzvis,H.project_visible hnot]
  exact congrArg Sum.inl (he.1 e hvis)

end Normalize

section Return
variable (P : Scheme S n) (H : Atlas C T) (M : Model.{0,v,0} (copyLanguage P A))

/-- Any positive return of a visible projected self colour lifts to a
    positive return of the original fine colour, with repeated endpoints
    represented by the same finite variable. -/
theorem visible_return_lift (ha : ExactAge P H M) (c : Copy P) (p : A.Colour c.1 c.1)
    (hr : Returns (fun x y : M.Point c => M.colour c c x y = Sum.inl p)) :
    Returns (fun x y : X c.1 => A.colour c.1 c.1 x y = p) := by
  obtain ⟨x,m,hm,hw⟩ := hr
  obtain ⟨a,ha0,ham,he⟩ := path_of_walk hw
  let I := ULift.{v} (Fin m)
  let g : Assignment (Single c I) M.Point := display (fun i : I => a i.down.val)
  obtain ⟨f,_,_,hf⟩ := lift_assignment P H M ha (single_finite c I) g
  let z (i : Nat) : X c.1 := f c (slot c (⟨⟨i % m,Nat.mod_lt _ hm⟩⟩ : I))
  have hper := periodic_edges (R := fun x y : M.Point c => M.colour c c x y = Sum.inl p) a hm (ham.trans ha0.symm) he
  have hz (i : Nat) : A.colour c.1 c.1 (z i) (z (i+1)) = p := by
    have hproj : H.project (copyLabels P c) (copyLabels P c) (z i) (z (i+1)) = Sum.inl p := by
      unfold z
      rw [hf]
      exact hper i
    exact (visible_read H hproj).2
  have hclosed : z m = z 0 := by simp [z]
  have hwalk := walk_of_path (R := fun x y : X c.1 => A.colour c.1 c.1 x y = p) z m (fun i _ => hz i)
  rw [hclosed] at hwalk
  exact ⟨z 0,m,hm,hwalk⟩

variable [Finite T] [Finite S] [DecidableEq S] [∀ s u, Finite (A.Colour s u)] [∀ s, Countable (X s)]

/-- A fine colour retained on a copied sort has exactly the original
    recurrence status. Normalization preserves the visible cyclic edges,
    and exact age realizes the normalized finite display. -/
theorem visible_return_iff (G : AtlasGeometry H) (normal : ∀ F : S → Type v, TriangleNormal A F)
    (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (ha : ExactAge P H M) (c : Copy P) (p : A.Colour c.1 c.1)
    (hret : ∃ x y : X c.1, H.project (copyLabels P c) (copyLabels P c) x y = Sum.inl p) :
    Returns (fun x y : M.Point c => M.colour c c x y = Sum.inl p) ↔
    Returns (fun x y : X c.1 => A.colour c.1 c.1 x y = p) := by
  constructor
  · exact visible_return_lift P H M ha c p
  · rintro ⟨x,m,hm,hw⟩
    obtain ⟨a,ha0,ham,he⟩ := path_of_walk hw
    obtain ⟨r,s,hrs⟩ := hret
    have hret' (u v : X c.1) (h : A.colour c.1 c.1 u v = p) :
        H.project (copyLabels P c) (copyLabels P c) u v = Sum.inl p := by
      obtain ⟨b,_,hb⟩ := full_edge_transitive hom c.1 c.1 (r,s) (u,v)
        ((visible_read H hrs).2.trans h.symm)
      have h1 : b.forward c.1 r = u := congrArg Prod.fst hb
      have h2 : b.forward c.1 s = v := congrArg Prod.snd hb
      rw [← h1,← h2,project_move H b hom,hrs]
    let I := ULift.{v} (Fin m)
    let f : Lift (X := X) P (Single c I) := fun d i => i.2.down.down.symm ▸ a i.1.down.val
    let lab (t : T) (i : Sigma (Grouped P (Single c I))) : Fin (n t) := P.tag t i.1 i.2.1
    have hv : Valid P H f := by
      intro k i j _ _ hlt
      rcases i with ⟨s',b,i,⟨⟨hi⟩⟩⟩
      rcases j with ⟨t',d,j,⟨⟨hj⟩⟩⟩
      cases hi
      cases hj
      exact (lt_irrefl _ hlt).elim
    obtain ⟨z,hz,hmax,hvis⟩ := normalize_indexed H G normal hom nonhard
      (grouped_finite P (single_finite c I)) lab (groupAssign P f) hv
    let f' : Lift (X := X) P (Single c I) := fun d i => z d.1 ⟨d.2,i⟩
    obtain ⟨g,hg⟩ := realize_assignment P H M ha (single_finite c I) f' hz hmax
    let k (i : Nat) : I := ⟨⟨i % m,Nat.mod_lt _ hm⟩⟩
    let b (i : Nat) : M.Point c := g c (slot c (k i))
    have hp := periodic_edges (R := fun u v : X c.1 => A.colour c.1 c.1 u v = p) a hm (ham.trans ha0.symm) he
    have hb (i : Nat) : M.colour c c (b i) (b (i+1)) = Sum.inl p := by
      unfold b
      rw [hg]
      let e (j : Nat) : Sigma (Grouped P (Single c I)) := ⟨c.1,⟨c.2,slot c (k j)⟩⟩
      have hfine : H.project (copyLabels P c) (copyLabels P c) (a (i % m)) (a ((i+1) % m)) = Sum.inl p := hret' _ _ (hp i)
      have hkeep := hvis (e i) (e (i+1)) (by
        have h := (visible_read H hfine).1
        unfold copyLabels at h
        simpa [e,lab,groupAssign,f,slot,k] using h)
      exact hkeep.trans hfine
    have hclose : b m = b 0 := by simp [b,k]
    have hwalk := walk_of_path (R := fun u v : M.Point c => M.colour c c u v = Sum.inl p) b m (fun i _ => hb i)
    rw [hclose] at hwalk
    exact ⟨b 0,m,hm,hwalk⟩


omit [Finite T] in
/-- A realized maximal hidden self profile has a positive return of length
    three. The two signs are produced by actual repair and the triangle
    is produced by mixed three-value freedom. -/
theorem hidden_triangle (G : AtlasGeometry H) (normal : ∀ F : S → Type v, TriangleNormal A F)
    (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (ha : ExactAge P H M) (c : Copy P) (e : Set (Entry A c.1 c.1))
    (hreal : ∃ x y : X c.1, PairMaximal H (copyLabels P c) (copyLabels P c) x y ∧
      H.project (copyLabels P c) (copyLabels P c) x y = Sum.inr e) :
    ∃ x y z : M.Point c, M.colour c c x y = Sum.inr e ∧
      M.colour c c y z = Sum.inr e ∧ M.colour c c z x = Sum.inr e := by
  obtain ⟨x₀,y₀,hm,hpr⟩ := hreal
  have hhidden : ∃ k, H.HiddenAt k (copyLabels P c) (copyLabels P c) x₀ y₀ := by
    by_contra h
    rw [H.project_visible h] at hpr
    cases hpr
  obtain ⟨k,hk⟩ := hhidden
  let L := H.chart k.1 k.2
  let D := H.reader k.1 k.2
  let l := copyLabels P c
  let p := A.colour c.1 c.1 x₀ y₀
  have hp : StrictPalette L c.1 c.1 p := ⟨x₀,y₀,hk.1,hk.2.1,hk.2.2.1,rfl⟩
  have he : H.profile k p = e := Sum.inr.inj ((H.project_hidden hk).symm.trans hpr)
  obtain ⟨a,ha',hae,ham⟩ := maximal_sign H G normal hom k hp (hm k hk) true
  obtain ⟨b,hb',hbe,hbm⟩ := maximal_sign H G normal hom k hp (hm k hk) false
  have hsa : StrictPalette L c.1 c.1 a := (strict_iff_sign L).mpr ⟨true,ha'⟩
  have hsb : StrictPalette L c.1 c.1 b := (strict_iff_sign L).mpr ⟨false,hb'⟩
  have har := self_hidden_representative H k l hsa ham
  have hbr := self_hidden_representative H k l hsb hbm
  rw [hae,he] at har
  rw [hbe,he] at hbr
  have haf : L.MixedForward c.1 c.1 a := ha'
  have hbf : L.MixedForward c.1 c.1 (A.converse c.1 c.1 b) := by
    obtain ⟨u,v,hu,hv,hs,hcol⟩ := hb'
    refine ⟨v,u,hv,hu,hs,?_⟩
    rw [A.colour_converse,hcol]
  let : DenselyOrdered (H.Value k.1 k.2) := G.dense k.1 k.2
  let : NoMinOrder (H.Value k.1 k.2) := G.noMin k.1 k.2
  let : NoMaxOrder (H.Value k.1 k.2) := G.noMax k.1 k.2
  let : Nonempty (H.Value k.1 k.2) := G.nonempty k.1 k.2
  have hf := freedom_of_nonhard L D (G.geo k.1 k.2) normal hom nonhard (G.frameFinite k.1 k.2)
  obtain ⟨x,y,z,hxy,hyz,hxz⟩ := hf c.1 c.1 c.1 a a (A.converse c.1 c.1 b) haf haf hbf
  have hzx : A.colour c.1 c.1 z x = b := by
    rw [A.colour_converse,hxz]
    obtain ⟨u,v,hu,_,_⟩ := hbr
    exact DiagramGlue.converse_twice ⟨u,v,hu⟩
  have h₁ := self_hidden_transport H hom l har hxy
  have h₂ := self_hidden_transport H hom l har hyz
  have h₃ := self_hidden_transport H hom l hbr hzx
  let I := ULift.{v} (Fin 3)
  let pts (i : I) : X c.1 := if i.down = 0 then x else if i.down = 1 then y else z
  let f : Lift (X := X) P (Single c I) := fun d i => i.2.down.down.symm ▸ pts i.1
  have hall (i j : I) : PairMaximal H l l (pts i) (pts j) := by
    rcases i with ⟨i⟩
    rcases j with ⟨j⟩
    fin_cases i <;> fin_cases j <;> simp only [pts,Fin.zero_eta,Fin.isValue,↓reduceIte] <;>
      first | exact self_pairMaximal_diag H l _ | exact h₁.1 | exact h₂.1 | exact h₃.1 |
        exact pairMaximal_symm H h₁.1 | exact pairMaximal_symm H h₂.1 | exact pairMaximal_symm H h₃.1
  have hgood : Valid P H f ∧ Maximal P H f := (good_iff P H f).mpr (by
    rintro d d' ⟨i,⟨⟨hi⟩⟩⟩ ⟨j,⟨⟨hj⟩⟩⟩
    subst d
    subst d'
    exact ⟨self_pairValid H l _ _,hall i j⟩)
  obtain ⟨g,hg⟩ := realize_assignment P H M ha (single_finite c I) f hgood.1 hgood.2
  let q (i : Fin 3) : M.Point c := g c (slot c (⟨i⟩ : I))
  refine ⟨q 0,q 1,q 2,?_,?_,?_⟩
  · unfold q
    rw [hg]
    exact h₁.2
  · unfold q
    rw [hg]
    exact h₂.2
  · unfold q
    rw [hg]
    exact h₃.2

omit [Finite T] in
/-- Recurrence is asserted only for actually realized projected profiles. -/
theorem hidden_return (G : AtlasGeometry H) (normal : ∀ F : S → Type v, TriangleNormal A F)
    (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (ha : ExactAge P H M) (c : Copy P) (e : Set (Entry A c.1 c.1))
    (hreal : ∃ x y : M.Point c, M.colour c c x y = Sum.inr e) :
    Returns (fun x y : M.Point c => M.colour c c x y = Sum.inr e) := by
  obtain ⟨x,y,hxy⟩ := hreal
  let I := ULift.{v} Bool
  let f : Assignment (Single c I) M.Point := display (fun i : I => if i.down then x else y)
  obtain ⟨z,hv,hm,hz⟩ := lift_assignment P H M ha (single_finite c I) f
  let a := slot c (⟨true⟩ : I)
  let b := slot c (⟨false⟩ : I)
  have hp := ((good_iff P H z).mp ⟨hv,hm⟩ c c a b).2
  have hcol : H.project (copyLabels P c) (copyLabels P c) (z c a) (z c b) = Sum.inr e := by
    rw [hz]
    exact hxy
  obtain ⟨u,v,w,hu,hv',hw⟩ := hidden_triangle P H M G normal hom nonhard ha c e ⟨z c a,z c b,hp,hcol⟩
  exact ⟨u,3,by decide,Directed.cons hu (Directed.cons hv' (Directed.cons hw (.nil u)))⟩


/-- The comparison applies in particular to every visible label that
    actually occurs in the homogeneous projected limit. -/
theorem realized_visible_return_iff (G : AtlasGeometry H) (normal : ∀ F : S → Type v, TriangleNormal A F)
    (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (ha : ExactAge P H M) (c : Copy P) (p : A.Colour c.1 c.1)
    (hreal : ∃ x y : M.Point c, M.colour c c x y = Sum.inl p) :
    Returns (fun x y : M.Point c => M.colour c c x y = Sum.inl p) ↔
    Returns (fun x y : X c.1 => A.colour c.1 c.1 x y = p) := by
  obtain ⟨x,y,hxy⟩ := hreal
  let I := ULift.{v} Bool
  let f : Assignment (Single c I) M.Point := display (fun i : I => if i.down then x else y)
  obtain ⟨z,_,_,hz⟩ := lift_assignment P H M ha (single_finite c I) f
  let a := slot c (⟨true⟩ : I)
  let b := slot c (⟨false⟩ : I)
  have hcol : H.project (copyLabels P c) (copyLabels P c) (z c a) (z c b) = Sum.inl p := by
    rw [hz]
    exact hxy
  exact visible_return_iff P H M G normal hom nonhard ha c p ⟨z c a,z c b,hcol⟩

/-- If every retained self colour of the original template is recurrent,
    every realized self label of the projected limit is recurrent. -/
theorem all_self_returns (G : AtlasGeometry H) (normal : ∀ F : S → Type v, TriangleNormal A F)
    (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (ha : ExactAge P H M)
    (hret : ∀ (c : Copy P) (p : A.Colour c.1 c.1),
      (∃ x y : X c.1, H.project (copyLabels P c) (copyLabels P c) x y = Sum.inl p) →
      Returns (fun x y : X c.1 => A.colour c.1 c.1 x y = p)) :
    ∀ (c : Copy P) (p : (copyLanguage P A).Colour c c),
      (∃ x y : M.Point c, M.colour c c x y = p) → Returns (fun x y : M.Point c => M.colour c c x y = p) := by
  intro c p hreal
  cases p with
  | inl p =>
    obtain ⟨x,y,hxy⟩ := hreal
    let I := ULift.{v} Bool
    let f : Assignment (Single c I) M.Point := display (fun i : I => if i.down then x else y)
    obtain ⟨z,_,_,hz⟩ := lift_assignment P H M ha (single_finite c I) f
    let a := slot c (⟨true⟩ : I)
    let b := slot c (⟨false⟩ : I)
    have hcol : H.project (copyLabels P c) (copyLabels P c) (z c a) (z c b) = Sum.inl p := by
      rw [hz]
      exact hxy
    exact (visible_return_iff P H M G normal hom nonhard ha c p ⟨z c a,z c b,hcol⟩).mpr
      (hret c p ⟨z c a,z c b,hcol⟩)
  | inr e => exact hidden_return P H M G normal hom nonhard ha c e hreal

end Return
end NspFormalization.SafeBandRecurrence
