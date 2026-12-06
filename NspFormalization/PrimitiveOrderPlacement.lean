import NspFormalization.DenseFrameInduction
import NspFormalization.BracketPlacement

namespace NspFormalization.PrimitiveOrderPlacement
open DenseFrameInduction OrderedRootActions RootedSquares
open OrderPlacement
universe v
variable {D : Type v} [LinearOrder D] {A : Palette.{0,v,0} Unit (fun _ => D)}

/-- Move a whole finite strict tuple into given successive open intervals.
    At each step the previously placed real points form the actual frame. -/
theorem tuple_place [DenselyOrdered D] (ho : OrderReads A ())
    (hh : ∀ I : Unit → Type v, ExtendsFiniteIsomorphisms A I)
    (hd : ∀ (L : Finset D) (x : D), x ∉ L → DenseAt A L x)
    {B : Type v} [Finite B] (f : B → D) (hf : Function.Injective f)
    (lo hi : B → D) (hint : ∀ i, lo i < hi i)
    (hsep : ∀ i j, f i < f j → hi i ≤ lo j) :
    ∃ g : B → D, (∀ i j, A.colour () () (g i) (g j) = A.colour () () (f i) (f j)) ∧
      ∀ i, lo i < g i ∧ g i < hi i := by
  classical
  let : Fintype B := Fintype.ofFinite B
  have aux (K : Finset B) : ∃ g : B → D,
      (∀ i j, A.colour () () (g i) (g j) = A.colour () () (f i) (f j)) ∧
      ∀ i ∈ K, lo i < g i ∧ g i < hi i := by
    induction K using Finset.induction_on with
    | empty => exact ⟨f,fun _ _ => rfl,by simp⟩
    | @insert i K hiK ih =>
      obtain ⟨g,hg,hplaced⟩ := ih
      have gi : Function.Injective g := by
        intro j k he
        apply hf
        apply (A.identity_iff _ _ _).mp
        rw [← hg]
        exact (A.identity_iff _ _ _).mpr he
      let L := K.image g
      have hx : g i ∉ L := by
        intro hm
        obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp hm
        exact hiK (gi hji ▸ hj)
      have gap (y : D) (hy : lo i < y) (hy' : y < hi i) : SameGap L (g i) y := by
        intro t ht
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
        have hne : j ≠ i := fun e => hiK (e ▸ hj)
        rcases lt_or_gt_of_ne (show f j ≠ f i from fun e => hne (hf e)) with h | h
        · have h₁ : g j < g i := (ho _ _ _ _ (hg j i)).mpr h
          have h₂ : g j < y := (lt_of_lt_of_le (hplaced j hj).2 (hsep j i h)).trans hy
          exact ⟨⟨fun _ => h₂,fun _ => h₁⟩,⟨fun he => (lt_asymm h₁ he).elim,fun he => (lt_asymm h₂ he).elim⟩⟩
        · have h₁ : g i < g j := (ho _ _ _ _ (hg i j)).mpr h
          have h₂ : y < g j := (lt_of_lt_of_le hy' (hsep i j h)).trans (hplaced j hj).1
          exact ⟨⟨fun he => (lt_asymm h₁ he).elim,fun he => (lt_asymm h₂ he).elim⟩,⟨fun _ => h₂,fun _ => h₁⟩⟩
      obtain ⟨a,hal,har⟩ := exists_between (hint i)
      obtain ⟨b,hab,hbr⟩ := exists_between har
      obtain ⟨y,hay,hyb⟩ := hd L (g i) hx ⟨a,gap a hal har⟩ ⟨b,gap b (hal.trans hab) hbr⟩ hab
      obtain ⟨e,he,hm⟩ := (sameRoot_iff_orbit (frame L) (frame_finite L)
        (fun _ => relocates_of_homogeneous hh) (s := ()) (g i) y.val).mp
        (fun r j => (y.property r j).symm)
      refine ⟨fun j => e.forward () (g j),fun j k => (e.preserves _ _ _ _).trans (hg j k),?_⟩
      intro j hj
      change lo j < e.forward () (g j) ∧ e.forward () (g j) < hi j
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hm]
        exact ⟨hal.trans hay,hyb.trans hbr⟩
      · have hfix : e.forward () (g j) = g j := he () ⟨g j,Finset.mem_image.mpr ⟨j,hj,rfl⟩⟩
        rw [hfix]
        exact hplaced j hj
  obtain ⟨g,hg,hg'⟩ := aux Finset.univ
  exact ⟨g,hg,fun i => hg' i (Finset.mem_univ _)⟩

/-- Use the entire real sort as reference, with an empty frame. -/
def localOrder (ho : OrderReads A ()) : LocalOrder A (frame (∅ : Finset D)) D where
  value := fun _ x => x
  domainList := fun _ _ _ _ => True
  lessList := fun _ _ c => ∃ a b : D, a < b ∧ A.colour () () a b = c
  reads := by
    intro s t x y _ _
    cases s; cases t
    exact ⟨fun h => ⟨x,y,h,rfl⟩,fun ⟨a,b,h,he⟩ => (ho _ _ _ _ he).mp h⟩


section FullOrder
open LocalOrder
variable (C : LocalOrder A (frame (∅ : Finset D)) D)
variable (hval : ∀ s x, C.value s x = x) (hdom : ∀ s x, C.Domain s x)
variable (ho : OrderReads A ())
variable (hh : ∀ I : Unit → Type v, ExtendsFiniteIsomorphisms A I)
variable (hd : ∀ (L : Finset D) (x : D), x ∉ L → DenseAt A L x)

include hval hdom ho hh hd in
/-- The actual finite tuple placement supplies the existing display API. -/
theorem places [DenselyOrdered D] {B : Type v} [Finite B] (typ : B → Unit) : C.Places B typ := by
  intro w _ hw lo hi hint hsep
  let f : B → D := fun i => unpack typ w i
  have hpos (i : B) : C.pos typ w i = f i := hval _ _
  have hf : Function.Injective f := by
    intro i j he
    apply hw
    rw [hpos,hpos,he]
  obtain ⟨g,hg,hint'⟩ := tuple_place ho hh hd f hf lo hi hint (fun i j he => hsep i j (by rwa [hpos,hpos]))
  refine ⟨pack typ g,fun _ => hdom _ _,?_,?_⟩
  · funext s t i j
    rcases i with ⟨i,hi⟩
    rcases j with ⟨j,hj⟩
    subst s; subst t
    exact hg i j
  · intro i
    have hpos' : C.pos typ (pack (X := fun _ => D) typ g) i = g i := hval _ _
    rw [hpos']
    exact hint' i

include hval hdom in
/-- The full reference image is dense in the ambient order. -/
theorem dense [DenselyOrdered D] : ∀ a b : D, a < b → ∃ x, C.Domain () x ∧ a < C.value () x ∧ C.value () x < b := by
  intro a b hab
  obtain ⟨x,hax,hxb⟩ := exists_between hab
  exact ⟨x,hdom _ _,by rw [hval]; exact hax,by rw [hval]; exact hxb⟩

include hval hdom in
/-- The reference image reaches arbitrarily far in the chosen orientation. -/
theorem cofinal [NoMaxOrder D] (b : D) : ∃ x, C.Domain () x ∧ b < C.value () x := by
  obtain ⟨x,hx⟩ := exists_gt b
  exact ⟨x,hdom _ _,by rwa [hval]⟩

include hval hdom ho hh hd in
/-- Every realized forward spoke over a given point is unbounded in the
    appropriate ray, by density over the singleton real frame. -/
theorem aboveSpoke [NoMaxOrder D] (z : D) (p : A.Colour () ()) (hp : C.Forward p) : C.AboveSpoke z p := by
  classical
  obtain ⟨a,b,_,_,hab,hp⟩ := hp
  rw [hval,hval] at hab
  obtain ⟨e,he,hcol⟩ := BinarySections.pointAlign_of_homogeneous hh () a z
  have hz : z < e b := by
    rw [← he]
    exact (ho _ _ _ _ (hcol a b)).mpr hab
  intro bound
  let L : Finset D := {z}
  have hne : e b ∉ L := by simpa [L] using ne_of_gt hz
  obtain ⟨u,hu⟩ := exists_gt (max z bound)
  obtain ⟨v,hv⟩ := exists_gt u
  have gap (x : D) (hx : z < x) : SameGap L (e b) x := by
    intro t ht
    have ht' : t = z := Finset.mem_singleton.mp ht
    subst t
    exact ⟨⟨fun _ => hx,fun _ => hz⟩,⟨fun he => (lt_asymm hz he).elim,fun he => (lt_asymm hx he).elim⟩⟩
  have hzu : z < u := lt_of_le_of_lt (le_max_left _ _) hu
  obtain ⟨y,huy,_⟩ := hd L (e b) hne ⟨u,gap u hzu⟩ ⟨v,gap v (hzu.trans hv)⟩ hv
  have hcy := root_iff.mp y.property z (Finset.mem_singleton_self z)
  refine ⟨y.val,hdom _ _,?_,?_⟩
  · rw [hval]
    exact (lt_of_le_of_lt (le_max_right _ _) hu).trans huy
  · exact hcy.trans ((by rw [← he]; exact hcol a b : A.colour () () z (e b) = A.colour () () a b).trans hp)

include hval hdom ho hh hd in
/-- The checked three-list argument applies to the actual full one-sort
    reference once its common prepending orientation is available. -/
theorem triangles_of_prepend [DenselyOrdered D] [NoMaxOrder D]
    (hpre : (C.reference () (dense C hval hdom)).PrependRule) : C.TriangleFreedom () := by
  apply C.triangleFreedom_of_prepend () (dense C hval hdom) (frame_finite _) (places C hval hdom ho hh hd _) hpre
  · intro z _ p hp
    exact aboveSpoke C hval hdom ho hh hd z p hp
  · exact cofinal C hval hdom

end FullOrder


/-- The order on the same real carrier can be reversed without changing the
    colour palette or any rooted diagram. -/
theorem orderReads_reverse (ho : OrderReads A ()) :
    @OrderReads Unit (fun _ => Dᵒᵈ) A () (OrderDual.instLinearOrder D) := by
  intro a b c d he
  exact ho b a d c ((A.colour_converse () () a b).trans ((congrArg (A.converse () ()) he).trans (A.colour_converse () () c d).symm))

theorem density_reverse (hd : ∀ (L : Finset D) (x : D), x ∉ L → DenseAt A L x) :
    ∀ (L : Finset Dᵒᵈ) (x : Dᵒᵈ), x ∉ L → @DenseAt Dᵒᵈ inferInstance A L x := by
  intro L x hx a b hab
  have gap (z : Gap (D := Dᵒᵈ) L x) : SameGap (D := D) L x z.val :=
    fun t ht => ⟨(z.property t ht).2,(z.property t ht).1⟩
  obtain ⟨y,hby,hya⟩ := hd L x hx ⟨b.val,gap b⟩ ⟨a.val,gap a⟩ hab
  exact ⟨y,hya,hby⟩

/-- Use converse lists in the reversed reference, exactly as Reference.reverse. -/
def reverseLocal (ho : OrderReads A ()) : LocalOrder A (frame (∅ : Finset D)) Dᵒᵈ where
  value := fun _ x => x
  domainList := fun _ _ _ _ => True
  lessList s t c := (localOrder ho).lessList t s (A.converse s t c)
  reads := by
    intro s t x y _ _
    change y < x ↔ (localOrder ho).lessList t s (A.converse s t (A.colour s t x y))
    rw [← A.colour_converse]
    exact (localOrder ho).reads t s y x (fun _ _ => trivial) (fun _ _ => trivial)

/-- Realized forward colours become their converses in the reverse order. -/
theorem forward_reverse (ho : OrderReads A ()) {p : A.Colour () ()}
    (hp : (localOrder ho).Forward p) : (reverseLocal ho).Forward (A.converse () () p) := by
  obtain ⟨a,b,_,_,hab,hp⟩ := hp
  exact ⟨b,a,(fun _ _ => trivial),(fun _ _ => trivial),hab,(A.colour_converse _ _ _ _).trans (congrArg (A.converse () ()) hp)⟩

/-- Reversing all three edges of a realized ordered triangle recovers the
    original increasing signs. Unused palette labels are not assumed realized. -/
theorem triangles_reverse (ho : OrderReads A ()) (ht : (reverseLocal ho).TriangleFreedom ()) :
    (localOrder ho).TriangleFreedom () := by
  intro p q d hp hq hd
  obtain ⟨a,b,c,hab,hbc,hac⟩ := ht _ _ _ (forward_reverse ho hq) (forward_reverse ho hp) (forward_reverse ho hd)
  refine ⟨c,b,a,?_,?_,?_⟩
  · rw [A.colour_converse,hbc,DiagramGlue.converse_twice (hp.realized (localOrder ho))]
  · rw [A.colour_converse,hab,DiagramGlue.converse_twice (hq.realized (localOrder ho))]
  · rw [A.colour_converse,hac,DiagramGlue.converse_twice (hd.realized (localOrder ho))]

open Cslib.Complexity

/-- The native nonhardness hypothesis supplies a uniform prepending orientation;
    density and actual placement then give all increasing fine triangles,
    irrespective of the selected orientation. -/
theorem triangleFreedom [DenselyOrdered D] [NoMinOrder D] [NoMaxOrder D]
    [Countable D] [Infinite D] [∀ s t, Finite (A.Colour s t)]
    (ho : OrderReads A ())
    (hh : ∀ I : Unit → Type v, ExtendsFiniteIsomorphisms A I)
    (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hd : ∀ (L : Finset D) (x : D), x ∉ L → DenseAt A L x) : (localOrder ho).TriangleFreedom () := by
  let C := localOrder ho
  have hv : ∀ s x, C.value s x = x := fun _ _ => rfl
  have hD : ∀ s x, C.Domain s x := fun _ _ _ _ => trivial
  let R := C.reference () (dense C hv hD)
  let o : R.Point := ⟨Infinite.natEmbedding D 0,hD _ _⟩
  rcases R.uniform_orientation (frame_finite _) hh o with hf | hr | hbad
  · exact triangles_of_prepend C hv hD ho hh hd hf
  · let C' := reverseLocal ho
    have hv' : ∀ s x, C'.value s x = x := fun _ _ => rfl
    have hD' : ∀ s x, C'.Domain s x := fun _ _ _ _ => trivial
    have hpre : (C'.reference () (dense (D := Dᵒᵈ) C' hv' hD')).PrependRule := hr
    exact triangles_reverse ho (triangles_of_prepend (D := Dᵒᵈ) C' hv' hD' (orderReads_reverse ho) hh (density_reverse hd) hpre)
  · exact (StandardNonhard.no_nae h (fun _ => relocates_of_homogeneous hh) hbad).elim

end NspFormalization.PrimitiveOrderPlacement
