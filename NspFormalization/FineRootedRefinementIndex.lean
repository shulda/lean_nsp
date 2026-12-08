import NspFormalization.FineOrbitIndex
import NspFormalization.RootedOwnerOrbits
import NspFormalization.NativeBottomFamily

namespace NspFormalization.FineRootedRefinementIndex
noncomputable section
open BinaryExtraction RootedSquares RootedCuts CutGeometry NativeBottomFamily
open FineOrbitIndex FineTableAffineFibres OrbitAvoidance Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {J : S → Type v} (g : Assignment J X) (hJ : FiniteFamily J)
variable {s : S} {o : X s}

include hn hh hno hJ in
/-- In a finite refinement of a rooted equivalence class, two members
    with distinct bottom values cannot be separated. -/
theorem external_identified [Infinite (X s)] (B : Data A s)
    (E D : Setoid (Root (A := A) g o)) (hE : RootInvariant g E) (hD : RootInvariant g D)
    (x : Root (A := A) g o) (hf : Finite (Quotient (refinement D E x)))
    (a b : Class E x) (hab : ¬ B.cut.r a.val.val b.val.val) : D.r a.val b.val := by
  classical
  let _ := hf
  have invE := colour_invariant_of_rootInvariant g hJ hh hE
  have invD := colour_invariant_of_rootInvariant g hJ hh hD
  by_contra he
  let n := Nat.card (Quotient (refinement D E x)) + 1
  obtain ⟨f,hf'⟩ := RootedOwnerOrbits.lines_outside hn hh hno B.cut B.floor a.val.val b.val.val hab n
  have same : SameRoot (A := A) g b.val.val a.val.val :=
    fun r j => (b.val.property r j).trans (a.val.property r j).symm
  obtain ⟨z,hz,hcol⟩ := RootedCopy.rooted_line g a.val.val b.val.val same hJ hn hh f hf'
  let t (i : Fin n) : Root (A := A) g o := ⟨z i,fun r j => (hz i r j).trans (a.val.property r j)⟩
  let i0 : Fin n := ⟨0,by dsimp [n]; omega⟩
  have hdiag : A.colour s s (t i0).val (t i0).val = A.colour s s x.val x.val :=
    ((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm)
  obtain ⟨k,hk,hkx,_⟩ := pair_align_rooted g hJ hh (t i0) (t i0) x x hdiag
  let u (i : Fin n) : Root (A := A) g o := ⟨k.forward s (t i).val,by
    intro r j
    rw [← hk r j,k.preserves,hk r j]
    exact (t i).property r j⟩
  have u0 : u i0 = x := Subtype.ext hkx
  have hc (i j : Fin n) (hij : i < j) : A.colour s s (u i).val (u j).val = A.colour s s a.val.val b.val.val :=
    (k.preserves _ _ _ _).trans (hcol _ _ hij)
  have habE := E.iseqv.trans (E.iseqv.symm a.property) b.property
  let l (i : Fin n) : Class E x := ⟨u i,by
    by_cases h : i = i0
    · subst i; rw [u0]
    · have hlt : i0 < i := by
        change i0.val < i.val
        have hv : i.val ≠ 0 := fun h0 => h (Fin.ext h0)
        dsimp [i0]; omega
      rw [← u0]
      exact (invE (u i0) (u i) a.val b.val (hc _ _ hlt)).mpr habE⟩
  let q (i : Fin n) : Quotient (refinement D E x) := Quotient.mk _ (l i)
  have inj : Function.Injective q := by
    intro i j h
    have rel := Quotient.exact (s := refinement D E x) h
    change D.r (u i) (u j) at rel
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact he ((invD (u i) (u j) a.val b.val (hc _ _ hlt)).mp rel)
    · exact he ((invD (u j) (u i) a.val b.val (hc _ _ hlt)).mp (D.iseqv.symm rel))
  have hcard := Nat.card_le_card_of_injective q inj
  rw [Nat.card_fin] at hcard
  exact Nat.not_succ_le_self _ hcard

/-- A nonempty finite quotient of a two-point cover has cardinal at most two. -/
theorem card_le_two_of_cover {T : Type v} (a b : T) (h : ∀ z : T, z = a ∨ z = b) : Nat.card T ≤ 2 := by
  let f : Bool → T := fun i => if i then b else a
  have surj : Function.Surjective f := by
    intro z
    rcases h z with rfl | rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  have hc := Nat.card_le_card_of_surjective f surj
  simpa using hc

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
/-- Each real bottom class has a two-element cover, including the identity case. -/
theorem bottom_cover (B : Data A s) [Infinite (X s)] (a : X s) :
    ∃ b : X s, ∀ z, B.cut.r a z → z = a ∨ z = b := by
  rcases B.bottom (inferInstance : Infinite (X s)) with h | ⟨h,_⟩
  · obtain ⟨b,_,_,hb⟩ := h a
    exact ⟨b,hb⟩
  · exact ⟨a,fun z hz => Or.inl ((h a z).mp hz).symm⟩

include hn hh hno hJ in
/-- A finite refinement of a rooted equivalence class has at most two
    classes. In an infinite sort the only possible separation is within
    a single bottom packet. No primitivity or projected homogeneity is used. -/
theorem refinement_le_two (E D : Setoid (Root (A := A) g o))
    (hE : RootInvariant g E) (hD : RootInvariant g D)
    (x : Root (A := A) g o) (hf : Finite (Quotient (refinement D E x))) :
    Nat.card (Quotient (refinement D E x)) ≤ 2 := by
  classical
  let a : Class E x := ⟨x,E.iseqv.refl _⟩
  let q : Class E x → Quotient (refinement D E x) := Quotient.mk _
  by_cases hsmall : Finite (X s)
  · let _ := hsmall
    by_cases one : ∀ z : Class E x, z = a
    · apply card_le_two_of_cover (q a) (q a)
      intro r
      obtain ⟨z,rfl⟩ := Quotient.mk_surjective r
      exact Or.inl (congrArg q (one z))
    · push Not at one
      obtain ⟨b,hb⟩ := one
      apply card_le_two_of_cover (q a) (q b)
      intro r
      obtain ⟨z,rfl⟩ := Quotient.mk_surjective r
      rcases StandardNonhard.finite_no_three hno hh s a.val.val b.val.val z.val.val with h | h | h
      · exact (hb (Subtype.ext (Subtype.ext h.symm))).elim
      · exact Or.inl (congrArg q (Subtype.ext (Subtype.ext h.symm)))
      · exact Or.inr (congrArg q (Subtype.ext (Subtype.ext h.symm)))
  · let _ : Infinite (X s) := not_finite_iff_infinite.mp hsmall
    let B := chooseData s hh hno
    by_cases hbottom : ∀ z : Class E x, B.cut.r a.val.val z.val.val
    · obtain ⟨b,hb⟩ := bottom_cover B a.val.val
      by_cases existsb : ∃ z : Class E x, z.val.val = b
      · obtain ⟨w,hw⟩ := existsb
        apply card_le_two_of_cover (q a) (q w)
        intro r
        obtain ⟨z,rfl⟩ := Quotient.mk_surjective r
        rcases hb z.val.val (hbottom z) with he | he
        · exact Or.inl (congrArg q (Subtype.ext (Subtype.ext he)))
        · exact Or.inr (congrArg q (Subtype.ext (Subtype.ext (he.trans hw.symm))))
      · apply card_le_two_of_cover (q a) (q a)
        intro r
        obtain ⟨z,rfl⟩ := Quotient.mk_surjective r
        rcases hb z.val.val (hbottom z) with he | he
        · exact Or.inl (congrArg q (Subtype.ext (Subtype.ext he)))
        · exact (existsb ⟨z,he⟩).elim
    · push Not at hbottom
      obtain ⟨b,hb⟩ := hbottom
      apply card_le_two_of_cover (q a) (q a)
      intro r
      obtain ⟨z,rfl⟩ := Quotient.mk_surjective r
      apply Or.inl
      apply Quotient.sound
      change D.r z.val a.val
      by_cases he : B.cut.r a.val.val z.val.val
      · have hz : ¬ B.cut.r z.val.val b.val.val := fun h => hb (B.cut.iseqv.trans he h)
        exact D.iseqv.trans (external_identified hn hh hno g hJ B E D hE hD x hf z b hz)
          (D.iseqv.symm (external_identified hn hh hno g hJ B E D hE hD x hf a b hb))
      · exact D.iseqv.symm (external_identified hn hh hno g hJ B E D hE hD x hf a z he)

/-- The actual subgroup fixing an indexed finite real frame. -/
def frameSubgroup (g : Assignment J X) : Subgroup (Relabelling A) where
  carrier := {a | ∀ t j, a.forward t (g t j) = g t j}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro a b ha hb t j
    change a.forward t (b.forward t (g t j)) = g t j
    rw [hb t j,ha t j]
  inv_mem' := by
    intro a ha t j
    change a.backward t (g t j) = g t j
    calc
      a.backward t (g t j) = a.backward t (a.forward t (g t j)) := congrArg (a.backward t) (ha t j).symm
      _ = g t j := a.backward_forward t _

/-- The action of that actual subgroup on a rooted real orbit. -/
def rootAction (g : Assignment J X) (o : X s) :
    Action (frameSubgroup (A := A) g) (Root (A := A) g o) where
  act a x := ⟨a.val.forward s x.val,by
    intro t j
    rw [← a.property t j,a.val.preserves,a.property t j]
    exact x.property t j⟩
  one_act _ := Subtype.ext rfl
  mul_act _ _ _ := Subtype.ext rfl

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
/-- Fine homogeneity supplies transitivity on the actual rooted orbit. -/
theorem root_transitive (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (g : Assignment J X) (hJ : FiniteFamily J) (o : X s) :
    ∀ x y, ∃ a : frameSubgroup (A := A) g, (rootAction g o).act a x = y := by
  intro x y
  have he : A.colour s s x.val x.val = A.colour s s y.val y.val :=
    ((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm)
  obtain ⟨a,ha,hy,_⟩ := pair_align_rooted g hJ hh x x y y he
  exact ⟨⟨a,ha⟩,Subtype.ext hy⟩

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
theorem rootInvariant_of_action (E : Setoid (Root (A := A) g o))
    (h : Invariant (rootAction g o).act E) : RootInvariant g E := by
  intro a b e he c d hc hd hab
  have h' := h ⟨e,he⟩ a b hab
  have eqc : (rootAction g o).act ⟨e,he⟩ a = c := Subtype.ext hc
  have eqd : (rootAction g o).act ⟨e,he⟩ b = d := Subtype.ext hd
  rwa [eqc,eqd] at h'

include hn hh hno hJ in
/-- Every finite intermediate index above the rooted one-point stabilizer,
    inside the actual frame stabilizer, is either one or two. -/
theorem rooted_index_le_two (x : Root (A := A) g o)
    (K H : Subgroup (frameSubgroup (A := A) g))
    (hK : pointSubgroup (rootAction g o) x ≤ K) (hKH : K ≤ H)
    (hf : K.relIndex H ≠ 0) : K.relIndex H ≤ 2 := by
  let T := rootAction (A := A) g o
  let ht := root_transitive hh g hJ o
  let D := subgroupSetoid T ht x K
  let E := subgroupSetoid T ht x H
  have hD := subgroupSetoid_invariant T ht x K hK
  have hE := subgroupSetoid_invariant T ht x H (hK.trans hKH)
  have he := refinement_index T ht D E hD hE x
  rw [classSubgroup_of_subgroup T ht x K hK,classSubgroup_of_subgroup T ht x H (hK.trans hKH)] at he
  have hfin : Finite (Quotient (refinement D E x)) := (Nat.card_ne_zero.mp (he ▸ hf)).2
  rw [he]
  exact refinement_le_two hn hh hno g hJ E D (rootInvariant_of_action g E hE)
    (rootInvariant_of_action g D hD) x hfin

include hn hh hno hJ in
theorem rooted_twoIndex (x : Root (A := A) g o) : TwoIndex (pointSubgroup (rootAction g o) x) := by
  intro K H hK hKH hfin
  have h := rooted_index_le_two hn hh hno g hJ x K H hK hKH hfin
  by_cases h1 : K.relIndex H = 1
  · exact ⟨0,by simpa using h1⟩
  · exact ⟨1,by simpa using (show K.relIndex H = 2 by omega)⟩

open OrderPlacement
/-- Extend a frame by one actual sorted real point. -/
abbrev addFrame (g : Assignment J X) (p : Sigma X) := withFrame g (unaryAssignment p.2)

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
theorem addFrame_le (g : Assignment J X) (p : Sigma X) :
    frameSubgroup (A := A) (addFrame g p) ≤ frameSubgroup (A := A) g :=
  fun _ ha t j => ha t (.inl j)

/-- The extension is an actual subgroup inclusion. -/
def addFrameInclusion (g : Assignment J X) (p : Sigma X) :
    frameSubgroup (A := A) (addFrame g p) →* frameSubgroup (A := A) g :=
  Subgroup.inclusion (addFrame_le g p)

variable {Q : Type v} [Group Q]

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
/-- The image of the extended frame subgroup is exactly the image of the
    point stabilizer in the rooted action, not merely contained in it. -/
theorem addFrame_range (g : Assignment J X) (p : Sigma X) (f : frameSubgroup (A := A) g →* Q) :
    (f.comp (addFrameInclusion g p)).range =
      (pointSubgroup (rootAction g p.2) ⟨p.2,fun _ _ => rfl⟩).map f := by
  ext q
  constructor
  · rintro ⟨a,rfl⟩
    refine Subgroup.mem_map.mpr ⟨addFrameInclusion g p a,?_,rfl⟩
    apply (pointSubgroup_mem _ _ _).mpr
    apply Subtype.ext
    exact a.property p.1 (.inr ⟨⟨rfl⟩⟩)
  · intro h
    obtain ⟨a,ha,he⟩ := Subgroup.mem_map.mp h
    have hfix : a.val.forward p.1 p.2 = p.2 :=
      congrArg Subtype.val ((pointSubgroup_mem _ _ _).mp ha)
    let b : frameSubgroup (A := A) (addFrame g p) := ⟨a.val,by
      intro t j
      rcases j with j | j
      · exact a.property t j
      · have e := j.down.down
        subst t
        exact hfix⟩
    exact ⟨b,he⟩

variable [Finite Q]
include hn hh hno in
/-- For a finite image of a frame stabilizer, adding one more real
    fixed point reduces the image by index at most two. -/
theorem addFrame_range_index (g : Assignment J X) (hJ : FiniteFamily J)
    (p : Sigma X) (f : frameSubgroup (A := A) g →* Q) :
    (f.comp (addFrameInclusion g p)).range.relIndex f.range ≤ 2 := by
  let B := (f.comp (addFrameInclusion g p)).range
  let K := B.comap f
  let x : Root (A := A) g p.2 := ⟨p.2,fun _ _ => rfl⟩
  have hK : pointSubgroup (rootAction g p.2) x ≤ K := by
    intro a ha
    change f a ∈ B
    rw [show B = (pointSubgroup (rootAction g p.2) x).map f from addFrame_range g p f]
    exact Subgroup.mem_map.mpr ⟨a,ha,rfl⟩
  have he : K.relIndex ⊤ = B.relIndex f.range := by
    rw [show K = B.comap f from rfl,Subgroup.relIndex_comap,Subgroup.map_top]
  have hle : B ≤ f.range := by
    rintro q ⟨a,rfl⟩
    exact ⟨addFrameInclusion g p a,rfl⟩
  have hc := Subgroup.relIndex_mul_card B f.range
  rw [inf_of_le_left hle] at hc
  have hfin : K.relIndex ⊤ ≠ 0 := by
    intro h
    rw [he] at h
    rw [h,zero_mul] at hc
    exact (Nat.card_ne_zero.mpr ⟨inferInstance,inferInstance⟩) hc.symm
  exact he ▸ rooted_index_le_two hn hh hno g hJ x K ⊤ hK le_top hfin

include hn hh hno in
/-- A finite image of a finite real-frame stabilizer, whose kernel
    contains the fixer of finitely many additional real points, is a
    2-group in cardinality. The proof adds actual points one at a time. -/
theorem finite_frame_image_power (L : List (Sigma X)) :
    ∀ {I : S → Type v} (g : Assignment I X), FiniteFamily I →
      ∀ f : frameSubgroup (A := A) g →* Q,
        (∀ a : frameSubgroup (A := A) g,
          (∀ p ∈ L, a.val.forward p.1 p.2 = p.2) → f a = 1) →
        ∃ n : Nat, Nat.card f.range = 2 ^ n := by
  induction L with
  | nil =>
    intro I g hI f hf
    let : Subsingleton f.range := ⟨fun a b => by
      apply Subtype.ext
      obtain ⟨x,hx⟩ := a.property
      obtain ⟨y,hy⟩ := b.property
      rw [← hx,← hy,hf x (by simp),hf y (by simp)]⟩
    exact ⟨0,Nat.card_unique⟩
  | cons p L ih =>
    intro I g hI f hf
    let f' := f.comp (addFrameInclusion g p)
    have hk (a : frameSubgroup (A := A) (addFrame g p))
        (ha : ∀ q ∈ L, a.val.forward q.1 q.2 = q.2) : f' a = 1 := by
      apply hf (addFrameInclusion g p a)
      intro q hq
      rcases List.mem_cons.mp hq with he | hq
      · subst q
        exact a.property p.1 (.inr ⟨⟨rfl⟩⟩)
      · exact ha q hq
    obtain ⟨n,hn'⟩ := ih (addFrame g p) (hI.sum (refSlot_finite p.1)) f' hk
    have hle : f'.range ≤ f.range := by
      rintro q ⟨a,rfl⟩
      exact ⟨addFrameInclusion g p a,rfl⟩
    have hc := Subgroup.relIndex_mul_card f'.range f.range
    rw [inf_of_le_left hle] at hc
    have hb := addFrame_range_index hn hh hno g hI p f
    change f'.range.relIndex f.range ≤ 2 at hb
    have hne : f'.range.relIndex f.range ≠ 0 := by
      intro he
      rw [he,zero_mul] at hc
      exact (Nat.card_ne_zero.mpr ⟨inferInstance,inferInstance⟩) hc.symm
    by_cases h1 : f'.range.relIndex f.range = 1
    · exact ⟨n,by rw [← hc,h1,one_mul,hn']⟩
    · have h2 : f'.range.relIndex f.range = 2 := by omega
      exact ⟨1+n,by simp only [← hc,h2,hn',Nat.pow_add,Nat.pow_one]⟩

end
end NspFormalization.FineRootedRefinementIndex
