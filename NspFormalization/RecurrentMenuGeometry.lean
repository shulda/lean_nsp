import NspFormalization.StandardMenuReduction

namespace NspFormalization.RecurrentMenuGeometry

universe u v w

section FiniteHull
variable {Y : Type u} {Z : Type v} {K : Type w}

/-- An equivariant family of sets transports inclusion, including strict
    inclusion, by actual permutations of its indices and underlying points. -/
theorem subset_move (C : Y → Set Z) (g : Y ≃ Y) (e : Z ≃ Z)
    (he : ∀ y a, e a ∈ C (g y) ↔ a ∈ C y) (x y : Y) :
    C (g x) ⊆ C (g y) ↔ C x ⊆ C y := by
  constructor
  · intro h a ha
    exact (he y a).mp (h ((he x a).mpr ha))
  · intro h a ha
    obtain ⟨b,rfl⟩ := e.surjective a
    exact (he y b).mpr (h ((he x b).mp ha))

theorem strict_move (C : Y → Set Z) (g : Y ≃ Y) (e : Z ≃ Z)
    (he : ∀ y a, e a ∈ C (g y) ↔ a ∈ C y) (x y : Y) :
    C (g x) ⊂ C (g y) ↔ C x ⊂ C y := by
  have sub₁ := subset_move C g e he x y
  have sub₂ := subset_move C g e he y x
  rw [Set.ssubset_iff_subset_ne, Set.ssubset_iff_subset_ne]
  constructor
  · rintro ⟨hs,hn⟩
    exact ⟨sub₁.mp hs,fun h => hn ((sub₁.mpr h.le).antisymm (sub₂.mpr h.symm.le))⟩
  · rintro ⟨hs,hn⟩
    exact ⟨sub₁.mpr hs,fun h => hn ((sub₁.mp h.le).antisymm (sub₂.mp h.symm.le))⟩

/-- Three directed edges in the same orbital cannot transport a strict
    comparison of a linearly nested family around a cycle. -/
theorem cycle_equal (C : Y → Set Z) (x y z : Y)
    (ht : C x ⊆ C y ∨ C y ⊆ C x)
    (h₁ : C x ⊂ C y ↔ C y ⊂ C z) (h₂ : C x ⊂ C y ↔ C z ⊂ C x)
    (h₃ : C y ⊂ C x ↔ C z ⊂ C y) (h₄ : C y ⊂ C x ↔ C x ⊂ C z) :
    C x = C y := by
  by_contra hn
  rcases ht with h | h
  · have hs : C x ⊂ C y := Set.ssubset_iff_subset_ne.mpr ⟨h,hn⟩
    exact (lt_irrefl (C x)) (hs.trans ((h₁.mp hs).trans (h₂.mp hs)))
  · have hs : C y ⊂ C x := Set.ssubset_iff_subset_ne.mpr ⟨h,Ne.symm hn⟩
    exact (lt_irrefl (C y)) (hs.trans ((h₄.mp hs).trans (h₃.mp hs)))

/-- A finite chain of equivariant sets is fixed by every such permutation.
    The labels need not be invariant under the permutation: they only bound
    the number of different members of the family. -/
theorem finite_chain_fixed [Finite K] (C : Y → Set Z) (lab : Y → K)
    (hl : ∀ x y, lab x = lab y → C x = C y)
    (ht : ∀ x y, C x ⊆ C y ∨ C y ⊆ C x)
    (g : Y ≃ Y) (e : Z ≃ Z) (he : ∀ y a, e a ∈ C (g y) ↔ a ∈ C y) (x : Y) :
    C (g x) = C x := by
  classical
  let it (n : Nat) : Y := Nat.rec x (fun _ a => g a) n
  have inc (h : C x ⊂ C (g x)) : ∀ n, C (it n) ⊂ C (it (n+1)) := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih => exact (strict_move C g e he _ _).mpr ih
  have dec (h : C (g x) ⊂ C x) : ∀ n, C (it (n+1)) ⊂ C (it n) := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih => exact (strict_move C g e he _ _).mpr ih
  by_contra hn
  have inj : Function.Injective (fun n => C (it n)) := by
    rcases ht x (g x) with h | h
    · exact (strictMono_nat_of_lt_succ (inc (Set.ssubset_iff_subset_ne.mpr ⟨h,Ne.symm hn⟩))).injective
    · exact (strictAnti_nat_of_succ_lt (dec (Set.ssubset_iff_subset_ne.mpr ⟨h,hn⟩))).injective
  let : Finite Nat := Finite.of_injective (fun n => lab (it n)) (fun _ _ h => inj (hl _ _ h))
  exact not_finite Nat

end FiniteHull

section Actual
open CutGeometry RankTransversal RankOrdered RankSigns
open RankMenuGeometry TopCuts
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {s : S}
variable {E F : Setoid (X s)} {h : Adjacent (A := A) E F} {o : X s}
variable (D : Data h o)

/-- Read the strict owner order directly on representatives of the class. -/
def Before (x y : X s) : Prop := ¬ E.r x y ∧ D.Forward (A.colour s s x y)

/-- Both strict hulls, including the empty and the entire hull. The Boolean
    true selects the downward hull, false the upward hull. -/
def Hull (p : A.Colour s s) (down : Bool) (y : X s) : Set (X s) :=
  {a | F.r o a ∧ ∃ x : X s, F.r o x ∧ A.colour s s x y = p ∧
    (if down then Before D a x else Before D x a)}

/-- Every two strict hulls of the same direction are nested, even for
    unrealized states, and no completion of the owner order is required. -/
theorem hull_total (p : A.Colour s s) (down : Bool) (y z : X s) :
    Hull D p down y ⊆ Hull D p down z ∨ Hull D p down z ⊆ Hull D p down y := by
  classical
  by_contra hn
  have h₁ : ¬ Hull D p down y ⊆ Hull D p down z := fun ht => hn (Or.inl ht)
  have h₂ : ¬ Hull D p down z ⊆ Hull D p down y := fun ht => hn (Or.inr ht)
  obtain ⟨a,ha,han⟩ := Set.not_subset.mp h₁
  obtain ⟨b,hb,hbn⟩ := Set.not_subset.mp h₂
  obtain ⟨haF,x,hxF,hxy,hax⟩ := ha
  obtain ⟨hbF,t,htF,htz,hbt⟩ := hb
  let Q := Quotient (lowerCut h.upper o E)
  let : LinearOrder Q := D.ownerOrder
  let q (a : X s) (ha : F.r o a) : Q := Quotient.mk _ (ofClass h.upper o ⟨a,ha⟩)
  have rd (a b : X s) (ha : F.r o a) (hb : F.r o b) :
      q a ha < q b hb ↔ Before D a b := D.owner_lt (ofClass h.upper o ⟨a,ha⟩) (ofClass h.upper o ⟨b,hb⟩)
  cases down
  · change Before D x a at hax
    change Before D t b at hbt
    rcases le_total (q a haF) (q b hbF) with ht | ht
    · exact hbn ⟨hbF,x,hxF,hxy,(rd x b hxF hbF).mp ((rd x a hxF haF).mpr hax |>.trans_le ht)⟩
    · exact han ⟨haF,t,htF,htz,(rd t a htF haF).mp ((rd t b htF hbF).mpr hbt |>.trans_le ht)⟩
  · change Before D a x at hax
    change Before D b t at hbt
    rcases le_total (q a haF) (q b hbF) with ht | ht
    · exact han ⟨haF,t,htF,htz,(rd a t haF htF).mp (lt_of_le_of_lt ht ((rd b t hbF htF).mpr hbt))⟩
    · exact hbn ⟨hbF,x,hxF,hxy,(rd b x hbF hxF).mp (lt_of_le_of_lt ht ((rd a x haF hxF).mpr hax))⟩

/-- A real colour-preserving permutation stabilising the selected upper
    class transports both hulls, with no quotient automorphism premise. -/
theorem hull_move (p : A.Colour s s) (down : Bool) (g : X s ≃ X s)
    (hg : ∀ a b, A.colour s s (g a) (g b) = A.colour s s a b)
    (ho : F.r o (g o)) (y a : X s) :
    g a ∈ Hull D p down (g y) ↔ a ∈ Hull D p down y := by
  have cl (a : X s) : F.r o (g a) ↔ F.r o a := by
    have he := h.upper (g o) (g a) o a (hg o a)
    exact ⟨fun ha => he.mp (F.iseqv.trans (F.iseqv.symm ho) ha),
      fun ha => F.iseqv.trans ho (he.mpr ha)⟩
  have rd (a b : X s) : Before D (g a) (g b) ↔ Before D a b := by
    unfold Before
    rw [hg]
    exact and_congr_left (fun _ => not_congr (h.lower _ _ _ _ (hg a b)))
  constructor
  · rintro ⟨ha,x,hx,hxy,hr⟩
    obtain ⟨z,rfl⟩ := g.surjective x
    rw [hg z y] at hxy
    refine ⟨(cl a).mp ha,z,(cl z).mp hx,hxy,?_⟩
    cases down
    · exact (rd z a).mp hr
    · exact (rd a z).mp hr
  · rintro ⟨ha,x,hx,hxy,hr⟩
    refine ⟨(cl a).mpr ha,g x,(cl x).mpr hx,(hg x y).trans hxy,?_⟩
    cases down
    · exact (rd x a).mpr hr
    · exact (rd a x).mpr hr

/-- If the nonempty state has an exterior higher-rank spoke, its anchor
    is in the same higher class, outside the higher predecessor owner. -/
theorem anchor_rank {T R : Setoid (X s)} (k : Adjacent (A := A) T R)
    (hFT : Refines F T) {p : A.Colour s s} (hp : RankColour T R p)
    {y x : X s} (hx : F.r o x) (hxy : A.colour s s x y = p) :
    R.r o y ∧ ¬ T.r o y := by
  have ht := hFT o x hx
  obtain ⟨hr,hn⟩ := rank_edge k hp hxy
  exact ⟨R.iseqv.trans (k.refines _ _ ht) hr,fun he => hn (T.iseqv.trans (T.iseqv.symm ht) he)⟩


/-- The higher rank supplies actual monochromatic directed triangles.
    No recurrence of a projected or quotient colour is postulated. -/
def CyclicRank (T R : Setoid (X s)) : Prop :=
  ∀ c : A.Colour s s, RankColour T R c → Triangle A s s s c c (A.converse s s c)

/-- Pair alignment over one fixed actual real point. -/
theorem root_pair_move (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (a b c d : X s) (hab : A.colour s s o b = A.colour s s o a)
    (hac : A.colour s s o c = A.colour s s o a) (had : A.colour s s o d = A.colour s s o a)
    (hc : A.colour s s a b = A.colour s s c d) :
    ∃ g : X s ≃ X s, g o = o ∧ g a = c ∧ g b = d ∧
      ∀ x y, A.colour s s (g x) (g y) = A.colour s s x y := by
  let fr := OrderPlacement.unaryAssignment (s := s) o
  let mk (x : X s) (hx : A.colour s s o x = A.colour s s o a) : RootedSquares.Root (A := A) fr a :=
    ⟨x,by rintro t ⟨⟨ht⟩⟩; subst t; exact hx⟩
  obtain ⟨e,he,ha,hb⟩ := RootedCuts.pair_align_rooted fr (OrderPlacement.refSlot_finite s) hh
    (mk a rfl) (mk b hab) (mk c hac) (mk d had) hc
  exact ⟨⟨e.forward s,e.backward s,e.backward_forward s,e.forward_backward s⟩,
    he s ⟨⟨rfl⟩⟩,ha,hb,e.preserves s s⟩

/-- The returning edge can be completed over the actual root without
    changing either of the two given endpoints. -/
theorem cycle_at_root {T R : Setoid (X s)}
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (cyc : CyclicRank (A := A) T R) {y z : X s}
    (hy : R.r o y) (hz : R.r o z) (hT : ¬ T.r y z)
    (hc : A.colour s s o y = A.colour s s o z) :
    ∃ w, A.colour s s o w = A.colour s s o y ∧
      A.colour s s z w = A.colour s s y z ∧ A.colour s s w y = A.colour s s y z := by
  let c := A.colour s s y z
  have hr : RankColour T R c := ⟨y,z,rfl,R.iseqv.trans (R.iseqv.symm hy) hz,hT⟩
  have t₁ : Triangle A s s s (A.colour s s o y) c (A.colour s s o y) :=
    ⟨o,y,z,rfl,rfl,hc.symm⟩
  have t₂ : Triangle A s s s (A.colour s s o y) (A.converse s s c) (A.colour s s o z) :=
    ⟨o,z,y,hc.symm,A.colour_converse _ _ _ _,hc⟩
  obtain ⟨w,how,hwy,hwz⟩ := extend_three hn hh o y z (A.colour s s o y) c (A.converse s s c) t₁ t₂ (cyc c hr)
  exact ⟨w,how,(A.colour_converse _ _ _ _).trans ((congrArg (A.converse s s) hwz).trans
    (DiagramGlue.converse_twice ⟨y,z,rfl⟩)),hwy⟩

/-- On a returning edge within a rooted type the two actual hulls agree. -/
theorem cross_hull_equal {T R : Setoid (X s)}
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (cyc : CyclicRank (A := A) T R) (p : A.Colour s s) (down : Bool) {y z : X s}
    (hy : R.r o y) (hz : R.r o z) (hT : ¬ T.r y z)
    (hc : A.colour s s o y = A.colour s s o z) : Hull D p down y = Hull D p down z := by
  obtain ⟨w,hw,hzw,hwy⟩ := cycle_at_root hn hh cyc hy hz hT hc
  obtain ⟨g,hgo,hgy,hgz,hg⟩ := root_pair_move hh y z z w hc.symm hc.symm hw hzw.symm
  obtain ⟨g',hgo',hgy',hgz',hg'⟩ := root_pair_move hh y z w y hc.symm hw rfl hwy.symm
  have ho : F.r o (g o) := by rw [hgo]
  have ho' : F.r o (g' o) := by rw [hgo']
  have h₁ := strict_move (Hull D p down) g g (hull_move D p down g hg ho) y z
  have h₂ := strict_move (Hull D p down) g' g' (hull_move D p down g' hg' ho') y z
  have h₃ := strict_move (Hull D p down) g g (hull_move D p down g hg ho) z y
  have h₄ := strict_move (Hull D p down) g' g' (hull_move D p down g' hg' ho') z y
  rw [hgy,hgz] at h₁ h₃
  rw [hgy',hgz'] at h₂ h₄
  exact cycle_equal (Hull D p down) y z w (hull_total D p down y z) h₁.symm h₂.symm h₃.symm h₄.symm

section Native
open Cslib.Complexity
variable [Finite S] [DecidableEq S] [∀ a b, Finite (A.Colour a b)] [∀ a, Countable (X a)] [Infinite (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {T R : Setoid (X s)} (k : Adjacent (A := A) T R) (hFT : Refines F T)
variable (floor : AboveFloor A s E) (cyc : CyclicRank (A := A) T R)
include hn hh hno k hFT floor cyc

/-- For any fixed root in the lower class, the hull is determined by the
    colour of that root to the anchor. A third owner connects two anchors
    in the same higher predecessor class. Empty hulls are transported as
    well, so the statement is global on the anchor sort. -/
theorem hull_root_colour (p : A.Colour s s) (hp : RankColour T R p) (down : Bool)
    (y z : X s) (hc : A.colour s s o y = A.colour s s o z) :
    Hull D p down y = Hull D p down z := by
  classical
  by_cases hn' : ∃ a, a ∈ Hull D p down y
  · obtain ⟨a,_,x,hx,hxy,_⟩ := hn'
    obtain ⟨hy,hTout⟩ := anchor_rank k hFT hp hx hxy
    have hz := (k.upper _ _ _ _ hc).mp hy
    by_cases hT : T.r y z
    · have floorT : AboveFloor A s T := fun G hG hGtwo a b hab => hFT _ _ (h.refines _ _ (floor G hG hGtwo _ _ hab))
      obtain ⟨w,hw,_,_,_,hTwy⟩ := TransversalCuts.fresh_successor hn hh hno k.lower floorT
        ⟨o,y,hTout⟩ (T.iseqv.refl o) hTout
      have hwR : R.r o w := (k.upper _ _ _ _ hw).mpr hy
      have hn₁ : ¬ T.r y w := fun he => hTwy (T.iseqv.symm he)
      have hn₂ : ¬ T.r w z := fun he => hTwy (T.iseqv.trans he (T.iseqv.symm hT))
      exact (cross_hull_equal D hn hh cyc p down hy hwR hn₁ hw.symm).trans
        (cross_hull_equal D hn hh cyc p down hwR hz hn₂ (hw.trans hc))
    · exact cross_hull_equal D hn hh cyc p down hy hz hT hc
  · obtain ⟨g,hgo,hgy,hg⟩ := RootedCuts.pair_align hh o y o z hc
    have ho : F.r o (g o) := by rw [hgo]
    apply Set.ext
    intro a
    constructor
    · intro ha
      exact (hn' ⟨a,ha⟩).elim
    · intro ha
      obtain ⟨b,rfl⟩ := g.surjective a
      rw [← hgy] at ha
      exact (hn' ⟨b,(hull_move D p down g hg ho y b).mp ha⟩).elim

/-- A nonempty state has both unbounded strict hulls in the actual lower
    owner order. Finiteness of rooted colours forces every class-stabilising
    permutation to fix each hull, and the actual class is transitive. -/
theorem hull_full (p : A.Colour s s) (hp : RankColour T R p) (down : Bool)
    {y x : X s} (hx : F.r o x) (hxy : A.colour s s x y = p) :
    ∀ a, F.r o a → a ∈ Hull D p down y := by
  let Q := Quotient (lowerCut h.upper o E)
  let : LinearOrder Q := D.ownerOrder
  let x' := ofClass h.upper o ⟨x,hx⟩
  have hne : ∃ b, b ∈ Hull D p down y := by
    cases down
    · obtain ⟨q,hq⟩ := @exists_gt Q D.ownerOrder.toLT D.noMax (Quotient.mk _ x')
      obtain ⟨b,rfl⟩ := Quotient.mk_surjective q
      exact ⟨b.val,in_class b,x,hx,hxy,(D.owner_lt x' b).mp hq⟩
    · obtain ⟨q,hq⟩ := @exists_lt Q D.ownerOrder.toLT D.noMin (Quotient.mk _ x')
      obtain ⟨b,rfl⟩ := Quotient.mk_surjective q
      exact ⟨b.val,in_class b,x,hx,hxy,(D.owner_lt b x').mp hq⟩
  obtain ⟨b,hb⟩ := hne
  have hbF : F.r o b := hb.1
  intro a ha
  obtain ⟨g,hgb,hg⟩ := BinarySections.pointAlign_of_homogeneous hh s b a
  have hga : F.r (g o) a := by
    rw [← hgb]
    exact (h.upper _ _ _ _ (hg o b)).mpr hbF
  have ho : F.r o (g o) := F.iseqv.trans ha (F.iseqv.symm hga)
  have he := hull_move D p down g hg ho
  have fixed := finite_chain_fixed (Hull D p down) (A.colour s s o)
    (hull_root_colour D hn hh hno k hFT floor cyc p hp down) (hull_total D p down) g g he y
  have hm := (he y b).mpr hb
  rw [fixed,hgb] at hm
  exact hm

/-- Both signs of the lower ordered rank occur in the mixed exterior menu
    when the higher rank has monochromatic directed triangles. -/
theorem recurrent_menu_signs {u v' y : X s} (Dlow : Data h u)
    (huv : F.r u v') (huy : R.r u y) (hout : ¬ T.r u y) :
    ∃ a b : A.Colour s s, RankColour E F a ∧ RankColour E F b ∧ Dlow.Forward a ∧ ¬ Dlow.Forward b ∧
      Menu (A.colour s s u y) (A.colour s s v' y) a ∧ Menu (A.colour s s u y) (A.colour s s v' y) b := by
  have hvT := hFT _ _ huv
  have hq : RankColour T R (A.colour s s v' y) :=
    ⟨v',y,rfl,R.iseqv.trans (R.iseqv.symm (k.refines _ _ hvT)) huy,
      fun e => hout (T.iseqv.trans hvT e)⟩
  obtain ⟨_,a,haF,hay,ha⟩ := hull_full Dlow hn hh hno k hFT floor cyc _ hq true huv rfl u (F.iseqv.refl _)
  obtain ⟨_,b,hbF,hby,hb⟩ := hull_full Dlow hn hh hno k hFT floor cyc _ hq false huv rfl u (F.iseqv.refl _)
  have hra : RankColour E F (A.colour s s u a) := ⟨u,a,rfl,haF,ha.1⟩
  have hrb : RankColour E F (A.colour s s b u) := ⟨b,u,rfl,F.iseqv.symm hbF,hb.1⟩
  have hrb' : RankColour E F (A.colour s s u b) := ⟨u,b,rfl,hbF,fun he => hb.1 (E.iseqv.symm he)⟩
  refine ⟨_,_,hra,hrb',ha.2,?_,⟨u,a,y,rfl,hay,rfl⟩,⟨u,b,y,rfl,hby,rfl⟩⟩
  rw [A.colour_converse s s b u]
  exact fun hc => (converse_forward Dlow hrb).mp hc hb.2

/-- Full lower-rank exterior menus in the cyclic higher-rank case. -/
theorem recurrent_full {u v' y : X s} (Dlow : Data h u)
    (huv : F.r u v') (huy : R.r u y) (hout : ¬ T.r u y)
    {r : A.Colour s s} (hrank : RankColour E F r) :
    Menu (A.colour s s u y) (A.colour s s v' y) r := by
  obtain ⟨a,b,_,hb,ha,hback,hm,hm'⟩ := recurrent_menu_signs hn hh hno k hFT floor cyc Dlow huv huy hout
  have hu : ¬ F.r u y := fun he => hout (hFT _ _ he)
  have hv : ¬ F.r v' y := fun he => hu (F.iseqv.trans huv he)
  exact StandardMenuReduction.full_of_signs Dlow _ _ r b hn hh hno a ha hb hback ⟨u,y,rfl⟩ ⟨v',y,rfl⟩
    (fun c hc => repeated_full hn hh hno h floor hu hc)
    (fun c hc => repeated_full hn hh hno h floor hv hc) hm hm' hrank

end Native
end Actual
end NspFormalization.RecurrentMenuGeometry
