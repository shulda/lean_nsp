import NspFormalization.HiddenSpokeRepresentatives
import NspFormalization.ResetFrameFold

namespace NspFormalization.SuccessiveHiddenSpokes

open BinaryExtraction CutGeometry RootedSquares OrderPlacement
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {s : S} {E F : Setoid (X s)}
variable {J : S → Type v} (g : Assignment J X)
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)

include hn hh in
private theorem attach {d : A.Colour s s}
    (hJ : FiniteFamily J) (o : X s) (p : ∀ t, J t → A.Colour s t)
    (hd : OneSidedSpokes.Internal (A := A) E F d)
    (hmenu : ∀ t i, OneSidedSpokes.Menu E F (A.colour s t o (g t i)) (p t i) d)
    (hpair : ∀ t r i j, Triangle A s t r (p t i) (A.colour t r (g t i) (g r j)) (p r j)) :
    ∃ z, A.colour s s o z = d ∧ ∀ t i, A.colour s t z (g t i) = p t i := by
  let G := withFrame g (unaryAssignment o)
  let q (t : S) (i : FrameAnd J (RefSlot.{u,v} s) t) : A.Colour t s :=
    match i with
    | .inl i => A.converse s t (p t i)
    | .inr i => i.down.down ▸ d
  have tri (t r : S) (i : FrameAnd J (RefSlot.{u,v} s) t)
      (j : FrameAnd J (RefSlot.{u,v} s) r) :
      Triangle A t r s (A.colour t r (G t i) (G r j)) (q r j) (q t i) := by
    rcases i with i|⟨⟨⟨hi⟩⟩⟩ <;> rcases j with j|⟨⟨⟨hj⟩⟩⟩
    · obtain ⟨a,b,c,hab,hbc,hac⟩ := hpair t r i j
      refine ⟨b,c,a,hbc,?_,?_⟩
      · change A.colour r s c a = A.converse s r (p r j)
        rw [A.colour_converse s r a c,hac]
      · change A.colour t s b a = A.converse s t (p t i)
        rw [A.colour_converse s t a b,hab]
    · subst r
      obtain ⟨a,b,c,_,_,hab,hac,hbc⟩ := hmenu t i
      refine ⟨c,a,b,?_,hab,?_⟩
      · change A.colour t s c a = A.colour t s (g t i) o
        rw [A.colour_converse s t a c,A.colour_converse s t o (g t i),hac]
      · change A.colour t s c b = A.converse s t (p t i)
        rw [A.colour_converse s t b c,hbc]
    · subst t
      obtain ⟨a,b,c,_,_,hab,hac,hbc⟩ := hmenu r j
      refine ⟨a,c,b,hac,?_,hab⟩
      change A.colour r s c b = A.converse s r (p r j)
      rw [A.colour_converse s r b c,hbc]
    · subst t; subst r
      obtain ⟨a,b,_,_,hab⟩ := hd
      refine ⟨a,a,b,?_,hab,hab⟩
      change A.colour s s a a = A.colour s s o o
      rw [(A.identity_iff _ _ _).mpr rfl,(A.identity_iff _ _ _).mpr rfl]
  obtain ⟨z,hz⟩ := ResetFrameFold.attach G (hJ.sum (refSlot_finite s)) hn hh o q tri
  refine ⟨z,hz s (.inr ⟨⟨rfl⟩⟩),fun t i => ?_⟩
  have h : A.colour t s (g t i) z = A.converse s t (p t i) := hz t (.inl i)
  have hc := congrArg (A.converse t s) h
  obtain ⟨_,a,b,_,_,_,_,hab⟩ := hmenu t i
  rw [← hab,← A.colour_converse s t a b,← A.colour_converse t s b a,
    ← A.colour_converse t s (g t i) z] at hc
  exact hc.trans hab

variable (hE : ColourInvariant (A.colour s s) E)
variable (hF : ColourInvariant (A.colour s s) F)

include hn hh hE hF in
/-- Prescribe compatible spokes to a finite mixed real frame without
    leaving a specified actual cut class. Each earlier spoke absorbs
    the colour of the change required to set the next spoke. -/
theorem prescribe (hJ : FiniteFamily J) (o : X s) (p : ∀ t, J t → A.Colour s t)
    (hne : ∃ r, OneSidedSpokes.Internal (A := A) E F r)
    (hlift : ∀ t i, OneSidedSpokes.Lift E (p t i) (A.colour s t o (g t i)))
    (hcovers : ∀ t i, OneSidedSpokes.RepeatedCovers E F (p t i))
    (hpair : ∀ t r i j, Triangle A s t r (p t i) (A.colour t r (g t i) (g r j)) (p r j)) :
    ∃ z, E.r o z ∧ ∀ t i, A.colour s t z (g t i) = p t i := by
  classical
  have ht := full_edge_transitive hh
  have realize_on (L : List (Sigma J)) : ∃ x, E.r o x ∧
      ∀ i ∈ L, A.colour s i.1 x (g i.1 i.2) = p i.1 i.2 := by
    induction L with
    | nil => exact ⟨o,E.iseqv.refl o,by simp⟩
    | cons i L ih =>
      obtain ⟨x,hx,hxs⟩ := ih
      obtain ⟨y,hy,hyc⟩ := (OneSidedSpokes.lift_iff hE ht o (g i.1 i.2)).mp (hlift i.1 i.2)
      have hex : ∃ w, E.r o w ∧ ¬ F.r x w ∧ A.colour s i.1 w (g i.1 i.2) = p i.1 i.2 := by
        by_cases hxy : F.r x y
        · obtain ⟨r,hr⟩ := hne
          obtain ⟨w,hyw,hnw,_,hwc⟩ := OneSidedSpokes.repeated_forward hE ht hF
            (hcovers i.1 i.2) hr hyc
          exact ⟨w,E.iseqv.trans hy hyw,fun h => hnw (F.iseqv.trans (F.iseqv.symm hxy) h),hwc⟩
        · exact ⟨y,hy,hxy,hyc⟩
      obtain ⟨w,hw,hsep,hc⟩ := hex
      let d := A.colour s s x w
      have hd : OneSidedSpokes.Internal (A := A) E F d :=
        ⟨x,w,E.iseqv.trans (E.iseqv.symm hx) hw,hsep,rfl⟩
      let K (t : S) := { j : J t // (⟨t,j⟩ : Sigma J) ∈ i :: L }
      let G (t : S) (j : K t) := g t j.val
      let q (t : S) (j : K t) := p t j.val
      let : Finite (Sigma J) := hJ.to_finite
      let : Finite (Sigma K) := Finite.of_injective
        (fun j : Sigma K => (⟨j.1,j.2.val⟩ : Sigma J))
        (by
          rintro ⟨t,j⟩ ⟨r,k⟩ h
          change (⟨t,j.val⟩ : Sigma J) = ⟨r,k.val⟩ at h
          obtain ⟨rfl,hjk⟩ := Sigma.mk.inj h
          exact Sigma.ext rfl (heq_of_eq (Subtype.ext (eq_of_heq hjk))))
      have hmenu (t : S) (j : K t) :
          OneSidedSpokes.Menu E F (A.colour s t x (G t j)) (q t j) d := by
        let a : Sigma J := ⟨t,j.val⟩
        have ha : a ∈ i :: L := j.property
        rcases List.mem_cons.mp ha with ha | ha
        · change OneSidedSpokes.Menu E F (A.colour s a.1 x (g a.1 a.2)) (p a.1 a.2) d
          rw [ha]
          exact ⟨x,w,g i.1 i.2,E.iseqv.trans (E.iseqv.symm hx) hw,hsep,rfl,rfl,hc⟩
        · obtain ⟨b,c,e,hbc,hbe,hce⟩ := hcovers t j.val d hd
          have hrel : E.r x w := E.iseqv.trans (E.iseqv.symm hx) hw
          exact ⟨b,c,e,(hE _ _ _ _ hbc).mpr hrel,fun h => hsep ((hF _ _ _ _ hbc).mp h),
            hbc,hbe.trans (hxs a ha).symm,hce⟩
      obtain ⟨z,hz,hspokes⟩ := attach G hn hh FiniteFamily.of_finite x q hd hmenu
        (fun t r i j => hpair t r i.val j.val)
      exact ⟨z,E.iseqv.trans hx ((hE _ _ _ _ hz).mpr (E.iseqv.trans (E.iseqv.symm hx) hw)),
        fun j hj => hspokes j.1 ⟨j.2,hj⟩⟩
  obtain ⟨L,hL⟩ := hJ
  obtain ⟨z,hz,hspokes⟩ := realize_on L
  exact ⟨z,hz,fun t i => hspokes ⟨t,i⟩ (hL ⟨t,i⟩)⟩

include hn hh hE hF in
/-- The good frame type in a class provides compatible spokes covering
    every internal external colour. This derives alignment from the grid,
    with no common menu or rotation table. -/
theorem align_of_good
    (hne : ∃ r, OneSidedSpokes.Internal (A := A) E F r)
    (good : ∀ (J : S → Type v) (g : Assignment J X), FiniteFamily J →
      ∀ o : X s, ∃ z, E.r o z ∧ ∀ r, OneSidedSpokes.Internal (A := A) E F r →
        ∃ a b : X s, SameRoot (A := A) g a z ∧ SameRoot (A := A) g b z ∧
          A.colour s s a b = r) :
    HiddenSpokeRepresentatives.Aligns A E := by
  intro J g hJ x y hrecord
  obtain ⟨z,hz,hgood⟩ := good J g hJ y
  let p (t : S) (i : J t) := A.colour s t z (g t i)
  have hc : ∀ t i, OneSidedSpokes.RepeatedCovers E F (p t i) := by
    intro t i r hr
    obtain ⟨a,b,ha,hb,hab⟩ := hgood r hr
    refine ⟨a,b,g t i,hab,?_,?_⟩
    · change A.colour s t a (g t i) = A.colour s t z (g t i)
      rw [A.colour_converse t s (g t i) a,A.colour_converse t s (g t i) z,ha t i]
    · change A.colour s t b (g t i) = A.colour s t z (g t i)
      rw [A.colour_converse t s (g t i) b,A.colour_converse t s (g t i) z,hb t i]
  have hl (t : S) (i : J t) : OneSidedSpokes.Lift E (p t i) (A.colour s t x (g t i)) :=
    OneSidedSpokes.trans hE (full_edge_transitive hh)
      ⟨z,y,g t i,E.iseqv.symm hz,rfl,rfl⟩ (OneSidedSpokes.symm (hrecord t i))
  obtain ⟨u,hu,huz⟩ := prescribe g hn hh hE hF hJ x p hne hl hc
    (fun t r i j => ⟨z,g t i,g r j,rfl,rfl,rfl⟩)
  have hroot : SameRoot (A := A) g u z := by
    intro t i
    rw [A.colour_converse s t u (g t i),A.colour_converse s t z (g t i),huz t i]
  obtain ⟨e,hfix,he⟩ := (sameRoot_iff_orbit g hJ (fun I => relocates_of_homogeneous hh) u z).mp hroot
  exact ⟨e,hfix,E.iseqv.trans
    ((hE _ _ _ _ (e.preserves s s x u)).mpr hu)
    (by rw [he]; exact E.iseqv.symm hz)⟩

end NspFormalization.SuccessiveHiddenSpokes
