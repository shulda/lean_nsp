import NspFormalization.SafeBandAlignment

set_option maxHeartbeats 1500000

namespace NspFormalization.SafeBandAlignmentFamily
open OrderPlacement OrderPlacement.LocalOrder SafeNativeRowCompiler
open SafeBandFamily SafeBandAlignment SafeBandUniform ExteriorProfiles ProfileNormalization
open ComponentRepair TwoBlockRepair SafeBandProfiles SafeComponentIndependence Cslib.Complexity

universe v a
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {W I : S → Type v} {K : Type v} {B : K → Type v}
variable {J : K → S → Type v} {g : ∀ k, Assignment (J k) X}
variable {Q : K → Type a} [∀ k, LinearOrder (Q k)]
variable (L : ∀ k, LocalOrder A (g k) (Q k)) (D : ∀ k, DomainReader (L k))
variable (tags : ∀ k, Sigma W → Option (B k)) (bands : ∀ k, B k → Nat)

/-- A completely classified realization with no prescribed order inside
    individual bands. -/
def BandGood (w : Assignment W X) : Prop :=
  ∀ k, (∀ s x, tags k ⟨s,x⟩ = none → ¬ (L k).Domain s (w s x)) ∧
    ∃ val : B k → Q k, Function.Injective val ∧
      (∀ i j, bands k i < bands k j → val i < val j) ∧
      ∀ s x b, tags k ⟨s,x⟩ = some b →
        (L k).Domain s (w s x) ∧ (L k).value s (w s x) = val b

variable (hsep : ∀ k l, k ≠ l → ∀ s x, (L k).Domain s x → ¬ (L l).Domain s x)

include hsep in
theorem other_exterior {w : Assignment W X} (hw : BandGood L tags bands w)
    {k l : K} (hne : k ≠ l) (i : Sigma W) (b : B l) (h : tags l i = some b) :
    tags k i = none := by
  cases ht : tags k i with
  | none => rfl
  | some c =>
    obtain ⟨_,_,_,hk⟩ := (hw k).2
    obtain ⟨_,_,_,hl⟩ := (hw l).2
    exact (hsep k l hne i.1 _ (hk i.1 i.2 c ht).1 (hl i.1 i.2 b h).1).elim

include hsep in
theorem hidden_exclusive {w : Assignment W X} (hw : BandGood L tags bands w)
    {k l : K} (hne : k ≠ l) (e : Edge W)
    (hk : Hidden (tags k) (bands k) e) : ¬ Hidden (tags l) (bands l) e := by
  obtain ⟨b,c,hb,hc,_,_⟩ := hk
  rintro ⟨d,f,hd,hf,_,_⟩
  have he := other_exterior L tags bands hsep hw hne e.1 d hd
  rw [hb] at he
  cases he

variable (idx : ∀ s, I s → W s)

/-- Actual shared indices, in the original tags of the lift being edited. -/
def baseEdge (e : Edge I) : Edge W :=
  (⟨e.1.1,idx e.1.1 e.1.2⟩,⟨e.2.1,idx e.2.1 e.2.2⟩)

abbrev baseTag (k : K) (i : Sigma I) := tags k ⟨i.1,idx i.1 i.2⟩
abbrev Selected (k : K) (b : B k) (s : S) := Block (baseTag tags idx k) b s

def selectedIndex (k : K) (b : B k) (s : S)
    (x : Selected tags idx k b s) : Block (tags k) b s :=
  ⟨idx s x.val,x.property⟩

/-- Compatibility of the common projected diagram, measured by the
    actual profiles of the component being edited. -/
def Compatible (w : Assignment W X) (target : Assignment I X) : Prop :=
  (∀ e : Edge I, (∀ k, ¬ Hidden (tags k) (bands k) (baseEdge idx e)) →
    colour (A := A) target e = colour w (baseEdge idx e)) ∧
  ∀ k (e : Edge I), Hidden (tags k) (bands k) (baseEdge idx e) →
    (exteriorRule (L k) (D k)).Includes ()
      (colour w (baseEdge idx e)) (colour target e)

def FineAt (w : Assignment W X) (target : Assignment I X) (k : K) : Prop :=
  ∀ e : Edge I, Hidden (tags k) (bands k) (baseEdge idx e) →
    colour (A := A) w (baseEdge idx e) = colour target e

/-- The selected vertices of the other actual realization retain their
    child partition. No choice of its orientation is needed. -/
structure TargetAt (target : Assignment I X) (k : K) : Prop where
  domain : ∀ b s (x : Selected tags idx k b s), (L k).Domain s (target s x.val)
  tied : ∀ b s t (x : Selected tags idx k b s) (y : Selected tags idx k b t),
    (L k).value s (target s x.val) = (L k).value t (target t y.val)
  distinct : ∀ b c, b ≠ c → ∀ s t (x : Selected tags idx k b s) (y : Selected tags idx k c t),
    (L k).value s (target s x.val) ≠ (L k).value t (target t y.val)

theorem hidden_encoded (k : K) (e : Edge W) :
    hiddenLayout (bands k) (edgeEncode (tags k) e) = some () ↔ Hidden (tags k) (bands k) e := by
  classical
  rcases e with ⟨⟨s,x⟩,⟨t,y⟩⟩
  unfold edgeEncode
  cases hx : tags k ⟨s,x⟩ with
  | none =>
    rw [encode_frame (tags k) s ⟨x,hx⟩]
    simp [hiddenLayout,Hidden,hx]
  | some b =>
    rw [encode_block (tags k) b s ⟨x,hx⟩]
    cases hy : tags k ⟨t,y⟩ with
    | none =>
      rw [encode_frame (tags k) t ⟨y,hy⟩]
      simp [hiddenLayout,Hidden,hy]
    | some c =>
      rw [encode_block (tags k) c t ⟨y,hy⟩]
      simp [hiddenLayout,Hidden,hx,hy]

include hsep in
theorem selected_visible {w : Assignment W X} (hw : BandGood L tags bands w)
    (k : K) (i j : Sigma I) (b c : B k)
    (hb : baseTag tags idx k i = some b) (hc : baseTag tags idx k j = some c)
    (hn : b = c ∨ bands k b ≠ bands k c) :
    ∀ l, ¬ Hidden (tags l) (bands l) (baseEdge idx (i,j)) := by
  intro l
  rintro ⟨d,f,hd,hf,hdf,hband⟩
  by_cases h : k = l
  · subst l
    have hbd : b = d := Option.some.inj (hb.symm.trans hd)
    have hcf : c = f := Option.some.inj (hc.symm.trans hf)
    subst d; subst f
    rcases hn with he | hne
    · exact hdf he
    · exact hne hband
  · have he := other_exterior L tags bands hsep hw (Ne.symm h) (baseEdge idx (i,j)).1 b hb
    rw [hd] at he
    cases he


section Target
variable {J' : K → S → Type v} {g' : ∀ k, Assignment (J' k) X}
variable {R : K → Type a} [∀ k, LinearOrder (R k)]
variable (M : ∀ k, LocalOrder A (g' k) (R k))
variable (move : K → Relabelling A)
variable (motion : ∀ k, ComponentMotion (L k) (M k) (move k))

def pulled (target : Assignment I X) (k : K) : Assignment I X :=
  fun s x => (move k).backward s (target s x)

theorem pulled_colour (target : Assignment I X) (k : K) (e : Edge I) :
    colour (A := A) (pulled move target k) e = colour target e := by
  rcases e with ⟨⟨s,x⟩,⟨t,y⟩⟩
  unfold colour
  rw [← (move k).preserves]
  simp only [pulled, (move k).forward_backward]

include motion in
theorem target_pull (target : Assignment I X) (k : K)
    (ht : TargetAt M tags idx target k) :
    TargetAt L tags idx (pulled move target k) k := by
  have hd (b : B k) (s : S) (x : Selected tags idx k b s) :
      (L k).Domain s (pulled move target k s x.val) := by
    apply ((motion k).domain s _).mp
    simpa only [pulled,(move k).forward_backward] using ht.domain b s x
  have diff (b c : B k) (s t : S) (x : Selected tags idx k b s) (y : Selected tags idx k c t) :
      ((M k).value s (target s x.val) ≠ (M k).value t (target t y.val)) ↔
      ((L k).value s (pulled move target k s x.val) ≠
        (L k).value t (pulled move target k t y.val)) := by
    simpa only [pulled,(move k).forward_backward] using
      (motion k).distinct s t (pulled move target k s x.val) (pulled move target k t y.val)
        (hd b s x) (hd c t y)
  refine ⟨hd,?_,?_⟩
  · intro b s t x y
    by_contra hn
    exact ((diff b b s t x y).mpr hn) (ht.tied b s t x y)
  · intro b c hbc s t x y
    exact (diff b c s t x y).mp (ht.distinct b c hbc s t x y)

end Target

include hsep in
theorem shared_match {w : Assignment W X} (hw : BandGood L tags bands w)
    (target : Assignment I X) (H : Compatible L D tags bands idx w target)
    (k : K) (ht : TargetAt L tags idx target k) :
    SharedMatch (L k) (D k) (bands k) (selectedIndex tags idx k)
      (split (tags k) w) (fun b s (x : Selected tags idx k b s) => target s x.val) := by
  refine ⟨?_,?_,ht.domain,ht.tied,ht.distinct,?_⟩
  · intro b s t x y
    have he := H.1 (⟨s,x.val⟩,⟨t,y.val⟩)
      (selected_visible L tags bands hsep idx hw k ⟨s,x.val⟩ ⟨t,y.val⟩ b b
        x.property y.property (Or.inl rfl))
    exact he
  · intro b c hbc s t x y
    have he := H.1 (⟨s,x.val⟩,⟨t,y.val⟩)
      (selected_visible L tags bands hsep idx hw k ⟨s,x.val⟩ ⟨t,y.val⟩ b c
        x.property y.property (Or.inr hbc))
    exact he
  · intro b c hbc hb s t x y
    exact H.2 k (⟨s,x.val⟩,⟨t,y.val⟩) ⟨b,c,x.property,y.property,hbc,hb⟩

/-- Compatibility is preserved under a bidirectional projected edit. -/
theorem compatible_of_extends {w z : Assignment W X} {target : Assignment I X}
    (H : Compatible L D tags bands idx w target) (he : ExtendsFamily L D tags bands z w) :
    Compatible L D tags bands idx z target :=
  ⟨fun e hn => (H.1 e hn).trans (he.1 _ hn),
    fun k e h => (exteriorRule (L k) (D k)).includes_trans () (he.2 k _ h) (H.2 k e h)⟩

theorem compatible_pulled (move : K → Relabelling A) {w : Assignment W X}
    {target : Assignment I X} (H : Compatible L D tags bands idx w target) (k : K) :
    Compatible L D tags bands idx w (pulled move target k) := by
  refine ⟨?_,?_⟩
  · intro e h
    exact (pulled_colour move target k e).trans (H.1 e h)
  · intro l e h
    rw [pulled_colour]
    exact H.2 l e h

include hsep in
theorem edit_other_colour {w z : Assignment W X} {k l : K}
    (he : Edit L D tags bands w z k) (hw : BandGood L tags bands w) (hne : k ≠ l)
    (e : Edge W) (h : Hidden (tags l) (bands l) e) : colour (A := A) z e = colour w e :=
  he.visible e (hidden_exclusive L tags bands hsep hw (Ne.symm hne) e h)

include hsep in
theorem edit_extends {w z : Assignment W X} {k : K}
    (he : Edit L D tags bands w z k) (hw : BandGood L tags bands w) :
    ExtendsFamily L D tags bands w z := by
  refine ⟨fun e h => he.visible e (h k),?_⟩
  intro l e h
  by_cases hl : l = k
  · subst l; exact he.hidden e h
  · rw [edit_other_colour L D tags bands hsep he hw (Ne.symm hl) e h]
    exact (exteriorRule (L l) (D l)).includes_refl () _

include hsep in
theorem edit_other_normal {w z : Assignment W X} {k l : K}
    (he : Edit L D tags bands w z k) (hw : BandGood L tags bands w) (hne : k ≠ l)
    (hn : NormalAt L D tags bands w l) : NormalAt L D tags bands z l := by
  intro e h c hc hi
  have heq := edit_other_colour L D tags bands hsep he hw hne e h
  rw [heq] at hi ⊢
  exact hn e h c hc hi

include hsep in
theorem edit_other_fine {w z : Assignment W X} {k l : K} {target : Assignment I X}
    (he : Edit L D tags bands w z k) (hw : BandGood L tags bands w) (hne : k ≠ l)
    (hf : FineAt (A := A) tags bands idx w target l) : FineAt (A := A) tags bands idx z target l := by
  intro e h
  exact (edit_other_colour L D tags bands hsep he hw hne _ h).trans (hf e h)



theorem normal_split (w : Assignment W X) (k : K)
    (hn : NormalAt L D tags bands w k) :
    Normalized (exteriorRule (L k) (D k)) (hiddenLayout (bands k)) (allowed (L k))
      (split (tags k) w) := by
  rintro ⟨⟨s,x⟩,⟨t,y⟩⟩ u he c hc hi
  cases u
  let e : Edge W := (⟨s,decode (tags k) s x⟩,⟨t,decode (tags k) t y⟩)
  have heq : edgeEncode (tags k) e = (⟨s,x⟩,⟨t,y⟩) := by
    simp [edgeEncode,e]
  rw [← heq] at he
  exact hn e ((hidden_encoded tags bands k e).mp he) c hc hi

section Repair
variable {J' : K → S → Type v} {g' : ∀ k, Assignment (J' k) X}
variable {R : K → Type a} [∀ k, LinearOrder (R k)]
variable (M : ∀ k, LocalOrder A (g' k) (R k))
variable (move : K → Relabelling A)
variable (motion : ∀ k, ComponentMotion (L k) (M k) (move k))
variable [∀ k, DenselyOrdered (Q k)] [∀ k, NoMinOrder (Q k)] [∀ k, NoMaxOrder (Q k)]
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (ref : K → S) (G : ∀ k, Geometry (L k) (ref k))
variable (hn : ∀ U : S → Type v, TriangleNormal A U)
variable (hh : ∀ U : S → Type v, ExtendsFiniteIsomorphisms A U)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hJ : ∀ k, FiniteFamily (J k)) (hW : FiniteFamily W) (hI : FiniteFamily I)
variable (hblocks : ∀ k b, ∃ i : Sigma W, tags k i = some b)

include motion G hn hh hno hJ hW hI hblocks hsep in
/-- Align one actual component against its selected part in the other
    realization, over all the exterior indices. The edit is reversible
    at the level of projected labels, not necessarily of fine labels. -/
theorem align_one (w : Assignment W X) (hw : BandGood L tags bands w)
    (target : Assignment I X) (H : Compatible L D tags bands idx w target)
    (k : K) (ht : TargetAt M tags idx target k)
    (hmax : NormalAt L D tags bands w k) :
    ∃ z, BandGood L tags bands z ∧
      Edit L D tags bands w z k ∧ Edit L D tags bands z w k ∧
      NormalAt L D tags bands z k ∧ FineAt (A := A) tags bands idx z target k := by
  let tag := tags k
  let f : Assignment (All (Frame tag) (Block tag)) X := split tag w
  let frame : Assignment (Frame tag) X := fun s x => w s x.val
  have hgood : BandRealization (L k) (bands k) frame f := by
    obtain ⟨v,hv,hband,hm⟩ := (hw k).2
    exact ⟨fun _ _ => rfl,v,hv,hband,fun b s x => hm s x.val b x.property⟩
  have hext (s : S) (x : Frame tag s) : ¬ (L k).Domain s (frame s x) := (hw k).1 s x.val x.property
  have hne (b : B k) : Nonempty (Sigma (Block tag b)) := by
    obtain ⟨⟨s,x⟩,hx⟩ := hblocks k b
    exact ⟨⟨s,⟨x,hx⟩⟩⟩
  let tar := pulled move target k
  have htar : TargetAt L tags idx tar k := target_pull L tags idx M move motion target k ht
  have Htar : Compatible L D tags bands idx w tar :=
    compatible_pulled L D tags bands idx move H k
  have hs := shared_match L D tags bands hsep idx hw tar Htar k htar
  obtain ⟨y,hy,hfor,hback,hm,hsel⟩ :=
    align_bands (L k) (D k) (bands k) frame (selectedIndex tags idx k) f
      (fun b s (x : Selected tags idx k b s) => tar s x.val) hs
      (G k) hn hh hno (hJ k) (finite_frame tag hW) (finite_block tag hW)
      (finite_vertices tag hW) hne (finite_block (baseTag tags idx k) hI) hext hgood
      (normal_split L D tags bands w k hmax)
  let z := join tag y
  obtain ⟨hfix,val,hinj,hband,hdom⟩ := hy
  have fix (s : S) (x : W s) (hx : tag ⟨s,x⟩ = none) : z s x = w s x :=
    (join_frame tag y s ⟨x,hx⟩).trans (hfix s ⟨x,hx⟩)
  have dom (s : S) (x : W s) (b : B k) (hx : tag ⟨s,x⟩ = some b) :
      (L k).Domain s (z s x) ∧ (L k).value s (z s x) = val b := by
    rw [show z s x = y s (.inr ⟨b,⟨x,hx⟩⟩) from join_block tag y b s ⟨x,hx⟩]
    exact hdom b s ⟨x,hx⟩
  have good : BandGood L tags bands z := by
    intro l
    by_cases h : l = k
    · subst l
      exact ⟨fun s x hx => by rw [fix s x hx]; exact (hw k).1 s x hx,val,hinj,hband,dom⟩
    · have hkl : k ≠ l := Ne.symm h
      obtain ⟨vl,hl,hbl,hvl⟩ := (hw l).2
      refine ⟨?_,vl,hl,hbl,?_⟩
      · intro s x hx
        cases ht' : tag ⟨s,x⟩ with
        | none => rw [fix s x ht']; exact (hw l).1 s x hx
        | some b => exact hsep k l hkl s _ (dom s x b ht').1
      · intro s x b hx
        rw [fix s x (other_exterior L tags bands hsep hw hkl ⟨s,x⟩ b hx)]
        exact hvl s x b hx
  have vis (e : Edge W) (hne : ¬ Hidden (tags k) (bands k) e) :
      colour (A := A) z e = colour w e := by
    have hl : hiddenLayout (bands k) (edgeEncode tag e) = none := by
      cases h : hiddenLayout (bands k) (edgeEncode tag e) with
      | none => rfl
      | some u => cases u; exact (hne ((hidden_encoded tags bands k e).mp h)).elim
    rw [colour_join,← colour_split tag w e]
    exact hfor.1 _ hl
  have forward : Edit L D tags bands w z k := by
    refine ⟨fix,vis,?_⟩
    intro e h
    rw [colour_join,← colour_split tag w e]
    exact hfor.2 _ () ((hidden_encoded tags bands k e).mpr h)
  have backward : Edit L D tags bands z w k := by
    refine ⟨fun s x h => (fix s x h).symm,fun e h => (vis e h).symm,?_⟩
    intro e h
    rw [colour_join,← colour_split tag w e]
    exact hback.2 _ () ((hidden_encoded tags bands k e).mpr h)
  refine ⟨z,good,forward,backward,?_,?_⟩
  · intro e h c hc hi
    rw [colour_join] at hi ⊢
    exact hm _ () ((hidden_encoded tags bands k e).mpr h) c hc hi
  · rintro ⟨⟨s,x⟩,⟨t,x'⟩⟩ ⟨b,c,hb,hc,_,_⟩
    let u : Selected tags idx k b s := ⟨x,hb⟩
    let u' : Selected tags idx k c t := ⟨x',hc⟩
    have he := hsel b c s t u u'
    have hcol := pulled_colour move target k (⟨s,x⟩,⟨t,x'⟩)
    change A.colour s t (z s (idx s x)) (z t (idx t x')) = _
    rw [show z s (idx s x) = y s (.inr ⟨b,selectedIndex tags idx k b s u⟩) from
          join_block tag y b s (selectedIndex tags idx k b s u),
        show z t (idx t x') = y t (.inr ⟨c,selectedIndex tags idx k c t u'⟩) from
          join_block tag y c t (selectedIndex tags idx k c t u')]
    exact he.trans hcol


include motion G hn hh hno hJ hW hI hblocks hsep in
/-- Align all listed components by successive actual repairs. Each repair
    preserves the complete projected diagram and already aligned hidden
    base labels in every other component. -/
theorem align_list (ks : List K) (w : Assignment W X)
    (hw : BandGood L tags bands w)
    (target : Assignment I X) (H : Compatible L D tags bands idx w target)
    (ht : ∀ k, TargetAt M tags idx target k)
    (hmax : ∀ k, NormalAt L D tags bands w k) :
    ∃ z, BandGood L tags bands z ∧
      ExtendsFamily L D tags bands w z ∧ ExtendsFamily L D tags bands z w ∧
      (∀ k, NormalAt L D tags bands z k) ∧
      Compatible L D tags bands idx z target ∧
      ∀ k ∈ ks, FineAt (A := A) tags bands idx z target k := by
  induction ks with
  | nil => exact ⟨w,hw,extendsFamily_refl L D tags bands w,
      extendsFamily_refl L D tags bands w,hmax,H,by simp⟩
  | cons k ks ih =>
    obtain ⟨y,hy,he,heback,hnorm,Hy,hfine⟩ := ih
    obtain ⟨z,hz,hed,hedback,hkmax,hkfine⟩ :=
      align_one L D tags bands hsep idx M move motion ref G hn hh hno
        hJ hW hI hblocks y hy target Hy k (ht k) (hnorm k)
    have hfor := edit_extends L D tags bands hsep hed hy
    have hback := edit_extends L D tags bands hsep hedback hz
    refine ⟨z,hz,extendsFamily_trans L D tags bands he hfor,
      extendsFamily_trans L D tags bands hback heback,?_,
      compatible_of_extends L D tags bands idx Hy hback,?_⟩
    · intro l
      by_cases hl : l = k
      · subst l; exact hkmax
      · exact edit_other_normal L D tags bands hsep hed hy (Ne.symm hl) (hnorm l)
    · intro l hl
      by_cases heq : l = k
      · subst l; exact hkfine
      · exact edit_other_fine L D tags bands hsep idx hed hy (Ne.symm heq)
          (hfine l ((List.mem_cons.mp hl).resolve_left heq))

include motion G hn hh hno hJ hW hI hblocks hsep in
/-- Finite family alignment on the whole common base. Every old
    projected label is retained exactly (mutual profile inclusion),
    and every pair in the common base now has the target fine colour. -/
theorem align_family [Finite K] (w : Assignment W X)
    (hw : BandGood L tags bands w)
    (target : Assignment I X) (H : Compatible L D tags bands idx w target)
    (ht : ∀ k, TargetAt M tags idx target k)
    (hmax : ∀ k, NormalAt L D tags bands w k) :
    ∃ z, BandGood L tags bands z ∧
      ExtendsFamily L D tags bands w z ∧ ExtendsFamily L D tags bands z w ∧
      (∀ k, NormalAt L D tags bands z k) ∧
      ∀ e : Edge I, colour (A := A) z (baseEdge idx e) = colour target e := by
  classical
  let : Fintype K := Fintype.ofFinite _
  obtain ⟨z,hz,he,hback,hnorm,Hz,hfine⟩ :=
    align_list L D tags bands hsep idx M move motion ref G hn hh hno hJ hW hI hblocks
      (Finset.univ : Finset K).toList w hw target H ht hmax
  refine ⟨z,hz,he,hback,hnorm,?_⟩
  intro e
  by_cases hv : ∀ k, ¬ Hidden (tags k) (bands k) (baseEdge idx e)
  · exact (Hz.1 e hv).symm
  · obtain ⟨k,hk⟩ := not_forall.mp hv
    exact hfine k (by simp) e (not_not.mp hk)

end Repair

end NspFormalization.SafeBandAlignmentFamily
