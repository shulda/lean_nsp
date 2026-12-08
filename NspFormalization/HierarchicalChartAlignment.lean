import NspFormalization.HierarchicalLocalNormalization
import NspFormalization.SafeBandAlignmentFamily

set_option maxHeartbeats 2000000

namespace NspFormalization.HierarchicalChartAlignment
open OrderPlacement OrderPlacement.LocalOrder SafeNativeRowCompiler
open SafeBandCharts SafeBandUniform SafeBandProfiles ExteriorProfiles
open ProfileNormalization ComponentRepair SafeBandFamily SafeBandAlignmentFamily SafeBandAlignment
open HierarchicalLocalNormalization SafeComponentIndependence Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {W I J : S → Type v} {g : Assignment J X} {Q : Type v} [LinearOrder Q]
variable (L : LocalOrder A g Q) (D : DomainReader L)
variable {n : Nat} (labels : Sigma W → Fin n) (idx : ∀ s, I s → W s)

/-- Only selected vertices inside the current chart are compared. In
    particular the exact exterior colours of the two lifts need not agree. -/
structure LocalMatch (w : Assignment W X) (target : Assignment I X) : Prop where
  domain : ∀ s i, L.Domain s (w s (idx s i)) → L.Domain s (target s i)
  child : ∀ (i j : Sigma I), L.Domain i.1 (w i.1 (idx i.1 i.2)) →
    L.Domain j.1 (w j.1 (idx j.1 j.2)) →
      (L.value i.1 (w i.1 (idx i.1 i.2)) = L.value j.1 (w j.1 (idx j.1 j.2)) ↔
       L.value i.1 (target i.1 i.2) = L.value j.1 (target j.1 j.2))
  visible : ∀ e : Edge I, L.Domain e.1.1 (w e.1.1 (idx e.1.1 e.1.2)) →
    L.Domain e.2.1 (w e.2.1 (idx e.2.1 e.2.2)) →
    ¬ HiddenAt L labels w (baseEdge idx e) → colour (A := A) target e = colour w (baseEdge idx e)
  includes : ∀ e : Edge I, HiddenAt L labels w (baseEdge idx e) →
    (exteriorRule L D).Includes () (colour w (baseEdge idx e)) (colour target e)

variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q]
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include hom normal nonhard in
/-- Align all selected hidden pairs of one dynamically classified chart.
    Other levels are not part of this local classification. -/
theorem align_local {ref : S} (G : Geometry L ref) (hJ : FiniteFamily J)
    (hW : FiniteFamily W) (hI : FiniteFamily I) (w : Assignment W X)
    (hw : EligibleAt L labels w) (target : Assignment I X)
    (hm : LocalMatch L D labels idx w target)
    (hmax : ∀ e, HiddenAt L labels w e →
      TwoBlockRepair.BlockPair.Maximal (C := L) (R := exteriorRule L D) (level := ()) (colour w e)) :
    ∃ z, LocalResult L D labels w z ∧
      ∀ e : Edge I, HiddenAt L labels w (baseEdge idx e) → colour (A := A) z (baseEdge idx e) = colour target e := by
  classical
  let K := ULift.{v} Unit
  let k₀ : K := ⟨()⟩
  let L' : K → LocalOrder A g Q := fun _ => L
  let D' : ∀ k, DomainReader (L' k) := fun _ => D
  let W' : Bool → S → Type v := fun _ => W
  let w' : ∀ d, Assignment (W' d) X := fun _ => w
  let lab : ∀ (_ : K) (d : Bool), Sigma (W' d) → Fin n := fun _ _ i => labels i
  let B (k : K) := ChildBlock L' w' k false
  let tags (k : K) := classify L' w' k false
  let bands (k : K) (b : B k) := (blockBand L' w' lab k false b).val
  have hv : BandValid L' w' lab := by
    intro k d i j h
    exact hw i.val j.val i.property j.property h
  have hbg := classified_good L' w' lab hv false
  have htag (k : K) (i : Sigma W) (b : B k) (hb : tags k i = some b) : bands k b = (labels i).val :=
    congrArg Fin.val (band_of_classified L' w' lab hv k false i b hb)
  let tag := tags k₀
  let band := bands k₀
  let f : Assignment (All (Frame tag) (Block tag)) X := split tag w
  let frame : Assignment (Frame tag) X := fun s x => w s x.val
  have hgood : BandRealization L band frame f := by
    obtain ⟨_,v,hv,hband,hdom⟩ := hbg k₀
    exact ⟨fun _ _ => rfl,v,hv,fun b c h => hband b c h,fun b s x => hdom s x.val b x.property⟩
  have hext (s : S) (x : Frame tag s) : ¬ L.Domain s (frame s x) := (hbg k₀).1 s x.val x.property
  have hne (b : B k₀) : Nonempty (Sigma (Block tag b)) := by
    obtain ⟨⟨s,x⟩,hx⟩ := represented_children L' w' k₀ false b
    exact ⟨⟨s,⟨x,hx⟩⟩⟩
  have part (i : Sigma W) (b : B k₀) (hb : tag i = some b) :
      L.Domain i.1 (w i.1 i.2) ∧ L.value i.1 (w i.1 i.2) = b.val :=
    classified L' w' k₀ false i b hb
  have tag_of (i : Sigma W) (h : L.Domain i.1 (w i.1 i.2)) : ∃ b, tag i = some b :=
    ⟨childBlock L' w' k₀ false ⟨i,h⟩,classify_some L' w' k₀ false ⟨i,h⟩⟩
  have hidden_of (e : Edge W) : SafeBandFamily.Hidden tag band e ↔ HiddenAt L labels w e := by
    constructor
    · rintro ⟨b,c,hb,hc,hn,hs⟩
      obtain ⟨hx,ex⟩ := part e.1 b hb
      obtain ⟨hy,ey⟩ := part e.2 c hc
      exact ⟨hx,hy,fun h => hn (Subtype.ext (ex.symm.trans (h.trans ey))),
        Fin.ext ((htag k₀ e.1 b hb).symm.trans (hs.trans (htag k₀ e.2 c hc)))⟩
    · rintro ⟨hx,hy,hn,hs⟩
      obtain ⟨b,hb⟩ := tag_of e.1 hx
      obtain ⟨c,hc⟩ := tag_of e.2 hy
      exact ⟨b,c,hb,hc,fun h => hn ((part e.1 b hb).2.trans ((congrArg Subtype.val h).trans (part e.2 c hc).2.symm)),
        (htag k₀ e.1 b hb).trans ((congrArg Fin.val hs).trans (htag k₀ e.2 c hc).symm)⟩
  have hn : NormalAt L' D' tags bands w k₀ := fun e h => hmax e ((hidden_of e).mp h)
  have hs : SharedMatch L D band (selectedIndex tags idx k₀) f
      (fun b s (x : Selected tags idx k₀ b s) => target s x.val) := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro b s t x y
      let e : Edge I := (⟨s,x.val⟩,⟨t,y.val⟩)
      have hx := part ⟨s,idx s x.val⟩ b x.property
      have hy := part ⟨t,idx t y.val⟩ b y.property
      exact hm.visible e hx.1 hy.1 (fun h => h.2.2.1 (hx.2.trans hy.2.symm))
    · intro b c hbc s t x y
      let e : Edge I := (⟨s,x.val⟩,⟨t,y.val⟩)
      have hx := part ⟨s,idx s x.val⟩ b x.property
      have hy := part ⟨t,idx t y.val⟩ c y.property
      exact hm.visible e hx.1 hy.1 (fun h => hbc ((htag k₀ _ b x.property).trans
        ((congrArg Fin.val h.2.2.2).trans (htag k₀ _ c y.property).symm)))
    · intro b s x
      exact hm.domain s x.val (part ⟨s,idx s x.val⟩ b x.property).1
    · intro b s t x y
      have hx := part ⟨s,idx s x.val⟩ b x.property
      have hy := part ⟨t,idx t y.val⟩ b y.property
      exact (hm.child ⟨s,x.val⟩ ⟨t,y.val⟩ hx.1 hy.1).mp (hx.2.trans hy.2.symm)
    · intro b c hbc s t x y
      have hx := part ⟨s,idx s x.val⟩ b x.property
      have hy := part ⟨t,idx t y.val⟩ c y.property
      exact fun he => hbc (Subtype.ext (hx.2.symm.trans (((hm.child ⟨s,x.val⟩ ⟨t,y.val⟩ hx.1 hy.1).mpr he).trans hy.2)))
    · intro b c hbc hb s t x y
      let e : Edge I := (⟨s,x.val⟩,⟨t,y.val⟩)
      exact hm.includes e ((hidden_of (baseEdge idx e)).mp ⟨b,c,x.property,y.property,hbc,hb⟩)
  obtain ⟨y,hy,hfor,_,hnew,hsel⟩ := align_bands L D band frame (selectedIndex tags idx k₀) f
    (fun b s (x : Selected tags idx k₀ b s) => target s x.val) hs G normal hom nonhard hJ
    (finite_frame tag hW) (finite_block tag hW) (finite_vertices tag hW) hne
    (finite_block (baseTag tags idx k₀) hI) hext hgood (normal_split L' D' tags bands w k₀ hn)
  let z := join tag y
  obtain ⟨hfix,val,hinj,hband,hdom⟩ := hy
  have fix (s : S) (x : W s) (hx : tag ⟨s,x⟩ = none) : z s x = w s x :=
    (join_frame tag y s ⟨x,hx⟩).trans (hfix s ⟨x,hx⟩)
  have dom (s : S) (x : W s) (b : B k₀) (hx : tag ⟨s,x⟩ = some b) :
      L.Domain s (z s x) ∧ L.value s (z s x) = val b := by
    rw [show z s x = y s (.inr ⟨b,⟨x,hx⟩⟩) from join_block tag y b s ⟨x,hx⟩]
    exact hdom b s ⟨x,hx⟩
  have tag_z (i : Sigma W) : L.Domain i.1 (z i.1 i.2) ↔ ∃ b, tag i = some b := by
    constructor
    · intro hd
      cases h : tag i with
      | none =>
        have hd' : L.Domain i.1 (w i.1 i.2) := by rwa [← fix i.1 i.2 h]
        exact (hext i.1 ⟨i.2,h⟩ hd').elim
      | some b => exact ⟨b,rfl⟩
    · rintro ⟨b,hb⟩; exact (dom i.1 i.2 b hb).1
  have hzHidden (e : Edge W) : SafeBandFamily.Hidden tag band e ↔ HiddenAt L labels z e := by
    constructor
    · rintro ⟨b,c,hb,hc,hn,hs⟩
      obtain ⟨hx,ex⟩ := dom e.1.1 e.1.2 b hb
      obtain ⟨hy,ey⟩ := dom e.2.1 e.2.2 c hc
      exact ⟨hx,hy,fun h => hn (hinj (ex.symm.trans (h.trans ey))),
        Fin.ext ((htag k₀ e.1 b hb).symm.trans (hs.trans (htag k₀ e.2 c hc)))⟩
    · rintro ⟨hx,hy,hn,hs⟩
      obtain ⟨b,hb⟩ := (tag_z e.1).mp hx
      obtain ⟨c,hc⟩ := (tag_z e.2).mp hy
      obtain ⟨_,ex⟩ := dom e.1.1 e.1.2 b hb
      obtain ⟨_,ey⟩ := dom e.2.1 e.2.2 c hc
      exact ⟨b,c,hb,hc,fun h => hn (ex.trans ((congrArg val h).trans ey.symm)),
        (htag k₀ e.1 b hb).trans ((congrArg Fin.val hs).trans (htag k₀ e.2 c hc).symm)⟩
  refine ⟨z,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro s i h
    apply fix
    cases ht : tag ⟨s,i⟩ with
    | none => rfl
    | some b => exact (h (part ⟨s,i⟩ b ht).1).elim
  · intro s i
    exact (show L.Domain s (w s i) ↔ ∃ b, tag ⟨s,i⟩ = some b from
      ⟨tag_of ⟨s,i⟩,fun ⟨b,hb⟩ => (part ⟨s,i⟩ b hb).1⟩).trans (tag_z ⟨s,i⟩).symm
  · intro e; exact (hidden_of e).symm.trans (hzHidden e)
  · intro e h
    have hl : hiddenLayout band (edgeEncode tag e) = none := by
      cases he : hiddenLayout band (edgeEncode tag e) with
      | none => rfl
      | some u => cases u; exact (h ((hidden_of e).mp ((hidden_encoded tags bands k₀ e).mp he))).elim
    rw [colour_join,← colour_split tag w e]
    exact hfor.1 _ hl
  · intro e he
    rw [colour_join,← colour_split tag w e]
    exact hfor.2 _ () ((hidden_encoded tags bands k₀ e).mpr ((hidden_of e).mpr he))
  · intro e he c hc hi
    rw [colour_join] at hi ⊢
    exact hnew _ () ((hidden_encoded tags bands k₀ e).mpr ((hzHidden e).mpr he)) c hc hi
  · intro i j hi hj hlt
    obtain ⟨b,hb⟩ := (tag_z i).mp hi
    obtain ⟨c,hc⟩ := (tag_z j).mp hj
    have hbc : band b < band c := by
      change bands k₀ b < bands k₀ c
      rw [htag k₀ i b hb,htag k₀ j c hc]
      exact hlt
    rw [(dom i.1 i.2 b hb).2,(dom j.1 j.2 c hc).2]
    exact hband b c hbc
  · rintro ⟨⟨s,x⟩,⟨t,x'⟩⟩ he
    obtain ⟨b,c,hb,hc,_,_⟩ := (hidden_of _).mpr he
    let u : Selected tags idx k₀ b s := ⟨x,hb⟩
    let u' : Selected tags idx k₀ c t := ⟨x',hc⟩
    change A.colour s t (z s (idx s x)) (z t (idx t x')) = _
    rw [show z s (idx s x) = y s (.inr ⟨b,selectedIndex tags idx k₀ b s u⟩) from
          join_block tag y b s (selectedIndex tags idx k₀ b s u),
        show z t (idx t x') = y t (.inr ⟨c,selectedIndex tags idx k₀ c t u'⟩) from
          join_block tag y c t (selectedIndex tags idx k₀ c t u')]
    exact hsel b c s t u u'

end NspFormalization.HierarchicalChartAlignment
