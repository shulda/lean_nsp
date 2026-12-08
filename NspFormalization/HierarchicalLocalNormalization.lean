import NspFormalization.SafeBandAPAssembly

namespace NspFormalization.HierarchicalLocalNormalization
open OrderPlacement OrderPlacement.LocalOrder SafeNativeRowCompiler
open SafeBandCharts SafeBandUniform SafeBandProfiles ExteriorProfiles
open ProfileNormalization SafeBandFamily SafeBandCorrespondence SafeBandProjectedAP
open SafeComponentIndependence TopSlice OrbitAvoidance CoordinateForest BinaryExtraction
open Cslib.Complexity

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {W : S → Type v} {Y T : Type v} {C : Chart A Y}
attribute [local instance] Atlas.order

section Local
variable {J : S → Type v} {g : Assignment J X} {Q : Type v} [LinearOrder Q]
variable (L : LocalOrder A g Q) (D : DomainReader L)
variable {n : Nat} (labels : Sigma W → Fin n)

/-- The selected chart's band comparisons, on the current actual diagram. -/
def EligibleAt (w : Assignment W X) : Prop :=
  ∀ i j : Sigma W, L.Domain i.1 (w i.1 i.2) → L.Domain j.1 (w j.1 j.2) →
    labels i < labels j → L.value i.1 (w i.1 i.2) < L.value j.1 (w j.1 j.2)

def HiddenAt (w : Assignment W X) (e : Edge W) : Prop :=
  L.Domain e.1.1 (w e.1.1 e.1.2) ∧ L.Domain e.2.1 (w e.2.1 e.2.2) ∧
  L.value e.1.1 (w e.1.1 e.1.2) ≠ L.value e.2.1 (w e.2.1 e.2.2) ∧ labels e.1 = labels e.2

/-- Certificate of one local repair, with no assertion about domains of
    other levels. The exterior variables are still actual points. -/
structure LocalResult (w z : Assignment W X) : Prop where
  fixed : ∀ s i, ¬ L.Domain s (w s i) → z s i = w s i
  domain : ∀ s i, L.Domain s (w s i) ↔ L.Domain s (z s i)
  hidden : ∀ e, HiddenAt L labels w e ↔ HiddenAt L labels z e
  visible : ∀ e, ¬ HiddenAt L labels w e → colour (A := A) z e = colour w e
  includes : ∀ e, HiddenAt L labels w e → (exteriorRule L D).Includes () (colour w e) (colour z e)
  maximal : ∀ e, HiddenAt L labels z e →
    TwoBlockRepair.BlockPair.Maximal (C := L) (R := exteriorRule L D) (level := ()) (colour z e)
  eligible : EligibleAt L labels z

variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q]
variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (normal : ∀ I : S → Type v, TriangleNormal A I)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include hom normal nonhard in
/-- Reclassify the current diagram at precisely one chart, then use the
    native normalization theorem. Domains elsewhere may overlap this one. -/
theorem normalize_local {ref : S} (G : Geometry L ref) (hJ : FiniteFamily J)
    (hW : FiniteFamily W) (w : Assignment W X) (hw : EligibleAt L labels w) :
    ∃ z, LocalResult L D labels w z := by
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
  have hgood : SafeBandFamily.Good L' tags w := by
    intro k
    refine ⟨(hbg k).1,Subtype.val,?_,?_⟩
    · intro a b hab; exact hab
    · intro s i b hb
      exact classified L' w' k false ⟨s,i⟩ b hb
  have hsep : ∀ k l : K, k ≠ l → ∀ s x, (L' k).Domain s x → ¬ (L' l).Domain s x :=
    fun k l h => (h (Subsingleton.elim k l)).elim
  obtain ⟨z,hz,he,hm⟩ := SafeBandFamily.normalize_one L' D' tags bands hsep (fun _ => ref) (fun _ => G)
    normal hom nonhard (fun _ => hJ) hW (fun k b => represented_children L' w' k false b) w hgood k₀
  have tag_iff (f : Assignment W X) (hf : SafeBandFamily.Good L' tags f) (i : Sigma W) :
      L.Domain i.1 (f i.1 i.2) ↔ ∃ b, tags k₀ i = some b := by
    constructor
    · intro hd
      cases h : tags k₀ i with
      | none => exact ((hf k₀).1 i.1 i.2 h hd).elim
      | some b => exact ⟨b,rfl⟩
    · rintro ⟨b,hb⟩
      obtain ⟨val,_,hval⟩ := (hf k₀).2
      exact (hval i.1 i.2 b hb).1
  have hidden_iff (f : Assignment W X) (hf : SafeBandFamily.Good L' tags f) (e : Edge W) :
      SafeBandFamily.Hidden (tags k₀) (bands k₀) e ↔ HiddenAt L labels f e := by
    obtain ⟨val,hmono,hval⟩ := (hf k₀).2
    constructor
    · rintro ⟨b,c,hb,hc,hn,hs⟩
      obtain ⟨hx,ex⟩ := hval e.1.1 e.1.2 b hb
      obtain ⟨hy,ey⟩ := hval e.2.1 e.2.2 c hc
      exact ⟨hx,hy,fun h => hn (hmono.injective (ex.symm.trans (h.trans ey))),
        Fin.ext ((htag k₀ e.1 b hb).symm.trans (hs.trans (htag k₀ e.2 c hc)))⟩
    · rintro ⟨hx,hy,hn,hs⟩
      obtain ⟨b,hb⟩ := (tag_iff f hf e.1).mp hx
      obtain ⟨c,hc⟩ := (tag_iff f hf e.2).mp hy
      obtain ⟨_,ex⟩ := hval e.1.1 e.1.2 b hb
      obtain ⟨_,ey⟩ := hval e.2.1 e.2.2 c hc
      exact ⟨b,c,hb,hc,fun h => hn (ex.trans ((congrArg val h).trans ey.symm)),
        (htag k₀ e.1 b hb).trans ((congrArg Fin.val hs).trans (htag k₀ e.2 c hc).symm)⟩
  refine ⟨z,⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro s i h
    apply he.fixed
    cases ht : tags k₀ ⟨s,i⟩ with
    | none => rfl
    | some b => exact (h ((tag_iff w hgood ⟨s,i⟩).mpr ⟨b,ht⟩)).elim
  · intro s i
    exact (tag_iff w hgood ⟨s,i⟩).trans (tag_iff z hz ⟨s,i⟩).symm
  · intro e
    exact (hidden_iff w hgood e).symm.trans (hidden_iff z hz e)
  · intro e h
    exact he.visible e (fun h' => h ((hidden_iff w hgood e).mp h'))
  · intro e h
    exact he.hidden e ((hidden_iff w hgood e).mpr h)
  · intro e h
    exact hm e ((hidden_iff z hz e).mpr h)
  · intro i j hi hj hlt
    obtain ⟨b,hb⟩ := (tag_iff z hz i).mp hi
    obtain ⟨c,hc⟩ := (tag_iff z hz j).mp hj
    obtain ⟨val,hord,hval⟩ := (hz k₀).2
    have hb' := classified L' w' k₀ false i b hb
    have hc' := classified L' w' k₀ false j c hc
    have hbc : b < c := by
      change b.val < c.val
      rw [← hb'.2,← hc'.2]
      exact hw i j hb'.1 hc'.1 hlt
    rw [(hval i.1 i.2 b hb).2,(hval j.1 j.2 c hc).2]
    exact hord hbc

end Local

section Parent
variable (H : Atlas C T) (trans : Hom.Transitive C.action)
variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)

include trans in
/-- Strict colours and their exterior profiles have parent-independent
    readouts, without fixing the chart's orientation. -/
theorem strict_parent (t : T) (q r : Y) (s u : S) (c : A.Colour s u) :
    StrictPalette (H.chart t q) s u c ↔ StrictPalette (H.chart t r) s u c := by
  obtain ⟨a,ha⟩ := trans q r
  exact strictPalette_between _ _ a (H.motion t q r a ha) s u c

include trans hom in
theorem profile_parent (t : T) (q r : Y) {s u : S} {c : A.Colour s u}
    (hc : StrictPalette (H.chart t q) s u c) : H.profile (t,q) c = H.profile (t,r) c := by
  obtain ⟨a,ha⟩ := trans q r
  ext e
  exact profile_between _ _ _ _ a (H.motion t q r a ha) hom hc e

include trans hom in
theorem maximal_parent (t : T) (q r : Y) {s u : S} {c : A.Colour s u}
    (hc : StrictPalette (H.chart t q) s u c) :
    TwoBlockRepair.BlockPair.Maximal (C := H.chart t q)
      (R := exteriorRule (H.chart t q) (H.reader t q)) (level := ()) c ↔
    TwoBlockRepair.BlockPair.Maximal (C := H.chart t r)
      (R := exteriorRule (H.chart t r) (H.reader t r)) (level := ()) c := by
  obtain ⟨a,ha⟩ := trans q r
  exact maximal_between _ _ _ _ a (H.motion t q r a ha) hom hc

end Parent
end NspFormalization.HierarchicalLocalNormalization
