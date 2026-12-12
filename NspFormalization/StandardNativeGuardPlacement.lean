import NspFormalization.StandardNativeDisplayWindows
import NspFormalization.StandardProtectedLevelMotion
import NspFormalization.StandardNativeRowDisplayAlign

namespace NspFormalization.StandardNativeGuardPlacement
open BinaryExtraction Cslib.Complexity
open HierarchicalPlacementMotion HierarchicalLevelPlacement OrderPlacement OrderPlacement.LocalOrder
open SafeBandCorrespondence SafeComponentIndependence
open StandardNativeDisplayWindows

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

/-- Macro intervals force the two guard inequalities inside one prescribed
    window. In the forward terminal orientation the right endpoint must
    originally be after the split. In the reversed orientation the whole
    display fits between the terminals. -/
theorem guard_bounds {Q : Type v} [LinearOrder Q] (left right first second split : Q)
    (hlf : left < first) (hls : left < second) (hfr : first < right) (hsr : second < right)
    (hne : first ≠ second) :
    ∃ lo hi : Q → Q, (∀ a, left ≤ lo a ∧ lo a < hi a ∧ hi a ≤ right) ∧ Monotone hi ∧
      hi split ≤ first ∧ ∀ a, second < first ∨ split < a → second ≤ lo a := by
  classical
  rcases lt_or_gt_of_ne hne with h | h
  · let lo (a : Q) := if split < a then second else left
    let hi (a : Q) := if split < a then right else first
    refine ⟨lo,hi,?_,?_,?_,?_⟩
    · intro a
      by_cases ha : split < a
      · simp [lo,hi,ha,hls.le,hsr]
      · simp [lo,hi,ha,hlf,hfr.le]
    · intro a b hab
      by_cases ha : split < a
      · simp [hi,ha,ha.trans_le hab]
      · by_cases hb : split < b
        · simp [hi,ha,hb,hfr.le]
        · simp [hi,ha,hb]
    · simp [hi]
    · intro a ha
      simp [lo,ha.resolve_left (not_lt_of_ge h.le)]
  · exact ⟨fun _ => second,fun _ => first,fun _ => ⟨hls.le,h,hfr.le⟩,
      fun _ _ _ => le_rfl,le_rfl,fun _ _ => le_rfl⟩

section Chart
variable {J W E : S → Type v} {e : Assignment J X} {Q : Type v} [LinearOrder Q]
variable [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q] [Nonempty Q]
variable (L : LocalOrder A e Q) {ref : S} (G : Geometry L ref)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)

include G hom normal in
/-- Place one display over a prescribed exterior in macro intervals on its
    actual child values. A single ambient automorphism retains its entire diagram. -/
private theorem place_display (w : Assignment W X) (hW : FiniteFamily W)
    (base : Assignment E X) (hE : FiniteFamily E) (he : ∀ s i, ¬ L.Domain s (base s i))
    (lo hi : Q → Q)
    (hint : ∀ b : Block L w, lo b.val < hi b.val)
    (hmono : ∀ b c : Block L w, b.val < c.val → hi b.val ≤ hi c.val) :
    ∃ a : Relabelling A, (∀ s i, a.forward s (base s i) = base s i) ∧
      ∀ i : InChart L w,
        L.Domain i.val.1 (a.forward i.val.1 (w i.val.1 i.val.2)) ∧
        lo (group L w i).val < L.value i.val.1 (a.forward i.val.1 (w i.val.1 i.val.2)) ∧
        L.value i.val.1 (a.forward i.val.1 (w i.val.1 i.val.2)) < hi (group L w i).val := by
  classical
  let : Finite (Block L w) := finite_blocks L w hW
  let rep (b : Block L w) : InChart L w := b.property.choose
  have hrep (b : Block L w) :
      L.value (rep b).val.1 (w (rep b).val.1 (rep b).val.2) = b.val :=
    b.property.choose_spec
  let valid (a : Relabelling A) := (∀ s i, a.forward s (base s i) = base s i) ∧
    ∀ i : InChart L w, L.Domain i.val.1 (a.forward i.val.1 (w i.val.1 i.val.2))
  let pos (a : Relabelling A) (b : Block L w) :=
    L.value (rep b).val.1 (a.forward (rep b).val.1 (w (rep b).val.1 (rep b).val.2))
  have read_eq (a : Relabelling A) (ha : valid a) (i : InChart L w) :
      L.value i.val.1 (a.forward i.val.1 (w i.val.1 i.val.2)) = pos a (group L w i) := by
    let j := rep (group L w i)
    change L.value i.val.1 (a.forward _ _) = L.value j.val.1 (a.forward _ _)
    by_contra hne
    have hc := (L.different_iff (ha.2 i) (ha.2 j)).mpr hne
    rw [a.preserves] at hc
    exact ((L.different_iff i.property j.property).mp hc) ((hrep (group L w i)).symm)
  have distinct (a : Relabelling A) (ha : valid a) : Function.Injective (pos a) := by
    intro b c h
    apply Subtype.ext
    by_contra hn
    have hd := (L.different_iff (rep b).property (rep c).property).mpr
      (fun he' => hn ((hrep b).symm.trans (he'.trans (hrep c))))
    rw [← a.preserves] at hd
    exact ((L.different_iff (ha.2 (rep b)) (ha.2 (rep c))).mp hd) h
  let T : DisplayTest (Block L w) Q (Relabelling A) := {
    valid := valid
    pos := pos
    distinct := distinct
    place := by
      intro a ha low high hbound hsep
      obtain ⟨b,hb,hplaced⟩ := place_over_exterior L base hE G.link normal hom G.triangles
        G.colour G.forward G.menu G.dense (fun i : InChart L w => i.val.1)
        (fun i => a.forward i.val.1 (w i.val.1 i.val.2)) (group L w) (pos a) low high
        ha.2 (read_eq a ha) (distinct a ha)
        hbound hsep he
      refine ⟨a.thenMove b,⟨fun s i => ?_,fun i => (hplaced i).1⟩,?_⟩
      · change b.forward s (a.forward s (base s i)) = base s i
        rw [ha.1,hb]
      · intro d
        have hgroup : group L w (rep d) = d := Subtype.ext (hrep d)
        simpa [pos, Relabelling.thenMove, hgroup] using (hplaced (rep d)).2 }
  have hinit : T.valid (Relabelling.id A) := ⟨fun _ _ => rfl,fun i => i.property⟩
  obtain ⟨a,ha,hbounds⟩ := T.macro_place (Relabelling.id A) hinit (fun b => lo b.val)
    (fun b => hi b.val) hint (fun b c h => hmono b c (by simpa [T,pos,Relabelling.id,hrep] using h))
  refine ⟨a,ha.1,fun i => ⟨ha.2 i,?_⟩⟩
  rw [read_eq a ha i]
  exact hbounds (group L w i)

variable [Finite S]

include G hom normal in
/-- Each display can move inside its own prescribed macro intervals. The
    finite terminal family is left fixed. Exterior spokes to those terminals
    survive, and same-chart terminal spokes are free to change. -/
theorem place_chart (w : Assignment W X) (hW : FiniteFamily W)
    (base : Assignment E X) (hE : FiniteFamily E)
    {n : Nat} (label : Sigma W → Fin n) (lo hi : Fin n → Q → Q)
    (hint : ∀ i : InChart L w, lo (label i.val) (L.value i.val.1 (w i.val.1 i.val.2)) <
      hi (label i.val) (L.value i.val.1 (w i.val.1 i.val.2)))
    (hmono : ∀ i j : InChart L w, label i.val = label j.val →
      L.value i.val.1 (w i.val.1 i.val.2) < L.value j.val.1 (w j.val.1 j.val.2) →
      hi (label i.val) (L.value i.val.1 (w i.val.1 i.val.2)) ≤
        hi (label j.val) (L.value j.val.1 (w j.val.1 j.val.2))) :
    ∃ z, ChartMove L label w z ∧
      (∀ i : InChart L w,
        lo (label i.val) (L.value i.val.1 (w i.val.1 i.val.2)) < L.value i.val.1 (z i.val.1 i.val.2) ∧
        L.value i.val.1 (z i.val.1 i.val.2) < hi (label i.val) (L.value i.val.1 (w i.val.1 i.val.2))) ∧
      ∀ (i : Sigma W) (s : S) (j : E s),
        (¬ L.Domain i.1 (w i.1 i.2) ∨ ¬ L.Domain s (base s j)) →
        A.colour i.1 s (z i.1 i.2) (base s j) = A.colour i.1 s (w i.1 i.2) (base s j) := by
  classical
  let : Finite (Sigma W) := hW.to_finite
  let : Finite (Sigma E) := hE.to_finite
  let V (s : S) := {i : E s // ¬ L.Domain s (base s i)}
  let terminalExterior : Assignment V X := fun s i => base s i.val
  let exterior := frame L terminalExterior w
  have he (s : S) (i : Frame L w V s) : ¬ L.Domain s (exterior s i) := by
    cases i with
    | inl i => exact i.property
    | inr i => exact i.property
  have hV : FiniteFamily V := by
    let : Finite (Sigma V) := Finite.of_injective
      (fun i : Sigma V => (⟨i.1,i.2.val⟩ : Sigma E)) (by
        rintro ⟨s,i⟩ ⟨t,j⟩ e
        obtain ⟨rfl,h⟩ := Sigma.mk.inj_iff.mp e
        exact congrArg (Sigma.mk s) (Subtype.ext (eq_of_heq h)))
    exact FiniteFamily.of_finite
  have hf := finite_frame L w hV hW
  let U (k : Fin n) (s : S) := {i : W s // label ⟨s,i⟩ = k}
  let ws (k : Fin n) : Assignment (U k) X := fun s i => w s i.val
  have hU (k : Fin n) : FiniteFamily (U k) := by
    let : Finite (Sigma (U k)) := Finite.of_injective
      (fun i : Sigma (U k) => (⟨i.1,i.2.val⟩ : Sigma W)) (by
        rintro ⟨s,i⟩ ⟨t,j⟩ e
        obtain ⟨rfl,h⟩ := Sigma.mk.inj_iff.mp e
        exact congrArg (Sigma.mk s) (Subtype.ext (eq_of_heq h)))
    exact FiniteFamily.of_finite
  let full (k : Fin n) (i : InChart L (ws k)) : InChart L w := ⟨⟨i.val.1,i.val.2.val⟩,i.property⟩
  have hl (k : Fin n) (i : InChart L (ws k)) : label (full k i).val = k := i.val.2.property
  have hv (k : Fin n) (i : InChart L (ws k)) :
      L.value (full k i).val.1 (w (full k i).val.1 (full k i).val.2) =
        L.value i.val.1 (ws k i.val.1 i.val.2) := rfl
  have target (k : Fin n) (b : Block L (ws k)) : lo k b.val < hi k b.val := by
    obtain ⟨i,hbi⟩ := b.property
    simpa only [hl,hv,hbi] using hint (full k i)
  have monotone (k : Fin n) (b c : Block L (ws k)) (h : b.val < c.val) : hi k b.val ≤ hi k c.val := by
    obtain ⟨i,hi'⟩ := b.property
    obtain ⟨j,hj'⟩ := c.property
    have hij : L.value (full k i).val.1 (w (full k i).val.1 (full k i).val.2) <
        L.value (full k j).val.1 (w (full k j).val.1 (full k j).val.2) := by rwa [hv,hv,hi',hj']
    simpa only [hl,hv,hi',hj'] using hmono (full k i) (full k j) ((hl k i).trans (hl k j).symm) hij
  choose a hfix hpos using fun k =>
    place_display L G hom normal (ws k) (hU k) exterior hf he (lo k) (hi k) (target k) (monotone k)
  let z : Assignment W X := fun s i => (a (label ⟨s,i⟩)).forward s (w s i)
  have old_fixed (k : Fin n) (s : S) (i : W s) (hi : ¬ L.Domain s (w s i)) :
      (a k).forward s (w s i) = w s i := hfix k s (Sum.inr ⟨i,hi⟩)
  have new_domain (s : S) (i : W s) (hi : L.Domain s (w s i)) : L.Domain s (z s i) :=
    (hpos (label ⟨s,i⟩) ⟨⟨s,⟨i,rfl⟩⟩,hi⟩).1
  refine ⟨z,⟨?_,fun s i hi => old_fixed _ s i hi,?_⟩,?_,?_⟩
  · intro s i
    exact ⟨new_domain s i,fun hz => by
      by_contra hn
      exact hn ((old_fixed (label ⟨s,i⟩) s i hn) ▸ hz)⟩
  · intro i j hh
    change A.colour i.1 j.1 ((a (label i)).forward i.1 (w i.1 i.2))
      ((a (label j)).forward j.1 (w j.1 j.2)) = _
    rcases hh with hh | hi' | hj'
    · rw [hh]
      exact (a (label j)).preserves _ _ _ _
    · rw [old_fixed (label i) i.1 i.2 hi']
      simpa only [old_fixed (label j) i.1 i.2 hi'] using (a (label j)).preserves _ _ (w i.1 i.2) (w j.1 j.2)
    · rw [old_fixed (label j) j.1 j.2 hj']
      simpa only [old_fixed (label i) j.1 j.2 hj'] using (a (label i)).preserves _ _ (w i.1 i.2) (w j.1 j.2)
  · intro i
    exact (hpos (label i.val) ⟨⟨i.val.1,⟨i.val.2,rfl⟩⟩,i.property⟩).2
  · intro i s j h
    change A.colour i.1 s ((a (label i)).forward i.1 (w i.1 i.2)) (base s j) = _
    rcases h with h | h
    · rw [old_fixed (label i) i.1 i.2 h]
    · have hfixed : (a (label i)).forward s (base s j) = base s j :=
        hfix (label i) s (Sum.inl ⟨j,h⟩)
      simpa only [hfixed] using (a (label i)).preserves _ _ (w i.1 i.2) (base s j)

end Chart

section Native
open HierarchicalProjectionReadout StandardHierarchyPrefix
open StandardNativeRowReadout StandardNativeRowDisplayAlign
open StandardProtectedLevelMotion
attribute [local instance] Atlas.order

variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable {W E : S → Type v} {m : Nat} (label : Sigma W → Fin m)
variable (base : Assignment E X)

abbrev Keys := Component H p × Parent H p
local notation "B" => orderedAtlas H p

variable (lo hi : ∀ (t : Component H p) (q : Parent H p), Fin m → (orderedAtlas H p).Value t q → (orderedAtlas H p).Value t q)

/-- Macro intervals need monotone upper endpoints only inside each display. -/
def BoundsFit (w : Assignment W X) (k : Keys H p) : Prop :=
  let L := (B).chart k.1 k.2
  (∀ i : InChart L w, lo k.1 k.2 (label i.val) (L.value i.val.1 (w i.val.1 i.val.2)) <
    hi k.1 k.2 (label i.val) (L.value i.val.1 (w i.val.1 i.val.2))) ∧
  ∀ i j : InChart L w, label i.val = label j.val →
    L.value i.val.1 (w i.val.1 i.val.2) < L.value j.val.1 (w j.val.1 j.val.2) →
    hi k.1 k.2 (label i.val) (L.value i.val.1 (w i.val.1 i.val.2)) ≤
      hi k.1 k.2 (label j.val) (L.value j.val.1 (w j.val.1 j.val.2))

/-- The selected bounds are evaluated at the reads of the original lift. -/
def InBounds (w z : Assignment W X) (k : Keys H p) : Prop :=
  let L := (B).chart k.1 k.2
  ∀ i : InChart L w,
    lo k.1 k.2 (label i.val) (L.value i.val.1 (w i.val.1 i.val.2)) < L.value i.val.1 (z i.val.1 i.val.2) ∧
    L.value i.val.1 (z i.val.1 i.val.2) < hi k.1 k.2 (label i.val) (L.value i.val.1 (w i.val.1 i.val.2))

/-- A terminal outside the actual chart of a moved variable keeps its
    exact spoke to that variable. -/
def TerminalSpokes (w z : Assignment W X) : Prop :=
  ∀ (i : Sigma W) (s : S) (j : E s),
    (¬ ∃ t q, ((B).chart t q).Domain i.1 (w i.1 i.2) ∧ ((B).chart t q).Domain s (base s j)) →
    A.colour i.1 s (z i.1 i.2) (base s j) = A.colour i.1 s (w i.1 i.2) (base s j)

private theorem place_keys (hW : FiniteFamily W) (hE : FiniteFamily E) (ks : List (Keys H p))
    (hnd : ks.Nodup) (w : Assignment W X)
    (hfit : ∀ k ∈ ks, BoundsFit H p label lo hi w k) :
    ∃ z, LevelMove B label w z ∧ TerminalSpokes H p base w z ∧
      (∀ k ∈ ks, InBounds H p label lo hi w z k) ∧
      ∀ k ∉ ks, ∀ i : InChart ((B).chart k.1 k.2) w, z i.val.1 i.val.2 = w i.val.1 i.val.2 := by
  induction ks generalizing w with
  | nil => exact ⟨w,level_refl B label w,fun _ _ _ _ => rfl,by simp,fun _ _ _ => rfl⟩
  | cons k ks ih =>
    obtain ⟨hnot,hn⟩ := List.nodup_cons.mp hnd
    obtain ⟨z,hz,hsp,hwin,hout⟩ := ih hn w (fun j hj => hfit j (List.mem_cons_of_mem k hj))
    let L := (B).chart k.1 k.2
    let D := chartData H p k.1 k.2
    let _ := D.dense
    let _ := D.noMin
    let _ := D.noMax
    let _ := D.nonempty
    have old_dom (i : InChart L z) : L.Domain i.val.1 (w i.val.1 i.val.2) :=
      (hz.domain k.1 k.2 _ _).mpr i.property
    have same (i : InChart L z) : z i.val.1 i.val.2 = w i.val.1 i.val.2 :=
      hout k hnot ⟨i.val,old_dom i⟩
    have hfitk := hfit k List.mem_cons_self
    obtain ⟨u,hu,hbounds,hterm⟩ := place_chart L D.geo hom normal z hW base hE label
      (lo k.1 k.2) (hi k.1 k.2) (by
        intro i
        rw [same i]
        exact hfitk.1 ⟨i.val,old_dom i⟩)
      (by
        intro i j he hlt
        rw [same i,same j] at hlt ⊢
        exact hfitk.2 ⟨i.val,old_dom i⟩ ⟨j.val,old_dom j⟩ he hlt)
    have hm := level_of_chart B label k.1 k.2 hu
    have later (j : Keys H p) (hjk : j ≠ k)
        (i : InChart ((B).chart j.1 j.2) w) : u i.val.1 i.val.2 = z i.val.1 i.val.2 :=
      chart_other_fixed B label (Ne.symm hjk) hu i.val.1 i.val.2
        ((hm.domain j.1 j.2 _ _).mp ((hz.domain j.1 j.2 _ _).mp i.property))
    refine ⟨u,level_trans B label hz hm,?_,?_,?_⟩
    · intro i s j hn
      have hh : ¬ L.Domain i.1 (z i.1 i.2) ∨ ¬ L.Domain s (base s j) := by
        by_cases hx : L.Domain i.1 (z i.1 i.2)
        · exact Or.inr (fun hy => hn ⟨k.1,k.2,(hz.domain k.1 k.2 _ _).mpr hx,hy⟩)
        · exact Or.inl hx
      exact (hterm i s j hh).trans (hsp i s j hn)
    · intro j hj i
      by_cases hjk : j = k
      · subst j
        let i' : InChart L z := ⟨i.val,(hz.domain k.1 k.2 _ _).mp i.property⟩
        have h := hbounds i'
        rw [same i'] at h
        exact h
      · rw [later j hjk i]
        exact hwin j ((List.mem_cons.mp hj).resolve_left hjk) i
    · intro j hj i
      have hjk : j ≠ k := fun he => hj (he ▸ List.mem_cons_self)
      have hjs : j ∉ ks := fun hj' => hj (List.mem_cons_of_mem k hj')
      exact (later j hjk i).trans (hout j hjs i)

/-- Place the prescribed charts of a native level in their actual windows.
    The original prefix masks and all actual parent readings survive. -/
theorem native_place (hW : FiniteFamily W) (hE : FiniteFamily E)
    (ks : List (Keys H p)) (hnd : ks.Nodup) (w : Assignment W X)
    (hfit : ∀ k ∈ ks, BoundsFit H p label lo hi w k)
    {d : Nat} (ls : Fin d → Level (A := A)) (hb : ∀ i, Before (ls i) p) :
    ∃ z, LevelMove B label w z ∧ TerminalSpokes H p base w z ∧
      (∀ k ∈ ks, InBounds H p label lo hi w z k) ∧
      (∀ k ∉ ks, ∀ i : InChart ((B).chart k.1 k.2) w, z i.val.1 i.val.2 = w i.val.1 i.val.2) ∧
      (∀ s i, Within H p (w s i) (z s i)) ∧
      ∀ (i j : Sigma W) (pat : StandardIndexEncoding.Pattern d),
        mask H ls i.1 j.1 pat (A.colour i.1 j.1 (w i.1 i.2) (w j.1 j.2)) ↔
          mask H ls i.1 j.1 pat (A.colour i.1 j.1 (z i.1 i.2) (z j.1 j.2)) := by
  obtain ⟨z,hm,ht,hbds,hu⟩ := place_keys H p label base lo hi hW hE ks hnd w hfit
  have move (s : S) (i : W s) : Within H p (w s i) (z s i) := by
    cases he : (levelChart H p).value s (w s i) with
    | none => exact Or.inl (hm.absent s i he).symm
    | some q => exact Or.inr ⟨q,he,(hm.parent s i).trans he⟩
  exact ⟨z,hm,ht,hbds,hu,move,fun i j pat => earlier_mask H ls hb pat (move i.1 i.2) (move j.1 j.2)⟩

/-- Successively disjoint prescribed windows give the native order of the
    displays inside a common actual chart. -/
theorem windows_of_bounds {w z : Assignment W X} (k : Keys H p)
    (hm : LevelMove B label w z) (h : InBounds H p label lo hi w z k)
    (hsep : ∀ i j : InChart ((B).chart k.1 k.2) w, label i.val < label j.val →
      hi k.1 k.2 (label i.val) (((B).chart k.1 k.2).value i.val.1 (w i.val.1 i.val.2)) ≤
      lo k.1 k.2 (label j.val) (((B).chart k.1 k.2).value j.val.1 (w j.val.1 j.val.2))) :
    Windows ((B).chart k.1 k.2) label z := by
  intro i j hi' hj' hij
  let i' : InChart ((B).chart k.1 k.2) w := ⟨i,(hm.domain k.1 k.2 _ _).mpr hi'⟩
  let j' : InChart ((B).chart k.1 k.2) w := ⟨j,(hm.domain k.1 k.2 _ _).mpr hj'⟩
  exact ((h i').2.trans_le (hsep i' j' hij)).trans (h j').1

end Native

end NspFormalization.StandardNativeGuardPlacement
