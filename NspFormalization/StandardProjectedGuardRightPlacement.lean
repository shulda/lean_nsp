import NspFormalization.StandardProjectedGuardOrder

namespace NspFormalization.StandardProjectedGuardRightPlacement

open ActualCutForest AgeExtensionSchedule HierarchicalProjectionReadout SafeBandCorrespondence
open StandardHierarchyPrefix StandardNativeRowReadout StandardNativeRowDisplayAlign
open HierarchicalCopiedAge HierarchicalRankCoverage ProjectedOwnerReadout PrefixParentOrbitalReturn PrefixProjectedAge
open StandardProjectedGuardMotion StandardProjectedGuardCorners StandardProjectedGuardOrder
open StandardNativeGuardPlacement HierarchicalPlacementMotion OrderPlacement Cslib.Complexity
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels Lift Grouped groupAssign)

attribute [local instance] Atlas.order

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}

variable (idx : CutIndex.Kind A)
variable {n : Nat} (ls : Fin n → Level (A := A))
variable (hb : ∀ i, Before (ls i) (some idx))
variable {bands : (restrict (allHierarchy hom normal nonhard) (fun q => ∃ i, ls i = q)).Rank → Nat}
  (P : Scheme S bands)
variable (M : Model.{0,v,0} (copyLanguage P A))
  (ha : ExactAge (restrict (allHierarchy hom normal nonhard) (fun q => ∃ i, ls i = q)) P M)
variable (k : Component (allHierarchy hom normal nonhard) (some idx)) (c : Copy P)
variable (hc : Nonempty (SafeParentChart.ParentMap ((allHierarchy hom normal nonhard).rep idx).invariant c.1))

local notation "H" => allHierarchy hom normal nonhard
local notation "p" => (some idx : Level (A := A))
local notation "d" => Hierarchy.rep H idx
local notation "R" => restrict H (fun q => ∃ i, ls i = q)
local notation "B" => orderedAtlas H p
local notation "D" => parentOrder idx ls hb P M ha k c hc

/-- Choose both endpoints of the next right terminal above every fixed
    terminal in its actual chart. The projected parent and comparison bit
    are prescribed, including when some fixed points use another copy. -/
theorem reference_pair_after
    (homM : ∀ F : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette F)
    (cs : c.1 = StandardNativeDisplayUniformOrientation.refSort H p k)
    (L : List (Sigma M.Point)) (q : ParentImage (fun q => ∃ i, ls i = q) P M ha d c hc) (bit : Bool) :
    ∃ a : (D).Pair, (D).terminals.parent a = q ∧ (D).terminals.bit a = bit ∧
      ∀ u ∈ L, ∀ x : M.Point c, (x = a.1.1 ∨ x = a.1.2) →
        Together H p ls P M k u ⟨c,x⟩ → Less H p ls P M k u ⟨c,x⟩ := by
  classical
  obtain ⟨seed,hseed,hbit⟩ := reference_pair idx ls hb P M ha k c hc homM cs q true
  let x := seed.1.1
  let y := seed.1.2
  have hxy : Less H p ls P M k ⟨c,x⟩ ⟨c,y⟩ := ((D).bit_true seed).mp hbit
  let F := Frame R P M L
  let E (e : Copy P) := F e ⊕ RefSlot.{0,v} c e
  let W := BooleanCode.Copies (RefSlot.{0,v} c) 2
  let term : Assignment E M.Point := fun e => Sum.elim Subtype.val (unaryAssignment x e)
  let pair : Assignment W M.Point := fun e i => unaryAssignment (if i.1 = 0 then x else y) e i.2
  let joint : Assignment (fun e => E e ⊕ W e) M.Point := fun e => Sum.elim (term e) (pair e)
  have hE : FiniteFamily E := (frame_finite R P M L).sum (refSlot_finite c)
  have hW : FiniteFamily W := BooleanCode.copies_finite (refSlot_finite c) 2
  obtain ⟨f,hv,hm,hf⟩ := lift_assignment R P M ha (hE.sum hW) joint
  let pin : E c := .inr ⟨⟨rfl⟩⟩
  let slot (i : Fin 2) : W c := (i,⟨⟨rfl⟩⟩)
  have hp0 : joint c (.inr (slot 0)) = x := rfl
  have hp1 : joint c (.inr (slot 1)) = y := rfl
  have hcxy : pairProject R (copyLabels P c) (copyLabels P c) (f c (.inr (slot 0))) (f c (.inr (slot 1))) =
      M.colour c c x y := by simpa only [hp0,hp1] using hf c c (.inr (slot 0)) (.inr (slot 1))
  have hpin : SameParent (levelChart H p) (f c (.inr (slot 0))) (f c (.inl pin)) := by
    have he := hf c c (.inr (slot 0)) (.inl pin)
    change pairProject R (copyLabels P c) (copyLabels P c) _ _ = M.colour c c x x at he
    apply (read_iff R P M d («p» := ⟨c,x⟩) (q := ⟨c,x⟩) he).mp
    exact (owner_eq R P M ha d ⟨⟨c,x⟩,hc⟩ ⟨⟨c,x⟩,hc⟩).mp rfl
  obtain ⟨r,hx,hy,hlt⟩ := (oriented_iff H p k _ _).mpr
    ((less_lift_iff H p ls P M hb k (u := ⟨c,x⟩) (v := ⟨c,y⟩) hcxy).mp hxy)
  let key : Keys H p := (k,r)
  let : LinearOrder ((B).Value k r) := (B).order k r
  let C := (B).chart k r
  let chart := chartData H p k r
  let : NoMinOrder ((B).Value k r) := chart.noMin
  let : NoMaxOrder ((B).Value k r) := chart.noMax
  let : Nonempty ((B).Value k r) := chart.nonempty
  let read (u : Sigma E) := C.value u.1.1 (f u.1 (.inl u.2))
  have hlisted := hE
  obtain ⟨slots,hslots⟩ := hlisted
  obtain ⟨_,top,_,hmax⟩ := SafeBandIntervals.envelope_list (slots.map read)
  obtain ⟨hi,hhi⟩ := exists_gt top
  let label (_ : Sigma (Grouped P W)) : Fin 1 := 0
  let low (j : Component H p) (r' : Parent H p) (_ : Fin 1) (z : (B).Value j r') : (B).Value j r' :=
    if h : (j,r') = key then cast (congrArg (fun w : Keys H p => (B).Value w.1 w.2) h.symm) top else z
  let high (j : Component H p) (r' : Parent H p) (_ : Fin 1) (z : (B).Value j r') : (B).Value j r' :=
    if h : (j,r') = key then cast (congrArg (fun w : Keys H p => (B).Value w.1 w.2) h.symm) hi else z
  have hLow (a : Fin 1) (z : (B).Value k r) : low k r a z = top := by simp [low,key]
  have hHigh (a : Fin 1) (z : (B).Value k r) : high k r a z = hi := by simp [high,key]
  let w := witnessAssignment H ls P f
  have hFit : ∀ j ∈ [key], BoundsFit H p label low high w j := by
    intro j hj
    rw [List.mem_singleton.mp hj]
    constructor
    · intro u
      simp only [key,hLow,hHigh]
      exact hhi
    · intro u v' _ _
      simp only [key,hHigh,le_refl]
  obtain ⟨z,hz,_,hw,_,_,g,hg,hread⟩ := place_in_projection H p ls P M label low high ha homM hE hW hb
    [key] (by simp) f hv hm term (fun e e' i j => hf e e' (.inl i) (.inl j)) hFit
  let i (j : Fin 2) : Grouped P W c.1 := ⟨c.2,slot j⟩
  let new (j : Fin 2) := g c (.inr (slot j))
  have hDom (j : Fin 2) : C.Domain c.1 (w c.1 (i j)) := by
    have he : j = 0 ∨ j = 1 := by omega
    rcases he with rfl | rfl
    · exact hx
    · exact hy
  have hMove (j : Fin 2) : C.Domain c.1 (z c.1 (i j)) :=
    (hz.domain k r c.1 (i j)).mp (hDom j)
  have hAbove (j : Fin 2) : top < C.value c.1 (z c.1 (i j)) := by
    have h := (hw key List.mem_cons_self ⟨⟨c.1,i j⟩,hDom j⟩).1
    simpa only [key,hLow] using h
  have hcol := hz.colour ⟨c.1,i 0⟩ ⟨c.1,i 1⟩ (Or.inl rfl)
  have hNewLess : (D).Less (new 0) (new 1) := by
    have hn := (oriented_iff H p k _ _).mp ⟨r,hx,hy,hlt⟩
    exact ⟨z c.1 (i 0),z c.1 (i 1),(hread c c (.inr (slot 0)) (.inr (slot 1))).symm,
      ((H).oriented_fine hcol).mpr hn⟩
  have hParent : (D).parent (new 0) = q := by
    have he := (hread c c (.inr (slot 0)) (.inl pin)).symm
    rw [hg c pin] at he
    have hNative : SameParent (levelChart H p) (z c.1 (i 0)) (f c (.inl pin)) := by
      obtain ⟨r',hr',hp'⟩ := hpin
      exact ⟨r', (hz.parent c.1 (i 0)).trans hr',hp'⟩
    have hRead := (read_iff R P M d («p» := ⟨c,new 0⟩) (q := ⟨c,x⟩) he).mpr hNative
    exact (Subtype.ext ((owner_eq R P M ha d ⟨⟨c,new 0⟩,hc⟩ ⟨⟨c,x⟩,hc⟩).mpr hRead)).trans hseed
  have hFixed (u : Sigma M.Point) (hu : u ∈ L) (j : Fin 2)
      (ht : Together H p ls P M k u ⟨c,new j⟩) : Less H p ls P M k u ⟨c,new j⟩ := by
    let a : E u.1 := .inl ⟨u.2,hu⟩
    have he := (hread u.1 c (.inl a) (.inr (slot j))).symm
    rw [hg u.1 a] at he
    have hh := (together_lift_iff H p ls P M hb k (u := u) (v := ⟨c,new j⟩) he).mp ht
    obtain ⟨r',hA,hJ⟩ := (together_iff H p k _ _).mpr hh
    have hr := ((B).same_chart hJ (hMove j)).2
    subst r'
    have hn := ((hmax _ (List.mem_map.mpr ⟨⟨u.1,a⟩,hslots _,rfl⟩)).2).trans (hAbove j)
    exact ⟨f u.1 (.inl a),z c.1 (i j),he,(oriented_iff H p k _ _).mp ⟨r,hA,hMove j,hn⟩⟩
  let a : (D).Pair := ⟨(new 0,new 1),Or.inl hNewLess⟩
  have hb' := ((D).bit_true a).mpr hNewLess
  cases bit
  · refine ⟨(D).terminals.swap a,((D).terminals.swap_parent a).trans hParent,
      ((D).terminals.swap_bit a).trans (congrArg Bool.not hb'),?_⟩
    rintro u hu t (rfl | rfl) ht
    · exact hFixed u hu 1 ht
    · exact hFixed u hu 0 ht
  · refine ⟨a,hParent,hb',?_⟩
    rintro u hu t (rfl | rfl) ht
    · exact hFixed u hu 0 ht
    · exact hFixed u hu 1 ht

end NspFormalization.StandardProjectedGuardRightPlacement
