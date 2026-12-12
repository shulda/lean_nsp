import NspFormalization.StandardNativeRowSignTriangles
import NspFormalization.StandardNativeRowOrderPlacement

namespace NspFormalization.StandardNativeRowSignWindow
open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardNativeRowReadout StandardNativeRowSemantics StandardNativeRowCompleteness
open StandardNativeRowFamily StandardNativeRowAtlas StandardNativeRowOrderPlacement
open StandardNativeRowDisplayAlign StandardNativeRowSignTriangles
open StandardNativeRowMultiWitness StandardNativeRowSectionDichotomy
open StandardNativeStarRowCompleteness (SpokeLists)
open StandardParentQueries (Values Holds All)
open StandardIndexedCertificate (varOf var_finite left_mem right_mem)
open StandardRowStateSize (ChildState)
open StandardProtectedLevelMotion (WithinValues config)
open StandardWindowAudit (Protected ProtectedRel)
open HierarchicalProjectionReadout SafeBandCorrespondence SafeBandProjectedAP
open BinaryExtraction Cslib.Complexity
open OrderPlacement OrderPlacement.LocalOrder
open Cslib.Logic.PL hiding occurrences
attribute [local instance] Atlas.order

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Labels
variable (I : Packet A)

def displayLabel := rankLabel I (fun _ _ => 0)

theorem displayLabel_eq (i j : Sigma (RowVar I)) :
    displayLabel I i = displayLabel I j ↔ display (tag I i).2 = display (tag I j).2 := by
  simp [displayLabel,rankLabel_eq]

theorem displayLabel_lt (i j : Sigma (RowVar I))
    (h : display (tag I i).2 < display (tag I j).2) : displayLabel I i < displayLabel I j := by
  change index baseRow (rankTags I (fun _ _ => 0)) _ < index baseRow (rankTags I (fun _ _ => 0)) _
  apply index_lt baseRow _ _ _ i.1 (rank_mem I _ i)
  exact (keyLT_iff _ _).mpr (Or.inl h)

end Labels

section Native
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable {n : Nat} (ls : Fin n → Level (A := A)) (I : Packet A)

theorem ordered_domain (k : Component H p) (q : Parent H p) (s : S) (x : X s) :
    ((orderedAtlas H p).chart k q).Domain s x ↔ ((levelAtlas H p).chart k q).Domain s x := by
  cases p with
  | none => exact coherent_domain H.rootAtlas H.rootBase (SafeBandGeometry.root_trans A) k q s x
  | some p => exact coherent_domain (H.properAtlas p) (H.properBase p) (SafeBandGeometry.parentTrans (H.rep p) hom) k q s x

/-- Coarsening the placement labels to entire displays keeps all the
    within-child edges needed by the base compiler. -/
theorem row_move_of_windows {w z : Assignment (RowVar I) X}
    (hm : StandardNativeDisplayWindows.LevelMove (levelAtlas H p) (displayLabel I) w z) :
    RowMove (levelAtlas H p) (label I baseRow) (centreLabel I baseRow) (testedLabel I baseRow) w z := by
  have same (i j : Sigma (RowVar I)) (he : label I baseRow i = label I baseRow j) :
      displayLabel I i = displayLabel I j :=
    (displayLabel_eq I i j).mpr ((label_eq I baseRow i j).mp he).1
  have noCentre (i : Sigma (RowVar I)) (hi : centreLabel I baseRow = some (label I baseRow i)) : False := by
    have h := (centre_label_iff I baseRow i).mp hi
    simp [centre,inDisplay,baseRow] at h
  refine ⟨⟨hm.domain,hm.parent,hm.absent,fun i j he => hm.colour i j (he.imp (same i j) id)⟩,?_,?_⟩
  · intro i hi; exact (noCentre i hi).elim
  · intro i j he
    rcases he with he | ⟨hi,_⟩ | ⟨hj,_⟩
    · exact hm.colour i j (Or.inl (same i j he))
    · exact (noCentre i hi).elim
    · exact (noCentre j hj).elim

variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
variable (P : Packet A) (hv : valid (n+1) (P.1 ++ P.2) = true)
variable (done : List (Level (A := A))) (hb : ∀ r ∈ done, Before r p) (hprefix : ∀ i, ls i ∈ done)
variable (extra : Input A)
variable (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)
variable (hP : Protected (done.map (config H)) P)
variable (hpE : ∀ b ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) b)

include hv hb hprefix hs hP hpE in
/-- Moving whole displays in their charts retains base feasibility and
    their internal fine diagrams, including under prescribed bounds. -/
theorem base_of_window_motion (g : Values X) (hg : Base H p ls I g)
    (z : Assignment (RowVar I) X)
    (hm : StandardNativeDisplayWindows.LevelMove (levelAtlas H p) (displayLabel I) (values I g) z) :
    let h := reassemble I g z
    Base H p ls I h ∧
      ∀ a ∈ occurrences I, ∀ b ∈ occurrences I, display a.2 = display b.2 →
        A.colour a.1 b.1 (h a.1 a.2) (h b.1 b.2) = A.colour a.1 b.1 (g a.1 a.2) (g b.1 b.2) := by
  dsimp only
  let h := reassemble I g z
  have hon (a : Tag S) (ha : a ∈ occurrences I) : h a.1 a.2 = z a.1 (varOf (I.1 ++ I.2) a.1 a.2 ha) :=
    reassemble_on I g z a.1 (varOf _ a.1 a.2 ha)
  have he (a : Tag S) (ha : a ∈ occurrences I) (b : Tag S) (hb : b ∈ occurrences I)
      (hd : display a.2 = display b.2) :
      A.colour a.1 b.1 (h a.1 a.2) (h b.1 b.2) = A.colour a.1 b.1 (g a.1 a.2) (g b.1 b.2) := by
    rw [hon a ha,hon b hb]
    let i : Sigma (RowVar I) := ⟨a.1,varOf _ a.1 a.2 ha⟩
    let j : Sigma (RowVar I) := ⟨b.1,varOf _ b.1 b.2 hb⟩
    exact hm.colour i j (Or.inl ((displayLabel_eq I i j).mpr hd))
  have hmove := row_move_of_windows H p I hm
  have hwithin := within_reassemble H p I baseRow hmove
  refine ⟨⟨?_,(oldMask_kept H p I ls (fun i => hb _ (hprefix i)) hwithin).mp hg.2.1,
    lists_kept H p I baseRow P hv done hb extra hs hP hpE hmove hg.2.2⟩,he⟩
  · intro k a ha b hbm hd hch hstrict
    exact hg.1 k a ha b hbm hd hch ((H.strict_fine (he a ha b hbm hd)).mp hstrict)

include hv hb hprefix hs hP hpE in
/-- Move a base witness into disjoint windows, retaining its entire fine
    diagram inside each display and the actual domains of all charts. -/
theorem place_base_windows (g : Values X) (hg : Base H p ls I g) :
    ∃ h : Values X, Base H p ls I h ∧
      (∀ a ∈ occurrences I, ∀ b ∈ occurrences I, display a.2 = display b.2 →
        A.colour a.1 b.1 (h a.1 a.2) (h b.1 b.2) = A.colour a.1 b.1 (g a.1 a.2) (g b.1 b.2)) ∧
      (∀ k q a, a ∈ occurrences I →
        (((orderedAtlas H p).chart k q).Domain a.1 (g a.1 a.2) ↔
         ((orderedAtlas H p).chart k q).Domain a.1 (h a.1 a.2))) ∧
      ∀ k q, StandardNativeDisplayWindows.Windows ((orderedAtlas H p).chart k q) (displayLabel I) (values I h) := by
  obtain ⟨z,hm,hw⟩ := StandardNativeDisplayWindows.native_place H (displayLabel I) p
    (var_finite (I.1 ++ I.2)) (values I g)
  let h := reassemble I g z
  have hon (a : Tag S) (ha : a ∈ occurrences I) : h a.1 a.2 = z a.1 (varOf (I.1 ++ I.2) a.1 a.2 ha) :=
    reassemble_on I g z a.1 (varOf _ a.1 a.2 ha)
  obtain ⟨hb',he⟩ := base_of_window_motion H p ls I P hv done hb hprefix extra hs hP hpE g hg z hm
  refine ⟨h,hb',he,?_,?_⟩
  · intro k q a ha
    rw [ordered_domain H p,ordered_domain H p,hon a ha]
    exact hm.domain k q a.1 (varOf _ a.1 a.2 ha)
  · intro k q i j hi hj hij
    have hvz : values I h = z := reassemble_values I g z
    rw [hvz] at hi hj ⊢
    have ht := (together_iff H p k _ _).mp ⟨q,hi,hj⟩
    exact ((chart_oriented_iff H p hi hj).mp (hw k i j ht hij)).2

end Native

section Lists
variable (I : Packet A) (d c y : Nat) (g z : Values X)

/-- Source spokes survive any exact retention on their literal endpoints. -/
theorem spokes_of_pairs
    (hkeep : ∀ a ∈ occurrences I, ∀ b ∈ occurrences I,
      selected (d,c,true,[y]) a.2 b.2 = true →
        A.colour a.1 b.1 (z a.1 a.2) (z b.1 b.2) = A.colour a.1 b.1 (g a.1 a.2) (g b.1 b.2))
    (hg : SpokeLists I d c y g) : SpokeLists I d c y z := by
  intro e hm hsel
  have hh := hg e hm hsel
  rcases e with ⟨rel,names⟩
  cases rel with
  | inl s =>
    rcases names with _ | ⟨i,_ | ⟨j,js⟩⟩ <;> simp [Holds] at hh ⊢
  | inr rel =>
    obtain ⟨s,t,L⟩ := rel
    rcases names with _ | ⟨i,_ | ⟨j,_ | ⟨x,xs⟩⟩⟩
    · simp [Holds] at hh
    · simp [Holds] at hh
    · have he := hkeep (s,i) (left_mem (List.mem_append_left I.2 hm))
        (t,j) (right_mem (List.mem_append_left I.2 hm)) hsel
      change L (A.colour s t (z s i) (z t j)) = true
      change L (A.colour s t (g s i) (g t j)) = true at hh
      rw [he]; exact hh
    · simp [Holds] at hh

theorem spokes_of_display
    (hkeep : ∀ a ∈ occurrences I, ∀ b ∈ occurrences I, display a.2 = display b.2 →
        A.colour a.1 b.1 (z a.1 a.2) (z b.1 b.2) = A.colour a.1 b.1 (g a.1 a.2) (g b.1 b.2))
    (hg : SpokeLists I d c y g) : SpokeLists I d c y z := by
  apply spokes_of_pairs I d c y g z _ hg
  intro a ha b hb he
  obtain ⟨_,ha',hb',_⟩ := (selected_iff _ _ _).mp he
  exact hkeep a ha b hb (ha'.trans hb'.symm)
end Lists

section EditRead
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable (I : Packet A) (k : Component H p) (q : Parent H p) (ref : S)
variable (w e : Values X) (d : Nat)

private noncomputable abbrev localChart := (orderedAtlas H p).chart k q

/-- The selected image consists of precisely the points in the chosen
    display whose first value belongs to the centre's actual image. -/
def selectedImage (i : Sigma (RowVar I)) : Prop :=
  display (tag I i).2 = d ∧ OnImage (localChart H p k q) ref (values I w) i

variable {I k q ref w e d}

theorem selected_image_of_windows (b : Tag S) (hb : b ∈ occurrences I) (hd : display b.2 = d)
    (hw : ∀ a ∈ occurrences I, display a.2 = d → (localChart H p k q).Domain a.1 (w a.1 a.2))
    (he : ∀ a ∈ occurrences I, display a.2 = d → (localChart H p k q).Domain a.1 (e a.1 a.2))
    (win : StandardNativeDisplayWindows.Windows (localChart H p k q) (displayLabel I) (values I w)) :
    Selected (localChart H p k q) ref (values I w) (values I e) (selectedImage H p I k q ref w d) := by
  let j : Sigma (RowVar I) := ⟨b.1,varOf (I.1 ++ I.2) b.1 b.2 hb⟩
  have hj (i : Sigma (RowVar I)) : displayLabel I i = displayLabel I j ↔ display (tag I i).2 = d := by
    rw [displayLabel_eq]; exact Iff.intro (fun h => h.trans hd) (fun h => h.trans hd.symm)
  have h := selected_of_windows (localChart H p k q) ref (values I w) (values I e)
    ((orderedAtlas H p).reader k q) hom (displayLabel I) (displayLabel I j) win
    (fun i hi => hw (tag I i) (tag_mem I i) ((hj i).mp hi))
    (fun i hi => he (tag I i) (tag_mem I i) ((hj i).mp hi))
  have eqSel : (fun i : Sigma (RowVar I) => displayLabel I i = displayLabel I j ∧
      OnImage (localChart H p k q) ref (values I w) i) = selectedImage H p I k q ref w d := by
    funext i; exact propext (and_congr (hj i) Iff.rfl)
  rwa [eqSel] at h

variable (u : Assignment (RowVar I) X)
variable (hu : ∀ i j, pairColour A u i j = edit (localChart H p k q) (values I w) (values I e)
  (selectedImage H p I k q ref w d) i j)

include hu in
theorem edit_literal_choice : ChoiceOn I w e (reassemble I w u) := by
  intro a ha b hb
  let i : Sigma (RowVar I) := ⟨a.1,varOf _ a.1 a.2 ha⟩
  let j : Sigma (RowVar I) := ⟨b.1,varOf _ b.1 b.2 hb⟩
  have ha' : reassemble I w u a.1 a.2 = u i.1 i.2 := reassemble_on I w u i.1 i.2
  have hb' : reassemble I w u b.1 b.2 = u j.1 j.2 := reassemble_on I w u j.1 j.2
  rw [ha',hb']
  change pairColour A u i j = pairColour A (values I w) i j ∨ pairColour A u i j = pairColour A (values I e) i j
  rw [hu]
  exact edit_choice (localChart H p k q) (values I w) (values I e) (selectedImage H p I k q ref w d) i j

include hu in
theorem edit_literal_old (a b : Tag S) (ha : a ∈ occurrences I) (hb : b ∈ occurrences I)
    (hn : (localChart H p k q).value a.1 (w a.1 a.2) ≠ (localChart H p k q).value b.1 (w b.1 b.2) ∨
      (localChart H p k q).value a.1 (e a.1 a.2) = (localChart H p k q).value b.1 (e b.1 b.2)) :
    A.colour a.1 b.1 (reassemble I w u a.1 a.2) (reassemble I w u b.1 b.2) = A.colour a.1 b.1 (w a.1 a.2) (w b.1 b.2) := by
  let i : Sigma (RowVar I) := ⟨a.1,varOf _ a.1 a.2 ha⟩
  let j : Sigma (RowVar I) := ⟨b.1,varOf _ b.1 b.2 hb⟩
  have ha' : reassemble I w u a.1 a.2 = u i.1 i.2 := reassemble_on I w u i.1 i.2
  have hb' : reassemble I w u b.1 b.2 = u j.1 j.2 := reassemble_on I w u j.1 j.2
  rw [ha',hb']
  change pairColour A u i j = pairColour A (values I w) i j
  rw [hu]
  apply edit_old
  intro h
  exact hn.elim (fun hne => hne h.2.2.1) (fun he => h.2.2.2 he)

include hu in
theorem edit_literal_new (a b : Tag S) (ha : a ∈ occurrences I) (hb : b ∈ occurrences I)
    (had : display a.2 = d) (hbd : display b.2 = d) (href : a.1 = ref)
    (hdom : (localChart H p k q).Domain a.1 (w a.1 a.2))
    (htie : (localChart H p k q).value a.1 (w a.1 a.2) = (localChart H p k q).value b.1 (w b.1 b.2))
    (hne : (localChart H p k q).value a.1 (e a.1 a.2) ≠ (localChart H p k q).value b.1 (e b.1 b.2)) :
    A.colour a.1 b.1 (reassemble I w u a.1 a.2) (reassemble I w u b.1 b.2) = A.colour a.1 b.1 (e a.1 a.2) (e b.1 b.2) := by
  let i : Sigma (RowVar I) := ⟨a.1,varOf _ a.1 a.2 ha⟩
  let j : Sigma (RowVar I) := ⟨b.1,varOf _ b.1 b.2 hb⟩
  have ha' : reassemble I w u a.1 a.2 = u i.1 i.2 := reassemble_on I w u i.1 i.2
  have hb' : reassemble I w u b.1 b.2 = u j.1 j.2 := reassemble_on I w u j.1 j.2
  rw [ha',hb']
  change pairColour A u i j = pairColour A (values I e) i j
  rw [hu]
  apply edit_new
  refine ⟨⟨had,?_⟩,⟨hbd,?_⟩,htie,hne⟩
  · subst ref; exact ⟨w a.1 a.2,hdom,rfl⟩
  · subst ref; exact ⟨w a.1 a.2,hdom,htie⟩

end EditRead


section Combination
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable {n : Nat} (ls : Fin n → Level (A := A)) (I : Packet A)
variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
variable (P : Packet A) (hv : valid (n+1) (P.1 ++ P.2) = true)
variable (done : List (Level (A := A))) (hb : ∀ r ∈ done, Before r p) (hprefix : ∀ i, ls i ∈ done)
variable (extra : Input A)
variable (hc : valid n (StandardParentQueries.relaxed (levelScope H p) P ++ extra) = true)
variable (he : ∀ a ∈ tags extra, a ∈ tags (StandardParentQueries.original P))
variable (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)
variable (hP : Protected (done.map (config H)) P)
variable (hpE : ∀ b ∈ extra.map Constraint.rel, ProtectedRel ((p :: done).map (config H)) b)

include hv hb hprefix hc he hs hP hpE in
/-- The single-sign combination retains the exact first fine colour on
    every selected spoke whose first sign is strict, in either direction. -/
theorem combine_single_sign {g h : Values X} {d : Nat} (R : DisplayRead H p I g d) (T : DisplayRead H p I h d)
    (hR : chosenRead H p I g d = some R) (hT : chosenRead H p I h d = some T)
    (b : Tag S) (hbm : b ∈ occurrences I) (hd : display b.2 = d)
    (c : Nat) (hbc : child b.2 = c) (hactive : c ∈ active I d)
    (hg : Base H p ls I g) (hh : Base H p ls I h)
    (hsign : ¬ Multicolour ((orderedAtlas H p).chart R.k R.q) b.1) :
    ∃ z, Base H p ls I z ∧ ∀ y ∈ active I d,
      signAt H p I z d c y =
        (if signAt H p I g d c y = .eq then signAt H p I h d c y else signAt H p I g d c y) ∧
      ((SpokeLists I d c y g ∧ SpokeLists I d c y h) ∨
        (signAt H p I g d c y ≠ .eq ∧ SpokeLists I d c y g) → SpokeLists I d c y z) := by
  classical
  obtain ⟨w,hw,hkept,hdom,hwin⟩ := place_base_windows H p ls I P hv done hb hprefix extra hs hP hpE g hg
  obtain ⟨a,_,ha⟩ := align H p R T b hbm hd
  let e := moved a h
  let L := (orderedAtlas H p).chart R.k R.q
  let G := chartData H p R.k R.q
  let : DenselyOrdered ((orderedAtlas H p).Value R.k R.q) := G.dense
  let : NoMinOrder ((orderedAtlas H p).Value R.k R.q) := G.noMin
  let : NoMaxOrder ((orderedAtlas H p).Value R.k R.q) := G.noMax
  have wd (i : Tag S) (hi : i ∈ occurrences I) (hid : display i.2 = d) : L.Domain i.1 (w i.1 i.2) :=
    (hdom R.k R.q i hi).mp (R.domain i hi hid)
  have ed (i : Tag S) (hi : i ∈ occurrences I) (hid : display i.2 = d) : L.Domain i.1 (e i.1 i.2) := ha i hi hid
  have hsel := selected_image_of_windows H p (ref := b.1) b hbm hd wd ed (hwin R.k R.q)
  obtain ⟨u,hu⟩ := realize_edit_of_nonhard L b.1 (values I w) (values I e)
    (selectedImage H p I R.k R.q b.1 w d) hsel G.geo normal hom ((orderedAtlas H p).reader R.k R.q)
    nonhard hsign ⟨w b.1 b.2,wd b hbm hd⟩ G.frameFinite (var_finite (I.1 ++ I.2))
  let z := reassemble I w u
  have C : ChoiceOn I w e z := edit_literal_choice H p u hu
  have hz : Base H p ls I z := base_of_choice I w e z H p ls C hw (base_moved H p ls I a h hh)
  obtain ⟨U,hU⟩ := base_read H p ls I P hv extra hc he hs z hz d c hactive
  have sg (i j : Tag S) (hi : i ∈ occurrences I) (hj : j ∈ occurrences I)
      (hid : display i.2 = d) (hjd : display j.2 = d) :
      signAt H p I g d (child i.2) (child j.2) = chartSign H p R.k R.q w i j :=
    signAt_chart H p R hR R.k R.q i j hi hj hid hjd (wd i hi hid) (wd j hj hjd)
      (hkept i hi j hj (hid.trans hjd.symm)).symm
  have sh (i j : Tag S) (hi : i ∈ occurrences I) (hj : j ∈ occurrences I)
      (hid : display i.2 = d) (hjd : display j.2 = d) :
      signAt H p I h d (child i.2) (child j.2) = chartSign H p R.k R.q e i j :=
    signAt_chart H p T hT R.k R.q i j hi hj hid hjd (ed i hi hid) (ed j hj hjd) (moved_colour a h _ _ _ _).symm
  have szw (i j : Tag S) (hi : i ∈ occurrences I) (hj : j ∈ occurrences I)
      (hid : display i.2 = d) (hjd : display j.2 = d)
      (hcol : A.colour i.1 j.1 (z i.1 i.2) (z j.1 j.2) = A.colour i.1 j.1 (w i.1 i.2) (w j.1 j.2)) :
      signAt H p I z d (child i.2) (child j.2) = chartSign H p R.k R.q w i j :=
    signAt_chart H p U hU R.k R.q i j hi hj hid hjd (wd i hi hid) (wd j hj hjd) hcol
  have sze (i j : Tag S) (hi : i ∈ occurrences I) (hj : j ∈ occurrences I)
      (hid : display i.2 = d) (hjd : display j.2 = d)
      (hcol : A.colour i.1 j.1 (z i.1 i.2) (z j.1 j.2) = A.colour i.1 j.1 (e i.1 i.2) (e j.1 j.2)) :
      signAt H p I z d (child i.2) (child j.2) = chartSign H p R.k R.q e i j :=
    signAt_chart H p U hU R.k R.q i j hi hj hid hjd (ed i hi hid) (ed j hj hjd) hcol
  refine ⟨z,hz,?_⟩
  intro y hy
  obtain ⟨_,t,ht,htd,htc⟩ := (active_iff I d y).mp hy
  refine ⟨?_,?_⟩
  · rw [← hbc,← htc,sg b t hbm ht hd htd,sh b t hbm ht hd htd]
    by_cases htie : chartSign H p R.k R.q w b t = .eq
    · rw [ite_eq_left htie]
      by_cases htie' : chartSign H p R.k R.q e b t = .eq
      · have ho := edit_literal_old H p u hu b t hbm ht
          (Or.inr ((chartSign_eq H p R.k R.q e b t).mp htie'))
        exact (szw b t hbm ht hd htd ho).trans (htie.trans htie'.symm)
      · have hn := edit_literal_new H p u hu b t hbm ht hd htd rfl (wd b hbm hd)
          ((chartSign_eq H p R.k R.q w b t).mp htie)
          (fun h => htie' ((chartSign_eq H p R.k R.q e b t).mpr h))
        exact sze b t hbm ht hd htd hn
    · rw [ite_eq_right htie]
      have ho := edit_literal_old H p u hu b t hbm ht
        (Or.inl (fun h => htie ((chartSign_eq H p R.k R.q w b t).mpr h)))
      exact szw b t hbm ht hd htd ho
  · rintro (⟨hg',hh'⟩ | ⟨hn,hg'⟩)
    · exact spokes_choice I w e z C d c y (spokes_of_display I d c y g w hkept hg')
        ((spokes_moved I a h d c y).mpr hh')
    · apply spokes_of_pairs I d c y g z _ hg'
      intro i hi j hj hsel'
      obtain ⟨_,hid,hjd,hij⟩ := (selected_iff _ _ _).mp hsel'
      simp only [List.mem_singleton] at hij
      have hne : L.value i.1 (w i.1 i.2) ≠ L.value j.1 (w j.1 j.2) := by
        intro h
        rcases hij with ⟨hic,hjy⟩ | ⟨hjc,hiy⟩
        · have hs' := sg i j hi hj hid hjd
          rw [hic,hjy] at hs'
          exact hn (hs'.trans ((chartSign_eq H p R.k R.q w i j).mpr h))
        · have hs' := sg j i hj hi hjd hid
          rw [hjc,hiy] at hs'
          exact hn (hs'.trans ((chartSign_eq H p R.k R.q w j i).mpr h.symm))
      exact (edit_literal_old H p u hu i j hi hj (Or.inl hne)).trans
        (hkept i hi j hj (hid.trans hjd.symm))

include hv hb hprefix hc he hs hP hpE in
/-- Both branches give the actual row combination contract for every
    active centre, without assuming that input Base witnesses have windows. -/
theorem row_combination (d c : Nat) (hactive : c ∈ active I d) :
    ((family H p ls I d).row c).Combination := by
  intro g h hg hh
  change Base H p ls I g at hg
  change Base H p ls I h at hh
  obtain ⟨R,hR⟩ := base_read H p ls I P hv extra hc he hs g hg d c hactive
  obtain ⟨T,hT⟩ := base_read H p ls I P hv extra hc he hs h hh d c hactive
  obtain ⟨_,b,hbm,hd,hbc⟩ := (active_iff I d c).mp hactive
  by_cases hm : Multicolour ((orderedAtlas H p).chart R.k R.q) b.1
  · exact row_combination_of_multicolour H p ls P hv extra hc he hs R b hbm hd c hbc hactive hm g h hg hh
  · obtain ⟨z,hz,hcomb⟩ := combine_single_sign H p ls I P hv done hb hprefix extra hc he hs hP hpE R T hR hT b hbm hd c hbc hactive hg hh hm
    refine ⟨z,hz,?_⟩
    intro y hy
    have Hc := hcomb y ((RowSearch.mem_drop c y _).mp hy).1
    refine ⟨Hc.1,?_⟩
    intro hl
    apply Hc.2
    rcases hl with h' | ⟨h₁,_,h₃⟩
    · exact Or.inl h'
    · exact Or.inr ⟨fun h => by change signAt H p I g d c y = .lt at h₁; rw [h₁] at h; contradiction,h₃⟩

end Combination
end NspFormalization.StandardNativeRowSignWindow
