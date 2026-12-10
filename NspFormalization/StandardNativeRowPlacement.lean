import NspFormalization.StandardNativeDisplayWindows
import NspFormalization.SafeNativeRowPlacement

namespace NspFormalization.StandardNativeRowPlacement
open OrderPlacement OrderPlacement.LocalOrder SafeComponentIndependence
open SafeNativeRowCompiler
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Chart
variable {J W : S → Type v} {e : Assignment J X} {Q : Type v} [LinearOrder Q]
variable (L : LocalOrder A e Q) {n : Nat} (label : Sigma W → Fin n)
variable (centre : Option (Fin n)) (tested : Fin n → Prop)

/-- The provisional child blocks need not have distinct old values. -/
def Tied (w : Assignment W X) : Prop :=
  ∀ i j : Sigma W, L.Domain i.1 (w i.1 i.2) → L.Domain j.1 (w j.1 j.2) →
    label i = label j → L.value i.1 (w i.1 i.2) = L.value j.1 (w j.1 j.2)

/-- Only tested spokes of the row need have their prescribed strict signs. -/
def StrictTests (w : Assignment W X) : Prop :=
  ∀ i j : Sigma W, L.Domain i.1 (w i.1 i.2) → L.Domain j.1 (w j.1 j.2) →
    centre = some (label i) → tested (label j) → label i ≠ label j →
    (label i < label j → L.value i.1 (w i.1 i.2) < L.value j.1 (w j.1 j.2)) ∧
    (label j < label i → L.value j.1 (w j.1 j.2) < L.value i.1 (w i.1 i.2))

def Kept (i j : Sigma W) : Prop :=
  label i = label j ∨ (centre = some (label i) ∧ tested (label j)) ∨
    (centre = some (label j) ∧ tested (label i))

structure ChartMove (w z : Assignment W X) : Prop where
  domain : ∀ s i, L.Domain s (w s i) ↔ L.Domain s (z s i)
  exterior : ∀ s i, ¬ L.Domain s (w s i) → z s i = w s i
  fixedCentre : ∀ (i : Sigma W), centre = some (label i) → z i.1 i.2 = w i.1 i.2
  colour : ∀ i j : Sigma W, (Kept label centre tested i j ∨
    ¬ L.Domain i.1 (w i.1 i.2) ∨ ¬ L.Domain j.1 (w j.1 j.2)) →
    A.colour i.1 j.1 (z i.1 i.2) (z j.1 j.2) = A.colour i.1 j.1 (w i.1 i.2) (w j.1 j.2)

variable [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q] [Nonempty Q]
variable (ref : S) (G : Geometry L ref)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)

include G hom normal in
/-- Prescribe the entire strict order of the child labels at one actual
    chart. Keep the centre fixed, together with the exact tested spokes.
    Distinct labels may have tied old values if their spoke is not tested. -/
theorem place_chart (w : Assignment W X) (hW : FiniteFamily W)
    (ht : Tied L label w) (hs : StrictTests L label centre tested w) :
    ∃ z, ChartMove L label centre tested w z ∧ Tied L label z ∧
      StandardNativeDisplayWindows.Windows L label z := by
  classical
  let I := Sigma W
  let : Finite I := hW.to_finite
  let rep (b : Fin n) : Prop := ∃ i : I, L.Domain i.1 (w i.1 i.2) ∧ label i = b
  let B := {b : ULift.{v} (Fin n) // rep b.down}
  let f (b : B) : Fin n := b.val.down
  have hf : Function.Injective f := fun b c h => Subtype.ext (ULift.ext h)
  let node (b : B) : I := Classical.choose b.property
  have hnode (b : B) : L.Domain (node b).1 (w (node b).1 (node b).2) ∧ label (node b) = f b :=
    Classical.choose_spec b.property
  let pos (b : B) : Q := L.value (node b).1 (w (node b).1 (node b).2)
  let tag (i : I) : Option B := if h : L.Domain i.1 (w i.1 i.2) then
    some ⟨⟨label i⟩,i,h,rfl⟩ else none
  have tag_none (i : I) : tag i = none ↔ ¬ L.Domain i.1 (w i.1 i.2) := by
    by_cases h : L.Domain i.1 (w i.1 i.2) <;> simp [tag,h]
  have tag_some (i : I) (b : B) : tag i = some b ↔ L.Domain i.1 (w i.1 i.2) ∧ label i = f b := by
    by_cases h : L.Domain i.1 (w i.1 i.2)
    · simp only [tag,h,dite_true,Option.some.injEq,true_and]
      constructor
      · intro he; exact congrArg f he
      · intro he; exact hf he
    · simp [tag,h]
  let cen : Option B := if h : ∃ b : B, centre = some (f b) then some (Classical.choose h) else none
  have cen_some (b : B) : cen = some b ↔ centre = some (f b) := by
    by_cases h : ∃ b : B, centre = some (f b)
    · have h' := Classical.choose_spec h
      simp only [cen,h,dite_true,Option.some.injEq]
      constructor
      · rintro rfl; exact h'
      · intro he; exact hf (Option.some.inj (h'.symm.trans he))
    · simp only [cen,h,dite_false,reduceCtorEq,false_iff]
      exact fun he => h ⟨b,he⟩
  have classified : SafeNativeRowPlacement.Classified L (fun i : I => i.1) tag
      (fun i => w i.1 i.2) pos := by
    refine ⟨fun i hi => (tag_none i).mp hi,?_⟩
    intro i b hi
    obtain ⟨hd,he⟩ := (tag_some i b).mp hi
    exact ⟨hd,ht i (node b) hd (hnode b).1 (he.trans (hnode b).2.symm)⟩
  let : Fintype B := Fintype.ofFinite B
  obtain ⟨bot,top,hbt,hbounds⟩ := SafeBandIntervals.envelope_list
    ((Finset.univ : Finset B).toList.map pos)
  have hp (b : B) : bot < pos b ∧ pos b < top := hbounds _ (List.mem_map.mpr ⟨b,by simp,rfl⟩)
  let F := {b : B // cen = some b}
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨lo,hi,hints,hsep,hanchor⟩ := SafeBandIntervals.band_intervals
    (fun b : F => f b.val) (fun b : F => pos b.val) bot top hbt (fun b => hp b.val)
    (fun b c h => by
      have he : b.val = c.val := Option.some.inj (b.property.symm.trans c.property)
      rw [he] at h
      exact (lt_irrefl _ h).elim)
  have hside (b c : B) (hc : cen = some c) (hne : b ≠ c) (hb : tested (f b)) :
      (pos c < pos b ∧ pos c ≤ lo (f b)) ∨ (pos b < pos c ∧ hi (f b) ≤ pos c) := by
    have hne' : f c ≠ f b := fun he => hne (hf he.symm)
    have h := hs (node c) (node b) (hnode c).1 (hnode b).1
      (by rw [(hnode c).2]; exact (cen_some c).mp hc)
      (by rwa [(hnode b).2]) (by rwa [(hnode c).2,(hnode b).2])
    have ha := hanchor (⟨c,hc⟩ : F)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact Or.inl ⟨h.1 (by rwa [(hnode c).2,(hnode b).2]),ha.2.le.trans (hsep _ _ hlt)⟩
    · exact Or.inr ⟨h.2 (by rwa [(hnode c).2,(hnode b).2]),(hsep _ _ hgt).trans ha.1.le⟩
  obtain ⟨u,hfix,hplace,htie,hcolour⟩ := SafeNativeRowPlacement.rearrange L ref G normal hom
    (fun i : I => i.1) tag (fun i => w i.1 i.2) pos classified cen (fun b => tested (f b))
    (fun b => lo (f b)) (fun b => hi (f b)) (fun b => (hints (f b)).2.1)
    (fun b hb => hanchor (⟨b,hb⟩ : F)) hside
  let z : Assignment W X := fun s i => u ⟨s,i⟩
  have dom (i : I) : L.Domain i.1 (w i.1 i.2) ↔ L.Domain i.1 (u i) := by
    constructor
    · intro hd
      let b : B := ⟨⟨label i⟩,i,hd,rfl⟩
      exact (hplace i b ((tag_some i b).mpr ⟨hd,rfl⟩)).1
    · intro hd
      by_contra hn
      rw [hfix i (Or.inl ((tag_none i).mpr hn))] at hd
      exact hn hd
  have kept (i j : I) (h : Kept label centre tested i j ∨
      ¬ L.Domain i.1 (w i.1 i.2) ∨ ¬ L.Domain j.1 (w j.1 j.2)) :
      SafeNativeRowPlacement.Protected (tag := tag) cen (fun b => tested (f b)) i j := by
    by_cases hi : L.Domain i.1 (w i.1 i.2)
    · by_cases hj : L.Domain j.1 (w j.1 j.2)
      · let bi : B := ⟨⟨label i⟩,i,hi,rfl⟩
        let bj : B := ⟨⟨label j⟩,j,hj,rfl⟩
        have hbi := (tag_some i bi).mpr ⟨hi,rfl⟩
        have hbj := (tag_some j bj).mpr ⟨hj,rfl⟩
        rcases h with (he | ⟨hc,ht'⟩ | ⟨hc,ht'⟩) | hn | hn
        · exact Or.inr (Or.inr (Or.inl (hbi.trans ((congrArg some (hf he)).trans hbj.symm))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hbi.trans ((cen_some bi).mpr hc).symm,bj,hbj,ht'⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hbj.trans ((cen_some bj).mpr hc).symm,bi,hbi,ht'⟩)))
        · exact (hn hi).elim
        · exact (hn hj).elim
      · exact Or.inr (Or.inl ((tag_none j).mpr hj))
    · exact Or.inl ((tag_none i).mpr hi)
  refine ⟨z,⟨fun s i => dom ⟨s,i⟩,fun s i hd => hfix ⟨s,i⟩ (Or.inl ((tag_none _).mpr hd)),?_,
    fun i j h => hcolour i j (kept i j h)⟩,?_,?_⟩
  · intro i hc
    by_cases hd : L.Domain i.1 (w i.1 i.2)
    · let b : B := ⟨⟨label i⟩,i,hd,rfl⟩
      exact hfix i (Or.inr (((tag_some i b).mpr ⟨hd,rfl⟩).trans ((cen_some b).mpr hc).symm))
    · exact hfix i (Or.inl ((tag_none i).mpr hd))
  · intro i j hi hj he
    have hi' := (dom i).mpr hi
    have hj' := (dom j).mpr hj
    let b : B := ⟨⟨label i⟩,i,hi',rfl⟩
    have hbi := (tag_some i b).mpr ⟨hi',rfl⟩
    have hbj := (tag_some j b).mpr ⟨hj',he.symm⟩
    exact htie i j (hbi.trans hbj.symm) (by rw [hbi]; nofun)
  · intro i j hi hj he
    have hi' := (dom i).mpr hi
    have hj' := (dom j).mpr hj
    let bi : B := ⟨⟨label i⟩,i,hi',rfl⟩
    let bj : B := ⟨⟨label j⟩,j,hj',rfl⟩
    have hbi := hplace i bi ((tag_some i bi).mpr ⟨hi',rfl⟩)
    have hbj := hplace j bj ((tag_some j bj).mpr ⟨hj',rfl⟩)
    exact hbi.2.2.trans_le (hsep _ _ he) |>.trans hbj.2.1

end Chart
end NspFormalization.StandardNativeRowPlacement
