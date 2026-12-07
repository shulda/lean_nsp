import NspFormalization.SafeBandIntervals

set_option maxHeartbeats 1500000

namespace NspFormalization.SafeBandPlacementFamily
open OrderPlacement OrderPlacement.LocalOrder SafeNativeRowCompiler
open SafeComponentIndependence SafeBandAlignmentFamily SafeBandFamily ProfileNormalization
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {K : Type v} {W : Bool → S → Type v} {I : S → Type v}
variable {B : K → Bool → Type v} {n : K → Nat}
variable {J : K → S → Type v} {g : ∀ k, Assignment (J k) X}
variable {Q : K → Type v} [∀ k, LinearOrder (Q k)]
variable (L : ∀ k, LocalOrder A (g k) (Q k)) (D : ∀ k, DomainReader (L k))
variable (tags : ∀ k d, Sigma (W d) → Option (B k d))
variable (band : ∀ k d, B k d → Fin (n k))
variable (idx : ∀ d s, I s → W d s)

abbrev Lifts := ∀ d, Assignment (W d) X
abbrev natBands (d : Bool) (k : K) (b : B k d) : Nat := (band k d b).val

def Good (w : Lifts (W := W) (X := X)) : Prop :=
  ∀ d, BandGood L (fun k => tags k d) (natBands band d) (w d)

def Shared (w : Lifts (W := W) (X := X)) : Prop :=
  ∀ s i, w false s (idx false s i) = w true s (idx true s i)

/-- The band labels agree on the common indexed base. Actual membership
    of the common point in each chart follows from classification. -/
def SharedBands : Prop :=
  ∀ k (i : Sigma I) b c, tags k false ⟨i.1,idx false i.1 i.2⟩ = some b →
    tags k true ⟨i.1,idx true i.1 i.2⟩ = some c → band k false b = band k true c

abbrev Internal (k : K) (d : Bool) := {i : Sigma (W d) // ∃ b, tags k d i = some b}
noncomputable def block (k : K) (d : Bool) (i : Internal tags k d) : B k d :=
  Classical.choose i.property

theorem block_tag (k : K) (d : Bool) (i : Internal tags k d) :
    tags k d i.val = some (block tags k d i) := Classical.choose_spec i.property

/-- All exterior indices and every index of the actual common base. -/
abbrev Fixed (k : K) (d : Bool) (s : S) :=
  {j : W d s // tags k d ⟨s,j⟩ = none ∨ ∃ i : I s, idx d s i = j}

abbrev Anchors (k : K) :=
  {i : Sigma I // ∃ b, tags k false ⟨i.1,idx false i.1 i.2⟩ = some b}

noncomputable def anchorBand (k : K) (f : Anchors tags idx k) : Fin (n k) :=
  band k false (Classical.choose f.property)

def anchorValue (w : Lifts (W := W) (X := X)) (k : K) (f : Anchors tags idx k) : Q k :=
  (L k).value f.1.1 (w false f.1.1 (idx false f.1.1 f.1.2))

theorem domain_iff_tag {w : Lifts (W := W) (X := X)} (hw : Good L tags band w)
    (k : K) (d : Bool) (i : Sigma (W d)) :
    (L k).Domain i.1 (w d i.1 i.2) ↔ ∃ b, tags k d i = some b := by
  obtain ⟨houter,p,_,_,hp⟩ := hw d k
  constructor
  · intro hd
    cases h : tags k d i with
    | none => exact (houter i.1 i.2 h hd).elim
    | some b => exact ⟨b,rfl⟩
  · rintro ⟨b,hb⟩
    exact (hp i.1 i.2 b hb).1

theorem anchor_tag {w : Lifts (W := W) (X := X)} (hw : Good L tags band w)
    (hs : Shared idx w) (hb : SharedBands tags band idx) (k : K)
    (f : Anchors tags idx k) (d : Bool) :
    ∃ b, tags k d ⟨f.1.1,idx d f.1.1 f.1.2⟩ = some b ∧
      band k d b = anchorBand tags band idx k f := by
  classical
  let b := Classical.choose f.property
  have hbt : tags k false ⟨f.1.1,idx false f.1.1 f.1.2⟩ = some b :=
    Classical.choose_spec f.property
  cases d with
  | false => exact ⟨b,hbt,rfl⟩
  | true =>
    have hd := (domain_iff_tag L tags band hw k false ⟨f.1.1,idx false f.1.1 f.1.2⟩).mpr ⟨b,hbt⟩
    rw [hs] at hd
    obtain ⟨c,hc⟩ := (domain_iff_tag L tags band hw k true ⟨f.1.1,idx true f.1.1 f.1.2⟩).mp hd
    exact ⟨c,hc,(hb k f.val b c hbt hc).symm⟩

theorem anchor_value {w : Lifts (W := W) (X := X)} (hs : Shared idx w)
    (k : K) (f : Anchors tags idx k) (d : Bool) :
    (L k).value f.1.1 (w d f.1.1 (idx d f.1.1 f.1.2)) = anchorValue L tags idx w k f := by
  cases d with
  | false => rfl
  | true => exact congrArg ((L k).value f.1.1) (hs f.1.1 f.1.2).symm

theorem finite_fixed (hW : ∀ d, FiniteFamily (W d)) (k : K) (d : Bool) :
    FiniteFamily (Fixed tags idx k d) := by
  let : Finite (Sigma (W d)) := (hW d).to_finite
  let : Finite (Sigma (Fixed tags idx k d)) := Finite.of_injective
    (fun i : Sigma (Fixed tags idx k d) => (⟨i.1,i.2.val⟩ : Sigma (W d))) (by
      rintro ⟨s,x⟩ ⟨t,y⟩ h
      have he : s = t := congrArg Sigma.fst h
      subst t
      have hv : x.val = y.val := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      have hxy : x = y := Subtype.ext hv
      subst y; rfl)
  exact FiniteFamily.of_finite

/-- An actual fixed point in the chart is one of the common anchors. -/
theorem coverage {w : Lifts (W := W) (X := X)} (hw : Good L tags band w)
    (hs : Shared idx w) (k : K) (d : Bool) (t : S) (j : Fixed tags idx k d t)
    (hd : (L k).Domain t (w d t j.val)) :
    ∃ f : Anchors tags idx k, (L k).value t (w d t j.val) = anchorValue L tags idx w k f := by
  rcases j.property with h | ⟨i,hi⟩
  · exact ((hw d k).1 t j.val h hd).elim
  · have hf : (L k).Domain t (w false t (idx false t i)) := by
      cases d with
      | false => rwa [hi]
      | true => rwa [hs,hi]
    let f : Anchors tags idx k := ⟨⟨t,i⟩,(domain_iff_tag L tags band hw k false ⟨t,idx false t i⟩).mp hf⟩
    refine ⟨f,?_⟩
    have he := anchor_value L tags idx hs k f d
    change (L k).value t (w d t (idx d t i)) = anchorValue L tags idx w k f at he
    rwa [hi] at he

theorem represented {w : Lifts (W := W) (X := X)} (hw : Good L tags band w)
    (hs : Shared idx w) (hb : SharedBands tags band idx) (k : K) (d : Bool)
    (f : Anchors tags idx k) :
    ∃ (t : S) (j : Fixed tags idx k d t), (L k).Domain t (w d t j.val) ∧
      (L k).value t (w d t j.val) = anchorValue L tags idx w k f := by
  obtain ⟨b,ht,_⟩ := anchor_tag L tags band idx hw hs hb k f d
  exact ⟨f.1.1,⟨idx d f.1.1 f.1.2,Or.inr ⟨f.1.2,rfl⟩⟩,
    (domain_iff_tag L tags band hw k d ⟨f.1.1,idx d f.1.1 f.1.2⟩).mpr ⟨b,ht⟩,
    anchor_value L tags idx hs k f d⟩


def moved (a : Bool → Relabelling A) (w : Lifts (W := W) (X := X)) : Lifts (W := W) (X := X) :=
  fun d s j => (a d).forward s (w d s j)

/-- The order on chart values is preserved when a relabelling keeps
    the two points in the actual chart. -/
theorem lt_move (k : K) (a : Relabelling A) {s t : S} {x : X s} {y : X t}
    (hx : (L k).Domain s x) (hy : (L k).Domain t y)
    (hx' : (L k).Domain s (a.forward s x)) (hy' : (L k).Domain t (a.forward t y)) :
    (L k).value s (a.forward s x) < (L k).value t (a.forward t y) ↔
      (L k).value s x < (L k).value t y := by
  rw [(L k).reads s t _ _ hx' hy',a.preserves,(L k).reads s t _ _ hx hy]

theorem eq_move (k : K) (a : Relabelling A) {s t : S} {x : X s} {y : X t}
    (hx : (L k).Domain s x) (hy : (L k).Domain t y)
    (hx' : (L k).Domain s (a.forward s x)) (hy' : (L k).Domain t (a.forward t y)) :
    (L k).value s (a.forward s x) = (L k).value t (a.forward t y) ↔
      (L k).value s x = (L k).value t y := by
  rw [← not_ne_iff,← (L k).different_iff hx' hy',a.preserves,(L k).different_iff hx hy,not_ne_iff]

variable (hsep : ∀ k l, k ≠ l → ∀ s x, (L k).Domain s x → ¬ (L l).Domain s x)
variable (hblocks : ∀ k d (b : B k d), ∃ i : Sigma (W d), tags k d i = some b)

include hblocks hsep in
/-- Reclassify every block after a genuine local move. The selected chart
    keeps its ties and strict comparisons by colour preservation; every
    other chart has exactly the same internal real points. -/
theorem good_move {w : Lifts (W := W) (X := X)} (hw : Good L tags band w)
    (k : K) (a : Bool → Relabelling A)
    (hfix : ∀ d s j, tags k d ⟨s,j⟩ = none → moved a w d s j = w d s j)
    (hin : ∀ d (i : Internal tags k d), (L k).Domain i.1.1 (moved a w d i.1.1 i.1.2)) :
    Good L tags band (moved a w) := by
  classical
  intro d l
  by_cases h : l = k
  · subst l
    obtain ⟨houter,p,hp,hord,hval⟩ := hw d k
    let rep (b : B k d) : Sigma (W d) := Classical.choose (hblocks k d b)
    have hrep (b : B k d) : tags k d (rep b) = some b := Classical.choose_spec (hblocks k d b)
    have hrepin (b : B k d) := hin d ⟨rep b,⟨b,hrep b⟩⟩
    have hrepold (b : B k d) := hval (rep b).1 (rep b).2 b (hrep b)
    let q (b : B k d) := (L k).value (rep b).1 (moved a w d (rep b).1 (rep b).2)
    refine ⟨?_,q,?_,?_,?_⟩
    · intro s j hj
      rw [hfix d s j hj]
      exact houter s j hj
    · intro b c he
      apply hp
      have old := (eq_move L k (a d) (hrepold b).1 (hrepold c).1 (hrepin b) (hrepin c)).mp he
      exact (hrepold b).2.symm.trans (old.trans (hrepold c).2)
    · intro b c hbc
      apply (lt_move L k (a d) (hrepold b).1 (hrepold c).1 (hrepin b) (hrepin c)).mpr
      rw [(hrepold b).2,(hrepold c).2]
      exact hord b c hbc
    · intro s j b hj
      have hj' := hin d ⟨⟨s,j⟩,⟨b,hj⟩⟩
      refine ⟨hj',?_⟩
      exact (eq_move L k (a d) (hval s j b hj).1 (hrepold b).1 hj' (hrepin b)).mpr
        ((hval s j b hj).2.trans (hrepold b).2.symm)
  · obtain ⟨houter,p,hp,hord,hval⟩ := hw d l
    refine ⟨?_,p,hp,hord,?_⟩
    · intro s j hj
      cases hj' : tags k d ⟨s,j⟩ with
      | none => rw [hfix d s j hj']; exact houter s j hj
      | some b => exact hsep k l (Ne.symm h) s _ (hin d ⟨⟨s,j⟩,⟨b,hj'⟩⟩)
    · intro s j b hj
      have hnone := other_exterior L (fun k => tags k d) (natBands band d) hsep (hw d) (Ne.symm h) ⟨s,j⟩ b hj
      rw [hfix d s j hnone]
      exact hval s j b hj

/-- All internal points of both sides lie in one common system of ordered
    open bands in this chart. -/
def PlacedAt (w : Lifts (W := W) (X := X)) (k : K) : Prop :=
  ∃ lo hi : Fin (n k) → Q k,
    (∀ b, lo b < hi b) ∧ (∀ b c, b < c → hi b ≤ lo c) ∧
    ∀ d s j b, tags k d ⟨s,j⟩ = some b →
      (L k).Domain s (w d s j) ∧
      lo (band k d b) < (L k).value s (w d s j) ∧ (L k).value s (w d s j) < hi (band k d b)

include hsep in
theorem placed_other {w z : Lifts (W := W) (X := X)} (hw : Good L tags band w)
    {k l : K} (hne : k ≠ l)
    (hfix : ∀ d s j, tags k d ⟨s,j⟩ = none → z d s j = w d s j)
    (hp : PlacedAt L tags band w l) : PlacedAt L tags band z l := by
  obtain ⟨lo,hi,hlt,hord,hpoint⟩ := hp
  refine ⟨lo,hi,hlt,hord,?_⟩
  intro d s j b hj
  rw [hfix d s j (other_exterior L (fun k => tags k d) (natBands band d) hsep (hw d) hne ⟨s,j⟩ b hj)]
  exact hpoint d s j b hj


section Placement
variable [∀ k, DenselyOrdered (Q k)] [∀ k, NoMinOrder (Q k)]
variable [∀ k, NoMaxOrder (Q k)] [∀ k, Nonempty (Q k)]
variable [∀ k d, Finite (B k d)]
variable (ref : K → S) (G : ∀ k, Geometry (L k) (ref k))
variable (hn : ∀ T : S → Type v, TriangleNormal A T)
variable (hh : ∀ T : S → Type v, ExtendsFiniteIsomorphisms A T)
variable (hW : ∀ d, FiniteFamily (W d)) (hI : FiniteFamily I)

include D G hn hh hW hI hblocks hsep in
/-- The two actual lifts are simultaneously placed in one chart. The
    common anchors and all exterior points on each side are fixed. -/
theorem place_one (w : Lifts (W := W) (X := X)) (hw : Good L tags band w)
    (hs : Shared idx w) (hb : SharedBands tags band idx) (k : K) :
    ∃ a : Bool → Relabelling A,
      (∀ d s i, moved a w d s (idx d s i) = w d s (idx d s i)) ∧
      (∀ d s j, tags k d ⟨s,j⟩ = none → moved a w d s j = w d s j) ∧
      Good L tags band (moved a w) ∧ PlacedAt L tags band (moved a w) k := by
  classical
  let : Finite (Sigma I) := hI.to_finite
  let : Fintype (Anchors tags idx k) := Fintype.ofFinite _
  let : ∀ d, Finite (Sigma (W d)) := fun d => (hW d).to_finite
  let : ∀ d, Finite (Internal tags k d) := fun _ => inferInstance
  choose pos hinj hord hread using fun d => (hw d k).2
  have anchor_pos (d : Bool) (f : Anchors tags idx k) :
      ∃ b, anchorValue L tags idx w k f = pos d b ∧
        anchorBand tags band idx k f = band k d b := by
    obtain ⟨b,ht,hb'⟩ := anchor_tag L tags band idx hw hs hb k f d
    exact ⟨b,(anchor_value L tags idx hs k f d).symm.trans
      (hread d f.1.1 (idx d f.1.1 f.1.2) b ht).2,hb'.symm⟩
  have anchor_order (f f' : Anchors tags idx k)
      (h : anchorBand tags band idx k f < anchorBand tags band idx k f') :
      anchorValue L tags idx w k f < anchorValue L tags idx w k f' := by
    obtain ⟨b,hv,hb'⟩ := anchor_pos false f
    obtain ⟨c,hv',hc'⟩ := anchor_pos false f'
    rw [hb',hc'] at h
    rw [hv,hv']
    exact hord false b c h
  have hleft (d : Bool) (b : B k d) (f : Anchors tags idx k)
      (h : anchorBand tags band idx k f < band k d b) : anchorValue L tags idx w k f < pos d b := by
    obtain ⟨c,hv,hc⟩ := anchor_pos d f
    rw [hc] at h
    rw [hv]
    exact hord d c b h
  have hright (d : Bool) (b : B k d) (f : Anchors tags idx k)
      (h : band k d b < anchorBand tags band idx k f) : pos d b < anchorValue L tags idx w k f := by
    obtain ⟨c,hv,hc⟩ := anchor_pos d f
    rw [hc] at h
    rw [hv]
    exact hord d b c h
  obtain ⟨lo,hi,hlt,hord',_,a,hfix,hm⟩ := SafeBandIntervals.place_both
    (L k) (ref k) (G k) (D k) hn hh
    (fun d s (j : Fixed tags idx k d s) => w d s j.val)
    (finite_fixed tags idx hW k) (anchorBand tags band idx k) (anchorValue L tags idx w k)
    (coverage L tags band idx hw hs k) (represented L tags band idx hw hs hb k)
    (fun _ i => i.1.1) (fun d i => w d i.1.1 i.1.2)
    (block tags k) (band k) pos
    (fun d i => (hread d i.1.1 i.1.2 _ (block_tag tags k d i)).1)
    (fun d i => (hread d i.1.1 i.1.2 _ (block_tag tags k d i)).2)
    hinj anchor_order (fun d b c h => hord d b c h) hleft hright
  have ext (d : Bool) (s : S) (j : W d s) (h : tags k d ⟨s,j⟩ = none) :
      moved a w d s j = w d s j := hfix d s ⟨j,Or.inl h⟩
  refine ⟨a,fun d s i => hfix d s ⟨idx d s i,Or.inr ⟨i,rfl⟩⟩,ext,
    good_move L tags band hsep hblocks hw k a ext (fun d i => (hm d i).1),?_⟩
  refine ⟨lo,hi,hlt,hord',?_⟩
  intro d s j b hj
  let i : Internal tags k d := ⟨⟨s,j⟩,⟨b,hj⟩⟩
  have he : block tags k d i = b := Option.some.inj ((block_tag tags k d i).symm.trans hj)
  have hp := hm d i
  rw [he] at hp
  exact hp


/-- Composition of genuine local moves retains a single relabelling on
    each side, not merely a list of compatible abstract placements. -/
theorem moved_then (a b : Bool → Relabelling A) (w : Lifts (W := W) (X := X)) :
    moved (fun d => (a d).thenMove (b d)) w = moved b (moved a w) := rfl

include D G hn hh hW hI hblocks hsep in
/-- Iteration over actual disjoint charts. Later moves cannot undo earlier
    interval placements, since they fix every point of the earlier chart. -/
theorem place_list (ks : List K) (w : Lifts (W := W) (X := X)) (hw : Good L tags band w)
    (hs : Shared idx w) (hb : SharedBands tags band idx) :
    ∃ a : Bool → Relabelling A,
      (∀ d s i, moved a w d s (idx d s i) = w d s (idx d s i)) ∧
      (∀ d s j, (∀ k ∈ ks, tags k d ⟨s,j⟩ = none) → moved a w d s j = w d s j) ∧
      Good L tags band (moved a w) ∧ ∀ k ∈ ks, PlacedAt L tags band (moved a w) k := by
  induction ks with
  | nil => exact ⟨fun _ => Relabelling.id A,fun _ _ _ => rfl,fun _ _ _ _ => rfl,hw,by simp⟩
  | cons k ks ih =>
    obtain ⟨a,ha,hout,hgood,hplaced⟩ := ih
    have hshared : Shared idx (moved a w) := fun s i =>
      (ha false s i).trans ((hs s i).trans (ha true s i).symm)
    obtain ⟨b,hfix,hext,hgood',hk⟩ := place_one L D tags band idx hsep hblocks ref G hn hh hW hI
      (moved a w) hgood hshared hb k
    refine ⟨fun d => (a d).thenMove (b d),?_,?_,hgood',?_⟩
    · intro d s i
      exact (hfix d s i).trans (ha d s i)
    · intro d s j h
      exact (hext d s j (h k (List.mem_cons_self ..))).trans
        (hout d s j (fun l hl => h l (List.mem_cons_of_mem k hl)))
    · intro l hl
      by_cases he : l = k
      · subst l
        exact hk
      · exact placed_other L tags band hsep hgood (Ne.symm he) hext
          (hplaced l ((List.mem_cons.mp hl).resolve_left he))

include D G hn hh hW hI hblocks hsep in
/-- Simultaneous placement over the entire finite family, with the whole
    common base fixed and exact preservation of both fine diagrams. -/
theorem place_family [Finite K] (w : Lifts (W := W) (X := X)) (hw : Good L tags band w)
    (hs : Shared idx w) (hb : SharedBands tags band idx) :
    ∃ a : Bool → Relabelling A,
      (∀ d s i, moved a w d s (idx d s i) = w d s (idx d s i)) ∧
      (∀ d s j, (∀ k, tags k d ⟨s,j⟩ = none) → moved a w d s j = w d s j) ∧
      Good L tags band (moved a w) ∧ (∀ k, PlacedAt L tags band (moved a w) k) ∧
      (∀ d e, colour (A := A) (moved a w d) e = colour (w d) e) := by
  classical
  let : Fintype K := Fintype.ofFinite _
  obtain ⟨a,hfix,hout,hgood,hplaced⟩ := place_list L D tags band idx hsep hblocks ref G hn hh hW hI
    (Finset.univ : Finset K).toList w hw hs hb
  refine ⟨a,hfix,fun d s j h => hout d s j (fun k _ => h k),hgood,fun k => hplaced k (by simp),?_⟩
  intro d e
  exact (a d).preserves _ _ _ _

end Placement
end NspFormalization.SafeBandPlacementFamily
