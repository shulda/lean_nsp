import NspFormalization.SafeBandSelectedLists
import NspFormalization.SafeBandComparisonLists
import NspFormalization.NativeSiteRecurrence

namespace NspFormalization.SafeBandRetainedTransfer
open AgeExtensionSchedule SiteCyclicDiagram NativeSiteRecurrence SiteReturnRamsey
open SafeBandComparisonLists DirectedWalks AlternatingWalks TransversalRecurrence
universe v

section Transfer
variable {K : Type} {L : Language.{0,0} K}
variable {σ : Bool → K}
variable (M N : Model.{0,v,0} L)

/-- Keep each occurrence of each role, including repeated sorts and points. -/
def siteDisplay {Z : K → Type v} {m : Nat} (z : Fin m → Site Z σ) :
    Assignment (Slots.{v} σ m) Z := by
  intro c i
  rcases i with ⟨⟨⟨j,a⟩,ha⟩⟩
  subst c
  exact z j a

@[simp] theorem siteDisplay_slot {Z : K → Type v} {m : Nat} (z : Fin m → Site Z σ)
    (i : Fin m) (a : Bool) : siteDisplay z (σ a) (slot σ i a) = z i a := rfl

/-- The mask on an actual finite site diagram includes its within-site
    pairs and both orientations of every cross-site pair. -/
def SiteAllowed (R : Mask (L := L)) {m : Nat} (z : Fin m → Site M.Point σ) : Prop :=
  ∀ i j a b, R (σ a) (σ b) (Read M.palette (z i) (z j) a b)

theorem transfer_to (R : Mask (L := L)) (h : ExactRestriction M N R)
    {m : Nat} (z : Fin m → Site M.Point σ) (hz : SiteAllowed M R z) :
    ∃ w : Fin m → Site N.Point σ,
      ∀ i j a b, Read N.palette (w i) (w j) a b = Read M.palette (z i) (z j) a b := by
  have ha : Allowed M R (siteDisplay z) := by
    rintro c d ⟨⟨⟨i,a⟩,ha⟩⟩ ⟨⟨⟨j,b⟩,hb⟩⟩
    subst c; subst d
    exact hz i j a b
  obtain ⟨g,hg⟩ := (h _ (slots_finite σ m)).2 (siteDisplay z) ha
  exact ⟨fun i a => g (σ a) (slot σ i a),fun i j a b => hg _ _ (slot σ i a) (slot σ j b)⟩

theorem transfer_from (R : Mask (L := L)) (h : ExactRestriction M N R)
    {m : Nat} (z : Fin m → Site N.Point σ) :
    ∃ w : Fin m → Site M.Point σ, SiteAllowed M R w ∧
      ∀ i j a b, Read M.palette (w i) (w j) a b = Read N.palette (z i) (z j) a b := by
  obtain ⟨g,hg,he⟩ := (h _ (slots_finite σ m)).1 (siteDisplay z)
  exact ⟨fun i a => g (σ a) (slot σ i a),fun i j a b => hg _ _ (slot σ i a) (slot σ j b),
    fun i j a b => he _ _ (slot σ i a) (slot σ j b)⟩

/-- A positive return in the restricted comparison transfers to the
    ambient model on the same within-site and ordered cross-site records. -/
theorem return_from (R : Mask (L := L)) (h : ExactRestriction M N R)
    {u : Site M.Point σ} {v' : Site N.Point σ}
    (hu : ∀ a b, Read N.palette v' v' a b = Read M.palette u u a b)
    (p : PairRecord M.palette σ)
    (hr : SiteReturnRamsey.Returns (Orbital (record (A := N.palette) (u := v')) p)) :
    SiteReturnRamsey.Returns (Orbital (record (A := M.palette) (u := u)) p) := by
  obtain ⟨x,m,hm,hw⟩ := hr
  obtain ⟨f,hf0,hfm,hf⟩ := path_of_walk hw
  obtain ⟨w,_,he⟩ := transfer_from M N R h (fun i : Fin m => (f i.val).val)
  let q (i : Nat) : Fin m := ⟨i % m,Nat.mod_lt _ hm⟩
  let z (i : Nat) : FixedSite M.palette u := ⟨w (q i),fun a b =>
    (he (q i) (q i) a b).trans (((f (q i).val).property a b).trans (hu a b))⟩
  have hper := periodic_edges f hm (hfm.trans hf0.symm) hf
  have hz (i : Nat) : Orbital (record (A := M.palette) (u := u)) p (z i) (z (i+1)) := by
    funext a b
    exact (he (q i) (q (i+1)) a b).trans (congrFun (congrFun (hper i) a) b)
  have hc : z m = z 0 := by simp [z,q]
  have hh := walk_of_path z m (fun i _ => hz i)
  rw [hc] at hh
  exact ⟨z 0,m,hm,hh⟩

/-- It suffices that a single pair of sites is admitted by the comparison.
    No comparison automorphism needs to extend to the ambient model. -/
theorem return_of_pair (R : Mask (L := L)) (h : ExactRestriction M N R)
    (hre : ∀ v' : Site N.Point σ, PointRecurrence (NativeSiteRecurrence.act (A := N.palette) (u := v')))
    {u : Site M.Point σ} (x y : FixedSite M.palette u)
    (ha : SiteAllowed M R (fun i : Fin 2 => if i = 0 then x.val else y.val)) :
    SiteReturnRamsey.Returns (Orbital (record (A := M.palette) (u := u)) (record x y)) := by
  obtain ⟨w,he⟩ := transfer_to M N R h _ ha
  have hxy (a b : Bool) : Read N.palette (w 1) (w 1) a b = Read N.palette (w 0) (w 0) a b := by
    have e₁ := he 1 1 a b
    have e₀ := he 0 0 a b
    simp only [Fin.isValue,show (1 : Fin 2) ≠ 0 by decide,ite_false,ite_true] at e₁ e₀
    exact e₁.trans ((y.property a b).trans ((x.property a b).symm.trans e₀.symm))
  let x' : FixedSite N.palette (w 0) := ⟨w 0,fun _ _ => rfl⟩
  let y' : FixedSite N.palette (w 0) := ⟨w 1,hxy⟩
  have hrec : record x' y' = record x y := by
    funext a b
    simpa [x',y',record] using he 0 1 a b
  obtain ⟨n,hw⟩ := hre (w 0) x' y'
  have hwalk : Directed (Orbital (record (A := N.palette) (u := w 0)) (record (A := M.palette) x y)) y' n x' :=
    hw.map (R' := Orbital (record (A := N.palette) (u := w 0)) (record (A := M.palette) x y)) id (by
      intro a b hab
      obtain ⟨g,hga,hgb⟩ := hab
      change record (A := N.palette) a b = record (A := M.palette) x y
      rw [← hga,← hgb,← hrec]
      funext a b
      exact g.preserves _ _ _ _)
  apply return_from M N R h (v' := w 0) (fun a b => (by
    have e := he 0 0 a b
    simpa using e.trans (x.property a b))) (record x y)
  exact ⟨x',n+1,by omega,by simpa [Nat.add_comm] using Directed.cons (R := Orbital (record (A := N.palette) (u := w 0)) (record (A := M.palette) x y)) hrec hwalk⟩

end Transfer

end NspFormalization.SafeBandRetainedTransfer
namespace NspFormalization.SafeBandRetainedTransfer
open AgeExtensionSchedule SiteCyclicDiagram NativeSiteRecurrence SiteReturnRamsey
open SafeBandComparisonLists SafeBandCorrespondence SafeBandProjectedAP SafeBandProjectedAge
open SafeBandComparisonAges SafeBandDisjointAge SafeBandRecurrence SafeBandListReduction TopSlice BinaryExtraction
open AlternatingWalks
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y T : Type v} {C : Chart A Y} {n : T → Nat}
variable (P : Scheme S n) (H : Atlas C T)
variable (M N : Model.{0,v,0} (copyLanguage P A))
variable {σ : Bool → Copy P}

/-- Parent equality is read from the projected label, not from an extra
    colour tag. -/
def ParentRead (c d : Copy P) (p : (copyLanguage P A).Colour c d) : Prop :=
  ∃ x : X c.1, ∃ y : X d.1,
    H.project (copyLabels P c) (copyLabels P d) x y = p ∧ SameParent C x y

theorem parent_read (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    {c d : Copy P} {x : X c.1} {y : X d.1} {p : (copyLanguage P A).Colour c d}
    (he : H.project (copyLabels P c) (copyLabels P d) x y = p) :
    ParentRead P H c d p ↔ SameParent C x y := by
  constructor
  · rintro ⟨x',y',he',hp⟩
    exact (H.match_parent (full_edge_transitive hom) (he'.trans he.symm)).mp hp
  · exact fun hp => ⟨x,y,he,hp⟩

/-- All the displayed site records admit one common actual fine lift. -/
theorem fine_site_lift (ha : ExactAge P H M) {m : Nat} (z : Fin m → Site M.Point σ) :
    ∃ w : Fin m → Site X (fun a => (σ a).1),
      ∀ i j a b, H.project (copyLabels P (σ a)) (copyLabels P (σ b)) (w i a) (w j b) =
        Read M.palette (z i) (z j) a b := by
  obtain ⟨g,_,_,hg⟩ := lift_assignment P H M ha (slots_finite σ m) (siteDisplay z)
  exact ⟨fun i a => g (σ a) (slot σ i a),fun i j a b => hg _ _ (slot σ i a) (slot σ j b)⟩

/-- Three equal forward cross-parent records would force the middle
    site's two roles to have the same parent. -/
theorem cross_parent_rectangle {s t : S} {x₀ x₁ : X s} {y₁ y₂ : X t}
    (h01 : SameParent C x₀ y₁) (h02 : SameParent C x₀ y₂) (h12 : SameParent C x₁ y₂) :
    SameParent C x₁ y₁ := by
  obtain ⟨q,hx,hy⟩ := h01
  obtain ⟨r,hx',hz⟩ := h02
  have he := Option.some.inj (hx.symm.trans hx')
  subst r
  obtain ⟨r,hu,hz'⟩ := h12
  have he' := Option.some.inj (hz.symm.trans hz')
  subst r
  exact ⟨q,hu,hy⟩

/-- For an off-parent site, all pairs in the constant forward triple
    satisfy the disjoint-parent restriction between different roles. -/
theorem no_cross_parent (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (ha : ExactAge P H M) {z : Fin 3 → Site M.Point σ} (hf : ForwardData M.palette z)
    (hoff : ∀ a b, a ≠ b → ¬ ParentRead P H (σ a) (σ b) (Read M.palette (z 0) (z 0) a b)) :
    ∀ i j a b, a ≠ b → ¬ ParentRead P H (σ a) (σ b) (Read M.palette (z i) (z j) a b) := by
  obtain ⟨w,hw⟩ := fine_site_lift P H M ha z
  have hforward (a b : Bool) (hab : a ≠ b) :
      ¬ ParentRead P H (σ a) (σ b) (Read M.palette (z 0) (z 1) a b) := by
    intro h
    have h01 := (parent_read P H hom (hw 0 1 a b)).mp h
    have h02 := (parent_read P H hom ((hw 0 2 a b).trans (hf.across 0 2 (by decide) a b))).mp h
    have h12 := (parent_read P H hom ((hw 1 2 a b).trans (hf.across 1 2 (by decide) a b))).mp h
    have h11 := cross_parent_rectangle h01 h02 h12
    exact hoff a b hab ((parent_read P H hom ((hw 1 1 a b).trans (hf.within 1 a b))).mpr h11)
  intro i j a b hab he
  rcases lt_trichotomy i j with hij|rfl|hji
  · exact hforward a b hab ((hf.across i j hij a b) ▸ he)
  · exact hoff a b hab ((hf.within i a b) ▸ he)
  · have h' := (parent_read P H hom (hw i j a b)).mp he
    obtain ⟨q,hx,hy⟩ := h'
    have he' := (parent_read P H hom (hw j i b a)).mpr ⟨q,hy,hx⟩
    exact hforward b a hab.symm ((hf.across j i hji b a) ▸ he')

/-- Exact projected diagrams witnessing any two sites of the forward
    triple can now enter the disjoint-parent comparison. -/
theorem offparent_allowed (B : OneBand P H)
    (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F) (ha : ExactAge P H M)
    {z : Fin 3 → Site M.Point σ} (hf : ForwardData M.palette z)
    (hs : ∀ a, B.active (σ a))
    (hoff : ∀ a b, a ≠ b → ¬ ParentRead P H (σ a) (σ b) (Read M.palette (z 0) (z 0) a b)) :
    SiteAllowed M (disjointMask P H B) z := by
  obtain ⟨w,hw⟩ := fine_site_lift P H M ha z
  intro i j a b
  refine ⟨hs a,hs b,w i a,w j b,hw i j a b,?_⟩
  intro hp
  by_cases hab : a = b
  · rw [hab]
  · exact (no_cross_parent P H M hom ha hf hoff i j a b hab
      ((parent_read P H hom (hw i j a b)).mpr hp)).elim

/-- The mask on a two-site display is inherited from the whole triple. -/
theorem allowed_subdisplay (R : Mask (L := copyLanguage P A)) {m k : Nat}
    {z : Fin m → Site M.Point σ} (h : SiteAllowed M R z) (f : Fin k → Fin m) :
    SiteAllowed M R (z ∘ f) := fun i j a b => h (f i) (f j) a b

end NspFormalization.SafeBandRetainedTransfer

namespace NspFormalization.SafeBandRetainedTransfer
open AgeExtensionSchedule SiteCyclicDiagram NativeSiteRecurrence SiteReturnRamsey
open SafeBandComparisonLists SafeBandCorrespondence SafeBandProjectedAP SafeBandProjectedAge
open SafeBandComparisonAges SafeBandDisjointAge SafeBandRecurrence SafeBandListReduction
open SafeBandSelectedLists SafeBandSelfDiagram SafeBandComparisonReturns TopSlice
open AlternatingWalks Cslib.Complexity
universe v
variable {K : Type} {L : Language.{0,0} K}
variable {τ : Bool → K}

section Forward
variable (M N : Model.{0,v,0} L)

/-- Read the Ramsey triple as an actual forward display. -/
theorem forward_display {u : Site M.Point τ} {p : PairRecord M.palette τ}
    (ht : ForwardTriple (record (A := M.palette) (u := u)) p) :
    ∃ z : Fin 3 → Site M.Point τ, ForwardData M.palette z ∧
      (∀ i a b, Read M.palette (z i) (z i) a b = Read M.palette u u a b) ∧
      (∀ a b, Read M.palette (z 0) (z 1) a b = p a b) := by
  obtain ⟨x,y,z,_,_,_,hxy,hyz,hxz⟩ := ht
  let f : Fin 3 → FixedSite M.palette u := fun i => if i = 0 then x else if i = 1 then y else z
  have hw (i : Fin 3) (a b : Bool) : Read M.palette (f i).val (f i).val a b = Read M.palette u u a b := (f i).property a b
  refine ⟨fun i => (f i).val,⟨fun i a b => (hw i a b).trans (hw 0 a b).symm,?_⟩,hw,?_⟩
  · intro i j hij a b
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl <;> try omega
    · rfl
    · simpa [f,record] using congrFun (congrFun (hxz.trans hxy.symm) a) b
    · simpa [f,record] using congrFun (congrFun (hyz.trans hxy.symm) a) b
  · intro a b
    simpa [f,record] using congrFun (congrFun hxy a) b

/-- A forward triple can be closed whenever its first two sites lie in
    a recurrent exact comparison. -/
theorem return_of_display (R : Mask (L := L)) (h : ExactRestriction M N R)
    (hre : ∀ v' : Site N.Point τ, PointRecurrence (NativeSiteRecurrence.act (A := N.palette) (u := v')))
    {u : Site M.Point τ} {p : PairRecord M.palette τ} {z : Fin 3 → Site M.Point τ}
    (hw : ∀ i a b, Read M.palette (z i) (z i) a b = Read M.palette u u a b)
    (hp : ∀ a b, Read M.palette (z 0) (z 1) a b = p a b)
    (ha : SiteAllowed M R (fun i : Fin 2 => if i = 0 then z 0 else z 1)) :
    SiteReturnRamsey.Returns (Orbital (record (A := M.palette) (u := u)) p) := by
  let x : FixedSite M.palette u := ⟨z 0,hw 0⟩
  let y : FixedSite M.palette u := ⟨z 1,hw 1⟩
  have he : record x y = p := funext fun a => funext fun b => hp a b
  rw [← he]
  exact return_of_pair M N R h hre x y ha

end Forward

section Native
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y T : Type v} {C : Chart A Y} {n : T → Nat}
variable (P : Scheme S n) (H : Atlas C T)
variable (M N : Model.{0,v,0} (copyLanguage P A))
variable {σ : Bool → Copy P}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
local instance sortFinite : Finite (Copy P) := copy_finite P
local instance paletteFinite (Q : Model.{0,v,0} (copyLanguage P A)) (c d : Copy P) : Finite (Q.palette.Colour c d) := projected_finite c.1 d.1
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (haM : ExactAge P H M)
variable (hM : ¬ NPHard (StandardNetwork.encoding M.palette) (StandardNetwork.problem M.palette))
variable (hret : RetainedRecurrent P H)
variable (hc : OrderCoherent H)
variable {u : Site M.Point σ}

include normal hom nonhard haM hM hret hc in
/-- A one-child-admitted pair has a positive return in the full model. -/
theorem visible_pair_return (B : OneBand P H) (haN : ExactVisibleAge P H B N)
    (count : Countable (Sigma N.Point)) (hh : ∀ F : Copy P → Type v, ExtendsFiniteIsomorphisms N.palette F)
    (x y : FixedSite M.palette u)
    (ha : SiteAllowed M (visibleMask P H B) (fun i : Fin 2 => if i = 0 then x.val else y.val)) :
    SiteReturnRamsey.Returns (Orbital (record (A := M.palette) (u := u)) (record x y)) :=
  return_of_pair M N (visibleMask P H B) (visible_exact P H B M N hom haM haN)
    (fun v' => visible_point_recurrence P H M N normal hom nonhard haM hM hret B haN hc count hh v') x y ha

variable [Finite T]
variable (G : AtlasGeometry H)
variable (hD : ∃ d : ∀ s, A.Colour s s, UniformInputs H d)

include normal hom nonhard haM hM hret hc G hD in
/-- In a disjoint-parent comparison every forward triple of an off-parent
    site has a return in the full projected model. -/
theorem disjoint_forward_return (B : OneBand P H) (haN : ExactDisjointAge P H B N)
    (count : Countable (Sigma N.Point)) (hh : ∀ F : Copy P → Type v, ExtendsFiniteIsomorphisms N.palette F)
    (hs : ∀ a, B.active (σ a))
    (hoff : ∀ a b, a ≠ b → ¬ ParentRead P H (σ a) (σ b) (Read M.palette u u a b))
    (p : PairRecord M.palette σ) (ht : ForwardTriple (record (A := M.palette) (u := u)) p) :
    SiteReturnRamsey.Returns (Orbital (record (A := M.palette) (u := u)) p) := by
  obtain ⟨z,hf,hw,hp⟩ := forward_display M ht
  have ha := offparent_allowed P H M B hom haM hf hs (fun a b hab => by rw [hw 0 a b]; exact hoff a b hab)
  apply return_of_display M N (disjointMask P H B) (disjoint_exact P H B M N hom haM haN)
    (fun v' => disjoint_point_recurrence P H M N normal hom nonhard haM hM hret B G haN hc hD count hh v') hw hp
  intro i j a b
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hi,hj,ite_true,ite_false] <;>
    first | exact ha 0 0 a b | exact ha 0 1 a b | exact ha 1 0 a b | exact ha 1 1 a b

include normal hom nonhard haM hM hret hc G hD in
/-- A selected comparison contains whole chosen sorts. Any fixed-site pair
    on those sorts can be transferred, including repeated roles. -/
theorem selected_pair_return (keep : Copy P → Prop) (hs : OnePerBand P H keep)
    (count : Countable (Sigma M.Point)) (hh : ∀ F : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette F)
    (hkeep : ∀ a, keep (σ a)) (x y : FixedSite M.palette u) :
    SiteReturnRamsey.Returns (Orbital (record (A := M.palette) (u := u)) (record x y)) :=
  return_of_pair M (selectedModel P M keep) (selectedMask P keep) (selected_exact P M keep)
    (fun v' => selected_point_recurrence P H M normal hom nonhard haM hM hret keep G hc hD hs count hh v')
    x y (fun _ _ a b => ⟨hkeep a,hkeep b⟩)

include normal hom nonhard haM hM hret hc G hD in
/-- All orbitals of an off-parent site recur in the full homogeneous model.
    Finite Ramsey is applied there, not to an arbitrary fine lift. -/
theorem disjoint_site_recurrence (B : OneBand P H) (haN : ExactDisjointAge P H B N)
    (count : Countable (Sigma N.Point)) (hh : ∀ F : Copy P → Type v, ExtendsFiniteIsomorphisms N.palette F)
    (hhM : ∀ F : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette F)
    (hs : ∀ a, B.active (σ a))
    (hoff : ∀ a b, a ≠ b → ¬ ParentRead P H (σ a) (σ b) (Read M.palette u u a b)) :
    PointRecurrence (NativeSiteRecurrence.act (A := M.palette) (u := u)) := by
  let (s t : Copy P) : Fintype (M.palette.Colour s t) := Fintype.ofFinite _
  let code (r : PairRecord M.palette σ) := (r false false,r false true,r true false,r true true)
  let : Finite (M.palette.Colour (σ false) (σ false) × M.palette.Colour (σ false) (σ true) ×
    M.palette.Colour (σ true) (σ false) × M.palette.Colour (σ true) (σ true)) := Finite.of_fintype _
  let : Finite (PairRecord M.palette σ) := Finite.of_injective code (by
    intro x y he
    funext a b
    cases a <;> cases b
    · exact congrArg Prod.fst he
    · exact congrArg (fun p => p.2.1) he
    · exact congrArg (fun p => p.2.2.1) he
    · exact congrArg (fun p => p.2.2.2) he)
  exact SiteReturnRamsey.point_recurrence (pair_data hhM u)
    (disjoint_forward_return P H M N normal hom nonhard haM hM hret hc G hD B haN count hh hs hoff)

include normal hom nonhard haM hM hret hc G hD in
/-- All orbitals on the selected roles recur, now in the full model. -/
theorem selected_site_recurrence (keep : Copy P → Prop) (hs : OnePerBand P H keep)
    (count : Countable (Sigma M.Point)) (hh : ∀ F : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette F)
    (hkeep : ∀ a, keep (σ a)) :
    PointRecurrence (NativeSiteRecurrence.act (A := M.palette) (u := u)) := by
  intro x y
  have h := pair_data hh u
  obtain ⟨m,hw⟩ := back_of_return h (selected_pair_return P H M normal hom nonhard haM hM hret hc G hD keep hs count hh hkeep x y)
    (show Orbital record (record x y) x y from rfl)
  exact ⟨m,hw.map id (fun a b hab => (orbital_iff h x y a b).mp hab)⟩

end Native
end NspFormalization.SafeBandRetainedTransfer
