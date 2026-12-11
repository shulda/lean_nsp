import NspFormalization.HierarchicalCopiedAge

set_option maxHeartbeats 300000

namespace NspFormalization.ProjectedDuplicatedCopies
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels Lift imagePoint imagePoint_surj embOfColours)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
section Reindex
variable {T : Type v} {n : T → Nat} (P : Scheme S n)
variable {m : S → Nat} (f : ∀ s, Fin (m s) → Fin (P.count s))

/-- Pull back all band labels along an arbitrary map of formal copies. -/
def scheme : Scheme S n := ⟨m,fun k s i => P.tag k s (f s i)⟩

local notation "Q" => scheme P f

def forget (c : Copy Q) : Copy P := ⟨c.1,f c.1 c.2⟩

/-- The pullback copies are literal aliases of the original carriers. -/
abbrev model (M : Model.{0,v,0} (copyLanguage P A)) : Model.{0,v,0} (copyLanguage Q A) where
  Point c := M.Point (forget P f c)
  colour c d x y := M.colour (forget P f c) (forget P f d) x y
  identity_iff c x y := M.identity_iff (forget P f c) x y
  converse c d x y := M.converse (forget P f c) (forget P f d) x y

/-- Regroup finite displays, retaining every occurrence of each copied sort. -/
def Group (J : Copy Q → Type v) (c : Copy P) := Σ q : {q : Copy Q // forget P f q = c}, J q.val

def pack {J : Copy Q → Type v} (q : Copy Q) (j : J q) : Group P f J (forget P f q) := ⟨⟨q,rfl⟩,j⟩

theorem group_finite {J : Copy Q → Type v} (hJ : FiniteFamily J) : FiniteFamily (Group P f J) := by
  let : Finite (Sigma J) := hJ.to_finite
  let : Finite (Sigma (Group P f J)) := Finite.of_surjective
    (fun p : Sigma J => (⟨forget P f p.1,pack P f p.1 p.2⟩ : Sigma (Group P f J))) (by
      rintro ⟨c,⟨⟨q,hq⟩,j⟩⟩
      subst c
      exact ⟨⟨q,j⟩,rfl⟩)
  exact FiniteFamily.of_finite

/-- Group an arbitrary dependent assignment along the copy map. -/
def group {J : Copy Q → Type v} {Y : Copy P → Type v}
    (a : ∀ c, J c → Y (forget P f c)) : Assignment (Group P f J) Y :=
  fun _ j => j.1.property ▸ a j.1.val j.2

@[simp] theorem group_pack {J : Copy Q → Type v} {Y : Copy P → Type v}
    (a : ∀ c, J c → Y (forget P f c)) (q : Copy Q) (j : J q) :
    group P f a (forget P f q) (pack P f q j) = a q j := rfl

variable (M : Model.{0,v,0} (copyLanguage P A))

/-- Each original automorphism acts on all aliases of a sort simultaneously. -/
def liftAction (g : Relabelling M.palette) : Relabelling (model P f M).palette where
  forward c := g.forward (forget P f c)
  backward c := g.backward (forget P f c)
  backward_forward c := g.backward_forward (forget P f c)
  forward_backward c := g.forward_backward (forget P f c)
  preserves c d := g.preserves (forget P f c) (forget P f d)

/-- Homogeneity of the pullback is genuine: group an entire finite diagram
    in the original sorts, including repeated points across aliases. -/
theorem homogeneous (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
    (J : Copy Q → Type v) : ExtendsFiniteIsomorphisms (model P f M).palette J := by
  intro hJ a b _ _ hcol
  let a' := group P f (Y := M.Point) a
  let b' := group P f (Y := M.Point) b
  have hcol' : ∀ c d i j, M.colour c d (a' c i) (a' d j) = M.colour c d (b' c i) (b' d j) := by
    rintro c d ⟨⟨q,hq⟩,i⟩ ⟨⟨r,hr⟩,j⟩
    subst c
    subst d
    exact hcol q r i j
  obtain ⟨g,hg⟩ := relocates_of_homogeneous homM (group_finite P f hJ) a' b' hcol'
  exact ⟨liftAction P f M g,fun c i => hg (forget P f c) (pack P f c i)⟩

/-- The diagonal colour detects equality also between aliases of one copy. -/
theorem alias_eq_iff {c d : Copy P} (h : c = d)
    {x z : M.Point c} {y w : M.Point d}
    (hc : M.colour c d x y = M.colour c d z w) :
    cast (congrArg M.Point h) x = y ↔ cast (congrArg M.Point h) z = w := by
  subst d
  exact ((M.identity_iff c x y).symm.trans (by rw [hc])).trans (M.identity_iff c z w)

/-- Even an arbitrary automorphism of the duplicated structure must agree
    on copies of the same original carrier. -/
theorem synchronized (g : Relabelling (model P f M).palette) (c d : Copy Q)
    (h : forget P f c = forget P f d) (x : M.Point (forget P f c)) :
    cast (congrArg M.Point h) (g.forward c x) =
      g.forward d (cast (congrArg M.Point h) x) := by
  exact (alias_eq_iff P M h (g.preserves c d x (cast (congrArg M.Point h) x))).mpr rfl

private theorem colour_transport {c d c' d' : Copy P} (hc : c = c') (hd : d = d')
    {x z : M.Point c} {y w : M.Point d}
    (he : M.colour c d x y = M.colour c d z w) :
    M.colour c' d' (cast (congrArg M.Point hc) x) (cast (congrArg M.Point hd) y) =
      M.colour c' d' (cast (congrArg M.Point hc) z) (cast (congrArg M.Point hd) w) := by
  subst c'
  subst d'
  exact he

/-- A section of the copy map recovers an original automorphism. -/
def restrictAction (g : Relabelling (model P f M).palette)
    (sec : Copy P → Copy Q) (hs : ∀ c, forget P f (sec c) = c) : Relabelling M.palette where
  forward c x := cast (congrArg M.Point (hs c))
    (g.forward (sec c) (cast (congrArg M.Point (hs c).symm) x))
  backward c x := cast (congrArg M.Point (hs c))
    (g.backward (sec c) (cast (congrArg M.Point (hs c).symm) x))
  backward_forward c x := by simp [cast_cast,g.backward_forward]
  forward_backward c x := by simp [cast_cast,g.forward_backward]
  preserves c d x y := by
    have he := g.preserves (sec c) (sec d) (cast (congrArg M.Point (hs c).symm) x)
      (cast (congrArg M.Point (hs d).symm) y)
    have he' := colour_transport P M (hs c) (hs d) he
    simpa [Model.palette,cast_cast] using he'

/-- The recovered automorphism acts on every copy exactly as the given
    automorphism did, independently of the choice of section. -/
theorem lift_restrict_forward (g : Relabelling (model P f M).palette)
    (sec : Copy P → Copy Q) (hs : ∀ c, forget P f (sec c) = c)
    (c : Copy Q) (x : M.Point (forget P f c)) :
    (liftAction P f M (restrictAction P f M g sec hs)).forward c x = g.forward c x := by
  have he := synchronized P f M g (sec (forget P f c)) c (hs (forget P f c))
    (cast (congrArg M.Point (hs (forget P f c)).symm) x)
  simpa [liftAction,restrictAction,cast_cast] using he

end Reindex

section Double
variable {T : Type v} {n : T → Nat} (P : Scheme S n)

/-- Two formal names for every copy, both carrying exactly its band labels. -/
def fold (s : S) : Fin (P.count s + P.count s) → Fin (P.count s) :=
  Fin.addCases id id

abbrev doubled := scheme P (fold P)

def left (c : Copy P) : Copy (doubled P) := ⟨c.1,Fin.castAdd (P.count c.1) c.2⟩
def right (c : Copy P) : Copy (doubled P) := ⟨c.1,Fin.natAdd (P.count c.1) c.2⟩

@[simp] theorem forget_left (c : Copy P) : forget P (fold P) (left P c) = c := by
  rcases c with ⟨s,i⟩
  simp [forget,left,fold]

@[simp] theorem forget_right (c : Copy P) : forget P (fold P) (right P c) = c := by
  rcases c with ⟨s,i⟩
  change (⟨s,Fin.addCases id id (Fin.natAdd (P.count s) i)⟩ : Copy P) = ⟨s,i⟩
  rw [Fin.addCases_right]
  rfl


theorem left_ne_right (c : Copy P) : left P c ≠ right P c := by
  intro he
  have hv := congrArg (fun q : Copy (doubled P) => q.2.val) he
  change c.2.val = P.count c.1 + c.2.val at hv
  have h := c.2.isLt
  omega

end Double

variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable {m : S → Nat} (f : ∀ s, Fin (m s) → Fin (P.count s))

local notation "Q" => scheme P f
variable (M : Model.{0,v,0} (copyLanguage P A))

/-- Every finite pullback display lifts, even when different formal copies
    contain the same actual point. -/
theorem lift_display (ha : ExactAge H P M) {J : Copy Q → Type v} (hJ : FiniteFamily J)
    (a : Assignment J (model P f M).Point) :
    ∃ b : Lift (X := X) Q J, Valid H Q b ∧ Maximal H Q b ∧
      ∀ c d i j, pairProject H (copyLabels Q c) (copyLabels Q d) (b c i) (b d j) =
        (model P f M).colour c d (a c i) (a d j) := by
  obtain ⟨b,hv,hm,hcol⟩ := lift_assignment H P M ha (group_finite P f hJ)
    (group P f (Y := M.Point) a)
  let b' : Lift (X := X) Q J := fun c i => b (forget P f c) (pack P f c i)
  have hg : Valid H Q b' ∧ Maximal H Q b' := (good_iff H Q b').mpr (fun c d i j =>
    (good_iff H P b).mp ⟨hv,hm⟩ (forget P f c) (forget P f d) (pack P f c i) (pack P f d j))
  exact ⟨b',hg.1,hg.2,fun c d i j => hcol (forget P f c) (forget P f d) (pack P f c i) (pack P f d j)⟩

/-- Conversely any actual finite valid maximal diagram on the aliases is
    realized on the same original carriers, with all equalities retained. -/
theorem realize_display (ha : ExactAge H P M) {J : Copy Q → Type v} (hJ : FiniteFamily J)
    (b : Lift (X := X) Q J) (hv : Valid H Q b) (hm : Maximal H Q b) :
    ∃ a : Assignment J (model P f M).Point, ∀ c d i j,
      (model P f M).colour c d (a c i) (a d j) =
        pairProject H (copyLabels Q c) (copyLabels Q d) (b c i) (b d j) := by
  let b' : Lift (X := X) P (Group P f J) := group P f (Y := fun c => X c.1) b
  have hg : Valid H P b' ∧ Maximal H P b' := (good_iff H P b').mpr (by
    rintro c d ⟨⟨q,hq⟩,i⟩ ⟨⟨r,hr⟩,j⟩
    subst c
    subst d
    exact (good_iff H Q b).mp ⟨hv,hm⟩ q r i j)
  obtain ⟨a,hcol⟩ := realize_assignment H P M ha (group_finite P f hJ) b' hg.1 hg.2
  exact ⟨fun c i => a (forget P f c) (pack P f c i),fun c d i j =>
    hcol (forget P f c) (forget P f d) (pack P f c i) (pack P f d j)⟩

/-- Repeated copy labels preserve the exact finite age, not just its pairwise
    or triangular restrictions. -/
theorem exact_age (ha : ExactAge H P M) : ExactAge H Q (model P f M) := by
  intro B hB
  constructor
  · rintro ⟨e⟩
    obtain ⟨b,hv,hm,hcol⟩ := lift_display H P f M ha hB e.map
    let F := imageIndex H Q b hB hv hm
    let i : Emb B (HierarchicalCopiedAge.model H Q F) :=
      embOfColours Q (imagePoint Q b hB) (fun c d x y => (hcol c d x y).trans (e.preserves c d x y))
    exact ⟨F,⟨⟨i,imagePoint_surj Q b hB⟩⟩⟩
  · rintro ⟨F,⟨e⟩⟩
    obtain ⟨a,hcol⟩ := realize_display H P f M ha (model_finite H Q F)
      (SafeBandProjectedAge.read Q F.val) F.property.1 F.property.2
    exact ⟨e.emb.trans (embOfColours Q a hcol)⟩


end NspFormalization.ProjectedDuplicatedCopies
