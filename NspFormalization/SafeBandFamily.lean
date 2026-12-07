import NspFormalization.SafeBandProfiles

namespace NspFormalization.SafeBandFamily
open OrderPlacement OrderPlacement.LocalOrder SafeNativeRowCompiler
open SafeBandProfiles ExteriorProfiles ProfileNormalization ComponentRepair TwoBlockRepair
universe v a
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {W : S → Type v} {B : Type v}
variable (tag : Sigma W → Option B)

abbrev Frame (s : S) := {x : W s // tag ⟨s,x⟩ = none}
abbrev Block (b : B) (s : S) := {x : W s // tag ⟨s,x⟩ = some b}

/-- Split the entire finite variable family into the exterior and its
    selected child blocks, without deleting any unused variables. -/
def encode (s : S) (x : W s) : All (Frame tag) (Block tag) s :=
  match h : tag ⟨s,x⟩ with
  | none => .inl ⟨x,h⟩
  | some b => .inr ⟨b,⟨x,h⟩⟩

def decode (s : S) : All (Frame tag) (Block tag) s → W s
  | .inl x => x.val
  | .inr x => x.2.val

@[simp] theorem decode_encode (s : S) (x : W s) : decode tag s (encode tag s x) = x := by
  unfold encode
  split <;> rfl

@[simp] theorem encode_frame (s : S) (x : Frame tag s) : encode tag s x.val = .inl x := by
  rcases x with ⟨x,h⟩
  change encode tag s x = _
  unfold encode
  split
  · rfl
  · rename_i b he
    have H : (none : Option B) = some b := h.symm.trans he
    cases H

@[simp] theorem encode_block (b : B) (s : S) (x : Block tag b s) : encode tag s x.val = .inr ⟨b,x⟩ := by
  rcases x with ⟨x,h⟩
  change encode tag s x = _
  unfold encode
  split
  · rename_i he
    have H : some b = (none : Option B) := h.symm.trans he
    cases H
  · rename_i c he
    have hc : c = b := Option.some.inj (he.symm.trans h)
    subst c
    rfl

@[simp] theorem encode_decode (s : S) (x : All (Frame tag) (Block tag) s) : encode tag s (decode tag s x) = x := by
  cases x with
  | inl x => exact encode_frame tag s x
  | inr x => rcases x with ⟨b,x⟩; exact encode_block tag b s x

def split (w : Assignment W X) : Assignment (All (Frame tag) (Block tag)) X := fun s x => w s (decode tag s x)
def join (z : Assignment (All (Frame tag) (Block tag)) X) : Assignment W X := fun s x => z s (encode tag s x)

@[simp] theorem split_join (z : Assignment (All (Frame tag) (Block tag)) X) : split tag (join tag z) = z := by
  funext s x; simp [split,join]

@[simp] theorem join_split (w : Assignment W X) : join tag (split tag w) = w := by
  funext s x; simp [split,join]

@[simp] theorem join_frame (z : Assignment (All (Frame tag) (Block tag)) X) (s : S) (x : Frame tag s) :
    join tag z s x.val = z s (.inl x) := by simp [join]

@[simp] theorem join_block (z : Assignment (All (Frame tag) (Block tag)) X) (b : B) (s : S) (x : Block tag b s) :
    join tag z s x.val = z s (.inr ⟨b,x⟩) := by simp [join]

/-- The subfamilies inherit finiteness by injectivity of forgetting the
    partition; no bound on the actual model is imposed. -/
theorem finite_frame (hW : FiniteFamily W) : FiniteFamily (Frame tag) := by
  let : Finite (Sigma W) := hW.to_finite
  let : Finite (Sigma (Frame tag)) := Finite.of_injective (fun i : Sigma (Frame tag) => (⟨i.1,i.2.val⟩ : Sigma W)) (by
    rintro ⟨s,x⟩ ⟨t,y⟩ h
    have hs : s = t := congrArg Sigma.fst h
    subst t
    have he : x.val = y.val := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have hxy : x = y := Subtype.ext he
    subst y
    rfl)
  exact FiniteFamily.of_finite

theorem finite_block (hW : FiniteFamily W) (b : B) : FiniteFamily (Block tag b) := by
  let : Finite (Sigma W) := hW.to_finite
  let : Finite (Sigma (Block tag b)) := Finite.of_injective (fun i : Sigma (Block tag b) => (⟨i.1,i.2.val⟩ : Sigma W)) (by
    rintro ⟨s,x⟩ ⟨t,y⟩ h
    have hs : s = t := congrArg Sigma.fst h
    subst t
    have he : x.val = y.val := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have hxy : x = y := Subtype.ext he
    subst y
    rfl)
  exact FiniteFamily.of_finite

theorem finite_vertices (hW : FiniteFamily W) : FiniteFamily (Vertices (Block tag)) := by
  let : Finite (Sigma W) := hW.to_finite
  let : Finite (Sigma (Vertices (Block tag))) := Finite.of_injective (fun i : Sigma (Vertices (Block tag)) => (⟨i.1,i.2.2.val⟩ : Sigma W)) (by
    rintro ⟨s,b,x⟩ ⟨t,c,y⟩ h
    have hs : s = t := congrArg Sigma.fst h
    subst t
    have he : x.val = y.val := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have hb : b = c := Option.some.inj (x.property.symm.trans (he ▸ y.property))
    subst c
    have hxy : x = y := Subtype.ext he
    subst y
    rfl)
  exact FiniteFamily.of_finite

/-- Only different blocks in the same band are hidden. -/
def Hidden (band : B → Nat) (e : Edge W) : Prop :=
  ∃ b c, tag e.1 = some b ∧ tag e.2 = some c ∧ b ≠ c ∧ band b = band c

def edgeEncode (e : Edge W) : Edge (All (Frame tag) (Block tag)) :=
  (⟨e.1.1,encode tag e.1.1 e.1.2⟩,⟨e.2.1,encode tag e.2.1 e.2.2⟩)

theorem hidden_iff_encoded [LinearOrder B] (band : B → Nat) (e : Edge W) :
    bandLayout band (edgeEncode tag e) = some () ↔ Hidden tag band e := by
  rcases e with ⟨⟨s,x⟩,⟨t,y⟩⟩
  unfold edgeEncode
  cases hx : tag ⟨s,x⟩ with
  | none =>
    rw [encode_frame tag s ⟨x,hx⟩]
    simp [bandLayout,Hidden,hx]
  | some b =>
    rw [encode_block tag b s ⟨x,hx⟩]
    cases hy : tag ⟨t,y⟩ with
    | none =>
      rw [encode_frame tag t ⟨y,hy⟩]
      simp [bandLayout,Hidden,hy]
    | some c =>
      rw [encode_block tag c t ⟨y,hy⟩]
      simp [bandLayout,Hidden,hx,hy]

@[simp] theorem colour_split (w : Assignment W X) (e : Edge W) :
    colour (A := A) (split tag w) (edgeEncode tag e) = colour w e := by
  rcases e with ⟨⟨s,x⟩,⟨t,y⟩⟩
  simp [colour,split,edgeEncode]

@[simp] theorem colour_join (z : Assignment (All (Frame tag) (Block tag)) X) (e : Edge W) :
    colour (A := A) (join tag z) e = colour z (edgeEncode tag e) := rfl


section Family
open SafeComponentIndependence Cslib.Complexity
variable {K : Type v} {B : K → Type v} [∀ k, LinearOrder (B k)]
variable {J : K → S → Type v} {g : ∀ k, Assignment (J k) X}
variable {Q : K → Type a} [∀ k, LinearOrder (Q k)]
variable (L : ∀ k, LocalOrder A (g k) (Q k)) (D : ∀ k, DomainReader (L k))
variable (tags : ∀ k, Sigma W → Option (B k)) (bands : ∀ k, B k → Nat)

/-- The selected components are completely classified, with a prescribed
    strict order of the child blocks in every component. -/
def Good (w : Assignment W X) : Prop :=
  ∀ k, (∀ s x, tags k ⟨s,x⟩ = none → ¬ (L k).Domain s (w s x)) ∧
    ∃ val : B k → Q k, StrictMono val ∧ ∀ s x b, tags k ⟨s,x⟩ = some b →
      (L k).Domain s (w s x) ∧ (L k).value s (w s x) = val b

/-- The actual local normalization condition on the original indices. -/
def NormalAt (w : Assignment W X) (k : K) : Prop :=
  ∀ e, Hidden (tags k) (bands k) e → MaximalAt (exteriorRule (L k) (D k)) () (fun _ c => ∃ b : Bool, SignRealized (L k) b c) w e

/-- A local edit fixes every vertex outside its selected component. It
    preserves all nonhidden labels of that component and increases its
    hidden profiles. -/
structure Edit (w z : Assignment W X) (k : K) : Prop where
  fixed : ∀ s x, tags k ⟨s,x⟩ = none → z s x = w s x
  visible : ∀ e, ¬ Hidden (tags k) (bands k) e → colour (A := A) z e = colour w e
  hidden : ∀ e, Hidden (tags k) (bands k) e → (exteriorRule (L k) (D k)).Includes () (colour w e) (colour z e)

variable (hsep : ∀ k l, k ≠ l → ∀ s x, (L k).Domain s x → ¬ (L l).Domain s x)

section Local
variable [∀ k, DenselyOrdered (Q k)] [∀ k, NoMinOrder (Q k)] [∀ k, NoMaxOrder (Q k)]
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (ref : K → S) (P : ∀ k, Geometry (L k) (ref k))
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hJ : ∀ k, FiniteFamily (J k)) (hW : FiniteFamily W)
variable (hblocks : ∀ k b, ∃ i : Sigma W, tags k i = some b)

include P hn hh hno hJ hW hblocks hsep in
/-- Normalize one selected actual component over the entire remaining
    assignment. The new points still realize the classification in every
    other component, because their actual domains are disjoint. -/
theorem normalize_one (w : Assignment W X) (hw : Good L tags w) (k : K) :
    ∃ z, Good L tags z ∧ Edit L D tags bands w z k ∧ NormalAt L D tags bands z k := by
  let t := tags k
  let f : Assignment (All (Frame t) (Block t)) X := split t w
  let frame : Assignment (Frame t) X := fun s x => w s x.val
  have hgood : Eligible (L k) frame f := by
    obtain ⟨v,hv,hm⟩ := (hw k).2
    exact ⟨fun _ _ => rfl,v,hv,fun b s x => hm s x.val b x.property⟩
  have hext (s : S) (x : Frame t s) : ¬ (L k).Domain s (frame s x) := (hw k).1 s x.val x.property
  have hne (b : B k) : Nonempty (Sigma (Block t b)) := by
    obtain ⟨⟨s,x⟩,hx⟩ := hblocks k b
    exact ⟨⟨s,⟨x,hx⟩⟩⟩
  obtain ⟨y,hy,he,hm⟩ := normalize_of_nonhard (L k) (D k) (P k) hn hh hno (hJ k)
    (bands k) frame (finite_frame t hW) (finite_block t hW) (finite_vertices t hW) hne hext f hgood
  let z := join t y
  obtain ⟨hfix,val,hord,hdom⟩ := hy
  have fix (s : S) (x : W s) (hx : t ⟨s,x⟩ = none) : z s x = w s x := by
    exact (join_frame t y s ⟨x,hx⟩).trans (hfix s ⟨x,hx⟩)
  have dom (s : S) (x : W s) (b : B k) (hx : t ⟨s,x⟩ = some b) :
      (L k).Domain s (z s x) ∧ (L k).value s (z s x) = val b := by
    rw [show z s x = y s (.inr ⟨b,⟨x,hx⟩⟩) from join_block t y b s ⟨x,hx⟩]
    exact hdom b s ⟨x,hx⟩
  have good : Good L tags z := by
    intro l
    by_cases h : l = k
    · subst l
      exact ⟨fun s x hx => by rw [fix s x hx]; exact (hw k).1 s x hx,val,hord,dom⟩
    · have hkl : k ≠ l := Ne.symm h
      obtain ⟨vl,hl,hvl⟩ := (hw l).2
      refine ⟨?_,vl,hl,?_⟩
      · intro s x hx
        cases ht : t ⟨s,x⟩ with
        | none => rw [fix s x ht]; exact (hw l).1 s x hx
        | some b => exact hsep k l hkl s _ (dom s x b ht).1
      · intro s x b hx
        have ht : t ⟨s,x⟩ = none := by
          cases ht : t ⟨s,x⟩ with
          | none => rfl
          | some c =>
            obtain ⟨_,_,hv⟩ := (hw k).2
            exact (hsep k l hkl s _ (hv s x c ht).1 (hvl s x b hx).1).elim
        rw [fix s x ht]
        exact hvl s x b hx
  refine ⟨z,good,⟨fix,?_,?_⟩,?_⟩
  · intro e hn
    have hl : bandLayout (bands k) (edgeEncode t e) = none := by
      cases h : bandLayout (bands k) (edgeEncode t e) with
      | none => rfl
      | some u => cases u; exact (hn ((hidden_iff_encoded t (bands k) e).mp h)).elim
    rw [colour_join,← colour_split t w e]
    exact he.1 _ hl
  · intro e h
    rw [colour_join,← colour_split t w e]
    exact he.2 _ () ((hidden_iff_encoded t (bands k) e).mpr h)
  · intro e h c hc hi
    rw [colour_join] at hi ⊢
    exact hm _ () ((hidden_iff_encoded t (bands k) e).mpr h) c hc hi

end Local

/-- The extension relation preserves every globally visible fine colour
    and includes the old profile at every hidden pair, in its own factor. -/
def ExtendsFamily (w z : Assignment W X) : Prop :=
  (∀ e, (∀ k, ¬ Hidden (tags k) (bands k) e) → colour (A := A) z e = colour w e) ∧
  ∀ k e, Hidden (tags k) (bands k) e → (exteriorRule (L k) (D k)).Includes () (colour w e) (colour z e)

omit [∀ k, LinearOrder (B k)] in
theorem extendsFamily_refl (w : Assignment W X) : ExtendsFamily L D tags bands w w :=
  ⟨fun _ _ => rfl,fun k _ _ => (exteriorRule (L k) (D k)).includes_refl () _⟩

omit [∀ k, LinearOrder (B k)] in
theorem extendsFamily_trans {w z u : Assignment W X}
    (hz : ExtendsFamily L D tags bands w z) (hu : ExtendsFamily L D tags bands z u) :
    ExtendsFamily L D tags bands w u :=
  ⟨fun e h => (hu.1 e h).trans (hz.1 e h),fun k e h =>
    (exteriorRule (L k) (D k)).includes_trans () (hz.2 k e h) (hu.2 k e h)⟩

include hsep in
/-- Tags in another component force an actual vertex to be exterior to
    the one being normalized. This is derived from real domain disjointness. -/
theorem exterior_of_other {w : Assignment W X} (hw : Good L tags w)
    {k l : K} (hne : k ≠ l) (i : Sigma W) (b : B l) (h : tags l i = some b) : tags k i = none := by
  cases ht : tags k i with
  | none => rfl
  | some c =>
    obtain ⟨_,_,hk⟩ := (hw k).2
    obtain ⟨_,_,hl⟩ := (hw l).2
    exact (hsep k l hne i.1 _ (hk i.1 i.2 c ht).1 (hl i.1 i.2 b h).1).elim

include hsep in
theorem Edit.other_colour {w z : Assignment W X} {k l : K}
    (he : Edit L D tags bands w z k) (hw : Good L tags w) (hne : k ≠ l)
    (e : Edge W) (h : Hidden (tags l) (bands l) e) : colour (A := A) z e = colour w e := by
  obtain ⟨b,c,hb,hc,_,_⟩ := h
  unfold colour
  rw [he.fixed _ _ (exterior_of_other L tags hsep hw hne e.1 b hb),
    he.fixed _ _ (exterior_of_other L tags hsep hw hne e.2 c hc)]

include hsep in
theorem Edit.extendsFamily {w z : Assignment W X} {k : K}
    (he : Edit L D tags bands w z k) (hw : Good L tags w) : ExtendsFamily L D tags bands w z := by
  refine ⟨fun e h => he.visible e (h k),?_⟩
  intro l e h
  by_cases hl : l = k
  · subst l; exact he.hidden e h
  · rw [he.other_colour L D tags bands hsep hw (Ne.symm hl) e h]
    exact (exteriorRule (L l) (D l)).includes_refl () _

include hsep in
theorem Edit.other_normal {w z : Assignment W X} {k l : K}
    (he : Edit L D tags bands w z k) (hw : Good L tags w) (hne : k ≠ l)
    (hnorm : NormalAt L D tags bands w l) : NormalAt L D tags bands z l := by
  intro e h c hc hi
  have heq := he.other_colour L D tags bands hsep hw hne e h
  rw [heq] at hi ⊢
  exact hnorm e h c hc hi

section Global
variable [∀ k, DenselyOrdered (Q k)] [∀ k, NoMinOrder (Q k)] [∀ k, NoMaxOrder (Q k)]
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (ref : K → S) (P : ∀ k, Geometry (L k) (ref k))
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hJ : ∀ k, FiniteFamily (J k)) (hW : FiniteFamily W)
variable (hblocks : ∀ k b, ∃ i : Sigma W, tags k i = some b)

include P hn hh hno hJ hW hblocks hsep in
/-- Normalization across a finite list of actual components. The
    previously normalized components are retained exactly at each step. -/
theorem normalize_list (ks : List K) (w : Assignment W X) (hw : Good L tags w) :
    ∃ z, Good L tags z ∧ ExtendsFamily L D tags bands w z ∧
      ∀ k ∈ ks, NormalAt L D tags bands z k := by
  induction ks with
  | nil => exact ⟨w,hw,extendsFamily_refl L D tags bands w,by simp⟩
  | cons k ks ih =>
    obtain ⟨y,hy,he,hprev⟩ := ih
    obtain ⟨z,hz,hed,hnorm⟩ := normalize_one L D tags bands hsep ref P hn hh hno hJ hW hblocks y hy k
    refine ⟨z,hz,extendsFamily_trans L D tags bands he (hed.extendsFamily L D tags bands hsep hy),?_⟩
    intro l hl
    by_cases h : l = k
    · subst l; exact hnorm
    · exact hed.other_normal L D tags bands hsep hy (Ne.symm h) (hprev l ((List.mem_cons.mp hl).resolve_left h))

include P hn hh hno hJ hW hblocks hsep in
/-- Actual simultaneous normalization of a finite family. No abstract
    global repair oracle is needed. -/
theorem normalize_family [Finite K] (w : Assignment W X) (hw : Good L tags w) :
    ∃ z, Good L tags z ∧ ExtendsFamily L D tags bands w z ∧
      ∀ k, NormalAt L D tags bands z k := by
  classical
  let : Fintype K := Fintype.ofFinite _
  obtain ⟨z,hz,he,hnorm⟩ := normalize_list L D tags bands hsep ref P hn hh hno hJ hW hblocks
    (Finset.univ : Finset K).toList w hw
  exact ⟨z,hz,he,fun k => hnorm k (by simp)⟩

end Global

end Family

end NspFormalization.SafeBandFamily
