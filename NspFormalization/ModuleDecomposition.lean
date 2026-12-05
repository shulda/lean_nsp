import NspFormalization.StrongModules

namespace NspFormalization.ModuleDecomposition
open StrongModules
universe u w
variable {α : Type u} {K : Type w} (col : α → α → K)

/-- The ordered pair of directed colours avoids assumptions on unused colours. -/
def sig (x y : α) : K × K := (col x y, col y x)

@[simp] theorem sig_swap (x y : α) : (sig col x y).swap = sig col y x := rfl

theorem module_sig {A : Set α} (h : Module col A) {x y z : α}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∉ A) : sig col x z = sig col y z :=
  Prod.ext (h x y hx hy z hz).1 (h x y hx hy z hz).2

theorem module_union {A B : Set α} (hA : Module col A) (hB : Module col B)
    (hm : ∃ x, x ∈ A ∧ x ∈ B) : Module col (A ∪ B) := by
  obtain ⟨o,hoA,hoB⟩ := hm
  intro x y hx hy z hz
  have hzA : z ∉ A := fun h => hz (Or.inl h)
  have hzB : z ∉ B := fun h => hz (Or.inr h)
  have aux (x : α) (hx : x ∈ A ∪ B) : sig col x z = sig col o z := by
    rcases hx with hx|hx
    · exact module_sig col hA hx hoA hzA
    · exact module_sig col hB hx hoB hzB
  exact ⟨congrArg Prod.fst ((aux x hx).trans (aux y hy).symm),
    congrArg Prod.snd ((aux x hx).trans (aux y hy).symm)⟩

/-- All three Boolean regions of an overlap are nonempty. -/
def Overlap (A B : Set α) : Prop :=
  (∃ x, x ∈ A \ B) ∧ (∃ x, x ∈ A ∩ B) ∧ (∃ x, x ∈ B \ A)

theorem overlap_symm {A B : Set α} (h : Overlap A B) : Overlap B A := by
  obtain ⟨h₁,⟨o,ho,ho'⟩,h₃⟩ := h
  exact ⟨h₃,⟨o,ho',ho⟩,h₁⟩

/-- An overlap has one ordered signature on the three pairs of regions. -/
theorem overlap_sig {A B : Set α} (hA : Module col A) (hB : Module col B)
    {a b c : α} (ha : a ∈ A \ B) (hb : b ∈ A ∩ B) (hc : c ∈ B \ A) :
    sig col a b = sig col a c ∧ sig col b c = sig col a c := by
  exact ⟨congrArg Prod.swap (module_sig col hB hb.2 hc.1 ha.2),
    module_sig col hA hb.1 ha.1 hc.2⟩

theorem overlap_cross {A B : Set α} (hA : Module col A) (hB : Module col B)
    {a c x y : α} (ha : a ∈ A \ B) (hc : c ∈ B \ A)
    (hx : x ∈ A \ B) (hy : y ∈ B \ A) : sig col x y = sig col a c := by
  exact (module_sig col hA hx.1 ha.1 hy.2).trans
    (congrArg Prod.swap (module_sig col hB hy.1 hc.1 ha.2))

def Label (p q : K × K) : Prop := q = p ∨ q = p.swap

theorem label_swap {p q : K × K} (h : Label p q) : Label p q.swap := by
  rcases h with rfl|rfl
  · exact Or.inr rfl
  · exact Or.inl (Prod.swap_swap p)

/-- A labelled overlap is independent of which module is named first. -/
def Link (A B : Set α) : Prop := Module col A ∧ Module col B ∧ Overlap A B

def Labelled (p : K × K) (A B : Set α) : Prop := Link col A B ∧
  ∀ x y, x ∈ A \ B → y ∈ B \ A → Label p (sig col x y)

theorem link_symm {A B : Set α} (h : Link col A B) : Link col B A :=
  ⟨h.2.1,h.1,overlap_symm h.2.2⟩

theorem labelled_symm {p : K × K} {A B : Set α} (h : Labelled col p A B) :
    Labelled col p B A := by
  refine ⟨link_symm col h.1,?_⟩
  intro x y hx hy
  exact label_swap (h.2 y x hy hx)

theorem labelled_split {p : K × K} {A B : Set α} (h : Labelled col p A B)
    {x y : α} (hx : x ∈ A) (hy : y ∈ A) (hs : x ∈ B ↔ y ∉ B) :
    Label p (sig col x y) := by
  classical
  obtain ⟨c,hc⟩ := h.1.2.2.2.2
  by_cases hxb : x ∈ B
  · have hyb := hs.mp hxb
    have he := (overlap_sig col h.1.1 h.1.2.1 ⟨hy,hyb⟩ ⟨hx,hxb⟩ hc).1
    exact label_swap (he ▸ h.2 y c ⟨hy,hyb⟩ hc)
  · have hyb : y ∈ B := by by_contra hn; exact hxb (hs.mpr hn)
    have he := (overlap_sig col h.1.1 h.1.2.1 ⟨hx,hxb⟩ ⟨hy,hyb⟩ hc).1
    exact he ▸ h.2 x c ⟨hx,hxb⟩ hc

/-- Two nontrivial bipartitions of the same set split a common pair. -/
theorem common_split {A B C : Set α}
    (h₁ : ∃ x, x ∈ A ∩ B) (h₂ : ∃ x, x ∈ A \ B)
    (h₃ : ∃ x, x ∈ A ∩ C) (h₄ : ∃ x, x ∈ A \ C) :
    ∃ x y, x ∈ A ∧ y ∈ A ∧ (x ∈ B ↔ y ∉ B) ∧ (x ∈ C ↔ y ∉ C) := by
  classical
  obtain ⟨a,ha,hab⟩ := h₁
  obtain ⟨b,hb,hbb⟩ := h₂
  by_cases hac : a ∈ C <;> by_cases hbc : b ∈ C
  · obtain ⟨c,hc,hcc⟩ := h₄
    by_cases hcb : c ∈ B
    · exact ⟨b,c,hb,hc,by simp [hbb,hcb],by simp [hbc,hcc]⟩
    · exact ⟨a,c,ha,hc,by simp [hab,hcb],by simp [hac,hcc]⟩
  · exact ⟨a,b,ha,hb,by simp [hab,hbb],by simp [hac,hbc]⟩
  · exact ⟨a,b,ha,hb,by simp [hab,hbb],by simp [hac,hbc]⟩
  · obtain ⟨c,hc,hcc⟩ := h₃
    by_cases hcb : c ∈ B
    · exact ⟨b,c,hb,hc,by simp [hbb,hcb],by simp [hbc,hcc]⟩
    · exact ⟨a,c,ha,hc,by simp [hab,hcb],by simp [hac,hcc]⟩

/-- The unordered signature of an overlap propagates through the next overlap. -/
theorem propagate {p : K × K} {A B C : Set α} (h : Labelled col p A B)
    (hBC : Link col B C) : Labelled col p B C := by
  classical
  have hBA := labelled_symm col h
  obtain ⟨x,y,hx,hy,hsA,hsC⟩ := common_split hBA.1.2.2.2.1 hBA.1.2.2.1 hBC.2.2.2.1 hBC.2.2.1
  have hp := labelled_split col hBA hx hy hsA
  refine ⟨hBC,?_⟩
  intro a c ha hc
  by_cases hxc : x ∈ C
  · have hyc := hsC.mp hxc
    have he := (overlap_sig col hBC.1 hBC.2.1 ⟨hy,hyc⟩ ⟨hx,hxc⟩ hc).1
    have he' := overlap_cross col hBC.1 hBC.2.1 ⟨hy,hyc⟩ hc ha hc
    exact he' ▸ he ▸ label_swap hp
  · have hyc : y ∈ C := by by_contra hn; exact hxc (hsC.mpr hn)
    have he := (overlap_sig col hBC.1 hBC.2.1 ⟨hx,hxc⟩ ⟨hy,hyc⟩ hc).1
    have he' := overlap_cross col hBC.1 hBC.2.1 ⟨hx,hxc⟩ hc ha hc
    exact he' ▸ he ▸ hp

abbrev Connected (A B : Set α) := Relation.ReflTransGen (Link col) A B

theorem connected_symm {A B : Set α} (h : Connected col A B) : Connected col B A := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head (link_symm col h) ih

theorem connected_module {A B : Set α} (hA : Module col A) (h : Connected col A B) : Module col B := by
  cases h with
  | refl => exact hA
  | tail _ h => exact h.2.1

theorem component_label {p : K × K} {A B : Set α} (h : Labelled col p A B)
    {C D : Set α} (hC : Connected col A C) (hCD : Link col C D) : Labelled col p C D := by
  induction hC generalizing D with
  | refl => exact propagate col (labelled_symm col h) hCD
  | tail _ h' ih => exact propagate col (ih h') hCD

/-- A finite enlargement starts with the overlapping pair and adds modules
    incident with a previously covered member of the overlap component. -/
inductive Grow (A B : Set α) : Set α → Prop
  | start : Grow A B (A ∪ B)
  | add {U C D : Set α} : Grow A B U → Connected col A D → D ⊆ U →
      Link col D C → Grow A B (U ∪ C)

def component (A : Set α) : Set α := {x | ∃ D, Connected col A D ∧ x ∈ D}

theorem grow_contains {A B U : Set α} (h : Grow col A B U) : A ⊆ U ∧ B ⊆ U := by
  induction h with
  | start => exact ⟨fun _ h => Or.inl h,fun _ h => Or.inr h⟩
  | add _ _ _ _ ih => exact ⟨fun _ h => Or.inl (ih.1 h),fun _ h => Or.inl (ih.2 h)⟩

theorem grow_module {A B U : Set α} (hAB : Link col A B) (h : Grow col A B U) : Module col U := by
  induction h with
  | start => exact module_union col hAB.1 hAB.2.1 hAB.2.2.2.1
  | add _ _ hsub hDC ih =>
    obtain ⟨o,ho,ho'⟩ := hDC.2.2.2.1
    exact module_union col ih hDC.2.1 ⟨o,hsub ho,ho'⟩

theorem grow_component {A B U : Set α} (hAB : Link col A B) (h : Grow col A B U) : U ⊆ component col A := by
  induction h with
  | start =>
    intro x hx
    rcases hx with hx|hx
    · exact ⟨A,.refl,hx⟩
    · exact ⟨B,.single hAB,hx⟩
  | add _ hD _ hDC ih =>
    intro x hx
    rcases hx with hx|hx
    · exact ih hx
    · exact ⟨_,hD.tail hDC,hx⟩

/-- Any member of the component can be included in an existing enlargement. -/
theorem grow_include {A B U D : Set α} (h : Grow col A B U) (hD : Connected col A D) :
    ∃ V, Grow col A B V ∧ U ⊆ V ∧ D ⊆ V := by
  induction hD with
  | refl => exact ⟨U,h,fun _ hx => hx,(grow_contains col h).1⟩
  | tail h' hDC ih =>
    obtain ⟨V,hV,hUV,hDV⟩ := ih
    exact ⟨_,.add hV h' hDV hDC,fun _ hx => Or.inl (hUV hx),fun _ hx => Or.inr hx⟩

theorem grow_include_point {A B U : Set α} (h : Grow col A B U) {x : α}
    (hx : x ∈ component col A) : ∃ V, Grow col A B V ∧ U ⊆ V ∧ x ∈ V := by
  obtain ⟨D,hD,hx⟩ := hx
  obtain ⟨V,hV,hUV,hDV⟩ := grow_include col h hD
  exact ⟨V,hV,hUV,hDV hx⟩

theorem component_module {A B : Set α} (hAB : Link col A B) : Module col (component col A) := by
  intro x y hx hy z hz
  obtain ⟨U,hU,_,hxU⟩ := grow_include_point col (Grow.start : Grow col A B _) hx
  obtain ⟨V,hV,hUV,hyV⟩ := grow_include_point col hU hy
  exact grow_module col hAB hV x y (hUV hxU) hyV z (fun he => hz (grow_component col hAB hV he))

theorem component_strong {A B : Set α} (hAB : Link col A B) : Strong col (component col A) := by
  classical
  refine ⟨component_module col hAB,?_⟩
  intro D hD hm
  by_contra hn
  obtain ⟨hn₁,hn₂⟩ := not_or.mp hn
  obtain ⟨x,hx,hxD⟩ := hm
  obtain ⟨C,hC,hxC⟩ := hx
  obtain ⟨z,hzD,hz⟩ := Set.not_subset.mp hn₂
  have contains (E : Set α) (hE : Connected col A E) (hm : ∃ x, x ∈ E ∧ x ∈ D) : E ⊆ D := by
    by_contra he
    obtain ⟨x,hx,hnx⟩ := Set.not_subset.mp he
    have hl : Link col E D := ⟨connected_module col hAB.1 hE,hD,⟨x,hx,hnx⟩,hm,⟨z,hzD,fun hzE => hz ⟨E,hE,hzE⟩⟩⟩
    exact hz ⟨D,hE.tail hl,hzD⟩
  have hCD := contains C hC ⟨x,hxC,hxD⟩
  have all (E : Set α) (hE : Connected col A E) : E ⊆ D := by
    have hCE := (connected_symm col hC).trans hE
    induction hCE with
    | refl => exact hCD
    | tail h' hl ih =>
      obtain ⟨o,ho,ho'⟩ := hl.2.2.2.1
      exact contains _ (hC.trans (h'.tail hl)) ⟨o,ho',ih (hC.trans h') ho⟩
  obtain ⟨y,⟨E,hE,hy⟩,hny⟩ := Set.not_subset.mp hn₁
  exact hny (all E hE hy)

/-- A directed edge avoids the distinguished ordered signature. -/
def Edge (p : K × K) (x y : α) : Prop := x ≠ y ∧ sig col x y ≠ p

abbrev Path (p : K × K) (x y : α) := Relation.ReflTransGen (Edge col p) x y

abbrev PathIn (p : K × K) (U : Set α) (x y : α) :=
  Relation.ReflTransGen (fun a b => a ∈ U ∧ b ∈ U ∧ Edge col p a b) x y

/-- Cross-edges at an enlargement all have the same signature in the
    appropriate orientation. Thus one direction has no permitted edges. -/
theorem grow_cross {p : K × K} {A B U C D : Set α} (hAB : Labelled col p A B)
    (hU : Grow col A B U) (hD : Connected col A D) (hsub : D ⊆ U)
    (hDC : Link col D C) (hnew : ∃ c, c ∈ C \ U) :
    (∀ x y, x ∈ U → y ∈ C \ U → sig col x y = p) ∨
    (∀ x y, x ∈ U → y ∈ C \ U → sig col y x = p) := by
  obtain ⟨c,hc⟩ := hnew
  obtain ⟨d,hd⟩ := hDC.2.2.1
  have hcl : c ∈ C \ D := ⟨hc.1,fun h => hc.2 (hsub h)⟩
  have he (x y : α) (hx : x ∈ U) (hy : y ∈ C \ U) : sig col x y = sig col d c := by
    exact (module_sig col (grow_module col hAB.1 hU) hx (hsub hd.1) hy.2).trans
      (congrArg Prod.swap (module_sig col hDC.2.1 hy.1 hc.1 hd.2))
  rcases (component_label col hAB hD hDC).2 d c hd hcl with hp|hp
  · exact Or.inl (fun x y hx hy => (he x y hx hy).trans hp)
  · right
    intro x y hx hy
    exact (congrArg Prod.swap ((he x y hx hy).trans hp)).trans (Prod.swap_swap p)

/-- A path starting inside a set stays there when no edge can leave it. -/
theorem pathIn_closed_forward {p : K × K} {U V : Set α} {x y : α}
    (h : PathIn col p V x y) (hx : x ∈ U)
    (hclose : ∀ a b, a ∈ U → b ∈ V → Edge col p a b → b ∈ U) :
    y ∈ U ∧ PathIn col p U x y := by
  induction h with
  | refl => exact ⟨hx,.refl⟩
  | tail _ he ih =>
    have hb := hclose _ _ ih.1 he.2.1 he.2.2
    exact ⟨hb,ih.2.tail ⟨ih.1,hb,he.2.2⟩⟩

/-- The dual statement when no edge can enter a set. -/
theorem pathIn_closed_backward {p : K × K} {U V : Set α} {x y : α}
    (h : PathIn col p V x y) (hy : y ∈ U)
    (hclose : ∀ a b, a ∈ V → b ∈ U → Edge col p a b → a ∈ U) :
    x ∈ U ∧ PathIn col p U x y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨hy,.refl⟩
  | head he _ ih =>
    have ha := hclose _ _ he.1 ih.1 he.2.2
    exact ⟨ha,.head ⟨ha,ih.1,he.2.2⟩ ih.2⟩

theorem grow_path_back {p : K × K} {A B U C D : Set α} (hAB : Labelled col p A B)
    (hU : Grow col A B U) (hD : Connected col A D) (hsub : D ⊆ U)
    (hDC : Link col D C) {x y : α} (hx : x ∈ U) (hy : y ∈ U)
    (h : PathIn col p (U ∪ C) x y) : PathIn col p U x y := by
  classical
  by_cases hn : ∃ c, c ∈ C \ U
  · rcases grow_cross col hAB hU hD hsub hDC hn with hf|hb
    · refine (pathIn_closed_forward col h hx ?_).2
      intro a b ha hb he
      by_contra hnb
      rcases hb with hb|hb
      · exact hnb hb
      · exact he.2 (hf a b ha ⟨hb,hnb⟩)
    · refine (pathIn_closed_backward col h hy ?_).2
      intro a b ha hb' he
      by_contra hna
      rcases ha with ha|ha
      · exact hna ha
      · exact he.2 (hb b a hb' ⟨ha,hna⟩)
  · have hs : U ∪ C ⊆ U := by
      intro a ha
      rcases ha with ha|ha
      · exact ha
      · by_contra hna; exact hn ⟨a,ha,hna⟩
    exact Relation.ReflTransGen.mono (r := fun a b => a ∈ U ∪ C ∧ b ∈ U ∪ C ∧ Edge col p a b)
      (p := fun a b => a ∈ U ∧ b ∈ U ∧ Edge col p a b) (fun _ _ he => ⟨hs he.1,hs he.2.1,he.2.2⟩) _ _ h

/-- The first and last regions of the initial overlapping pair cannot
    be connected in the forward direction. -/
theorem initial_no_path {A B : Set α} (hAB : Link col A B) {a c : α}
    (ha : a ∈ A \ B) (hc : c ∈ B \ A) :
    ¬ PathIn col (sig col a c) (A ∪ B) a c := by
  classical
  intro h
  have close : ∀ x y, x ∈ A \ B → y ∈ A ∪ B → Edge col (sig col a c) x y → y ∈ A \ B := by
    intro x y hx hy he
    by_contra hn
    have hyB : y ∈ B := by
      rcases hy with hy|hy
      · by_contra hnB; exact hn ⟨hy,hnB⟩
      · exact hy
    by_cases hyA : y ∈ A
    · exact he.2 (((overlap_sig col hAB.1 hAB.2.1 hx ⟨hyA,hyB⟩ hc).1).trans
        (overlap_cross col hAB.1 hAB.2.1 ha hc hx hc))
    · exact he.2 (overlap_cross col hAB.1 hAB.2.1 ha hc hx ⟨hyB,hyA⟩)
  exact ((pathIn_closed_forward col h ha close).1).2 hc.1

theorem grow_no_path {A B U : Set α} (hAB : Link col A B) {a c : α}
    (ha : a ∈ A \ B) (hc : c ∈ B \ A) (hU : Grow col A B U) :
    ¬ PathIn col (sig col a c) U a c := by
  have hl : Labelled col (sig col a c) A B :=
    ⟨hAB,fun x y hx hy => Or.inl (overlap_cross col hAB.1 hAB.2.1 ha hc hx hy)⟩
  induction hU with
  | start => exact initial_no_path col hAB ha hc
  | add h hD hs hDC ih =>
    intro hp
    exact ih (grow_path_back col hl h hD hs hDC
      ((grow_contains col h).1 ha.1) ((grow_contains col h).2 hc.1) hp)

/-- Every finite path in the overlap component fits into one enlargement. -/
theorem grow_path_include {p : K × K} {A B U : Set α} (hU : Grow col A B U)
    {x y : α} (hx : x ∈ U) (h : PathIn col p (component col A) x y) :
    ∃ V, Grow col A B V ∧ U ⊆ V ∧ y ∈ V ∧ PathIn col p V x y := by
  induction h with
  | refl => exact ⟨U,hU,fun _ h => h,hx,.refl⟩
  | tail _ he ih =>
    obtain ⟨V,hV,hUV,hb,hp⟩ := ih
    obtain ⟨W,hW,hVW,hc⟩ := grow_include_point col hV he.2.1
    have hh : PathIn col p W _ _ := Relation.ReflTransGen.mono
      (r := fun a b => a ∈ V ∧ b ∈ V ∧ Edge col p a b)
      (p := fun a b => a ∈ W ∧ b ∈ W ∧ Edge col p a b)
      (fun _ _ he => ⟨hVW he.1,hVW he.2.1,he.2.2⟩) _ _ hp
    exact ⟨W,hW,fun _ h => hVW (hUV h),hc,hh.tail ⟨hVW hb,hc,he.2.2⟩⟩

theorem spanning_no_path {A B : Set α} (hAB : Link col A B)
    (hspan : ∀ x, x ∈ component col A) {a c : α} (ha : a ∈ A \ B) (hc : c ∈ B \ A) :
    ¬ Path col (sig col a c) a c := by
  intro hp
  have hpin : PathIn col (sig col a c) (component col A) a c :=
    Relation.ReflTransGen.mono (r := Edge col (sig col a c))
      (p := fun x y => x ∈ component col A ∧ y ∈ component col A ∧ Edge col (sig col a c) x y)
      (fun x y he => ⟨hspan x,hspan y,he⟩) _ _ hp
  obtain ⟨V,hV,_,_,hp'⟩ := grow_path_include col (Grow.start : Grow col A B _) (Or.inl ha.1) hpin
  exact grow_no_path col hAB ha hc hV hp'

/-- Mutual reachability is an actual equivalence of the real carrier. -/
def components (p : K × K) : Setoid α where
  r x y := Path col p x y ∧ Path col p y x
  iseqv := ⟨fun _ => ⟨.refl,.refl⟩,fun h => ⟨h.2,h.1⟩,
    fun h h' => ⟨h.1.trans h'.1,h'.2.trans h.2⟩⟩

/-- Between distinct components all signatures agree in one direction. -/
theorem component_class_module (p : K × K) (o : α) :
    Module col {x | (components col p).r o x} := by
  classical
  intro x y hx hy z hz
  have hxz : x ≠ z := fun e => hz (e ▸ hx)
  have hyz : y ≠ z := fun e => hz (e ▸ hy)
  have noxy : ¬ (components col p).r x z := fun h => hz ((components col p).trans hx h)
  rcases (show ¬ Path col p x z ∨ ¬ Path col p z x from not_and_or.mp noxy) with h|h
  · have hx' : sig col x z = p := by by_contra hn; exact h (.single ⟨hxz,hn⟩)
    have hy' : sig col y z = p := by
      by_contra hn
      exact h (hx.2.trans (hy.1.trans (.single ⟨hyz,hn⟩)))
    exact ⟨congrArg Prod.fst (hx'.trans hy'.symm),congrArg Prod.snd (hx'.trans hy'.symm)⟩
  · have hx' : sig col z x = p := by by_contra hn; exact h (.single ⟨hxz.symm,hn⟩)
    have hy' : sig col z y = p := by
      by_contra hn
      exact h ((Relation.ReflTransGen.single ⟨hyz.symm,hn⟩).trans (hy.2.trans hx.1))
    exact ⟨congrArg Prod.snd (hx'.trans hy'.symm),congrArg Prod.fst (hx'.trans hy'.symm)⟩

section Action
open OrbitAvoidance CoordinateForest
universe g
variable {G : Type g} [Group G] (T : Action G α)

theorem edge_move {p : K × K} (hc : Preserves T col) (t : G) {x y : α}
    (h : Edge col p x y) : Edge col p (T.act t x) (T.act t y) := by
  refine ⟨?_,?_⟩
  · intro he
    have h' := congrArg (T.act t⁻¹) he
    rw [T.inv_act,T.inv_act] at h'
    exact h.1 h'
  · intro he
    exact h.2 (by simpa only [sig,hc t x y,hc t y x] using he)

theorem path_move {p : K × K} (hc : Preserves T col) (t : G) {x y : α}
    (h : Path col p x y) : Path col p (T.act t x) (T.act t y) := by
  induction h with
  | refl => exact .refl
  | tail _ he ih => exact ih.tail (edge_move col T hc t he)

theorem components_move {p : K × K} (hc : Preserves T col) (t : G) {x y : α}
    (h : (components col p).r x y) : (components col p).r (T.act t x) (T.act t y) :=
  ⟨path_move col T hc t h.1,path_move col T hc t h.2⟩

end Action
/-- The nontrivial alternatives of the one-sort decomposition. -/
def ModularCut : Prop := ∃ E : Setoid α, CutGeometry.ColourInvariant col E ∧
  (∀ a, Module col {x | E.r a x}) ∧ (∃ x y, E.r x y ∧ x ≠ y) ∧ (∃ x y, ¬ E.r x y)

def TrivialProperModules : Prop := ∀ C : Set α, Module col C → (∃ z, z ∉ C) →
  ∀ x y, x ∈ C → y ∈ C → x = y

def PureSet : Prop := ∃ r : K, ∀ x y, x ≠ y → col x y = r

/-- The two diversity colours of a pure strict total order. -/
def PureOrder : Prop := ∃ r s : K, r ≠ s ∧ ∃ lt : α → α → Prop,
  (∀ x, ¬ lt x x) ∧ (∀ x y z, lt x y → lt y z → lt x z) ∧ (∀ x y, x ≠ y → lt x y ∨ lt y x) ∧
  (∀ x y, lt x y → col x y = r ∧ col y x = s)

theorem exists_overlap {A : Set α} (hA : Module col A) (hn : ¬ Strong col A) :
    ∃ B, Link col A B := by
  classical
  by_contra h
  apply hn
  refine ⟨hA,?_⟩
  intro B hB hm
  by_contra hnest
  obtain ⟨h₁,h₂⟩ := not_or.mp hnest
  exact h ⟨B,hA,hB,Set.not_subset.mp h₁,hm,Set.not_subset.mp h₂⟩

/-- If all components are singletons, all pairs have the distinguished
    signature or its reversal. -/
theorem singleton_label (p : K × K)
    (hs : ∀ x y, (components col p).r x y → x = y) {x y : α} (hne : x ≠ y) :
    Label p (sig col x y) := by
  classical
  by_contra hn
  obtain ⟨h₁,h₂⟩ := not_or.mp hn
  have hr : sig col y x ≠ p := by
    intro he
    exact h₂ (by simpa only [sig_swap] using congrArg Prod.swap he)
  exact hne (hs _ _ ⟨.single ⟨hne,h₁⟩,.single ⟨hne.symm,hr⟩⟩)

theorem singleton_pure (p : K × K)
    (hs : ∀ x y, (components col p).r x y → x = y) : PureSet col ∨ PureOrder col := by
  classical
  by_cases hp : p = p.swap
  · left
    refine ⟨p.1,?_⟩
    intro x y hne
    rcases singleton_label col p hs hne with h|h
    · exact congrArg Prod.fst h
    · exact congrArg Prod.fst (h.trans hp.symm)
  · right
    have hne : p.1 ≠ p.2 := by
      intro h
      apply hp
      exact Prod.ext h h.symm
    let lt := fun x y : α => x ≠ y ∧ sig col x y = p
    refine ⟨p.1,p.2,hne,lt,?_,?_,?_,?_⟩
    · intro x h
      exact h.1 rfl
    · intro x y z hxy hyz
      have hxz : x ≠ z := by
        intro e
        have he : sig col y x = p := by simpa only [← e] using hyz.2
        exact hp (he.symm.trans (congrArg Prod.swap hxy.2))
      have rev (a b : α) (h : lt a b) : Edge col p b a := by
        refine ⟨h.1.symm,?_⟩
        intro e
        exact hp (e.symm.trans (congrArg Prod.swap h.2))
      refine ⟨hxz,?_⟩
      by_contra h
      exact hxz (hs x z ⟨.single ⟨hxz,h⟩,
        (Relation.ReflTransGen.single (rev y z hyz)).tail (rev x y hxy)⟩)
    · intro x y hxy
      rcases singleton_label col p hs hxy with h|h
      · exact Or.inl ⟨hxy,h⟩
      · exact Or.inr ⟨hxy.symm,(congrArg Prod.swap h).trans (Prod.swap_swap p)⟩
    · intro x y h
      exact ⟨congrArg Prod.fst h.2,congrArg Prod.snd h.2⟩

end NspFormalization.ModuleDecomposition

namespace NspFormalization.ModuleDecomposition
open StrongModules OrbitAvoidance CoordinateForest BinaryExtraction CutGeometry
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X} {s : S}

/-- Components of the avoiding-signature graph are a real invariant cut. -/
theorem real_components_invariant (hh : (full A).EdgeTransitive)
    (p : A.Colour s s × A.Colour s s) :
    ColourInvariant (A.colour s s) (components (A.colour s s) p) := by
  intro x y z w hc
  obtain ⟨g,_,hg⟩ := hh s s (x,y) (z,w) hc
  let T := sortAction A s
  have h₁ : T.act g x = z := congrArg Prod.fst hg
  have h₂ : T.act g y = w := congrArg Prod.snd hg
  rw [← h₁,← h₂]
  constructor
  · exact components_move _ T (real_preserves A s) g
  · intro h
    have he := components_move _ T (real_preserves A s) g⁻¹ h
    rwa [T.inv_act,T.inv_act] at he

/-- The module alternative, the module-free alternative, or the two pure
    structures, without an external decomposition theorem. -/
theorem decompose (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) :
    ModularCut (A.colour s s) ∨ TrivialProperModules (A.colour s s) ∨
    PureSet (A.colour s s) ∨ PureOrder (A.colour s s) := by
  classical
  let col := A.colour s s
  by_cases htr : TrivialProperModules col
  · exact Or.inr (Or.inl htr)
  have he : ∃ C : Set (X s), Module col C ∧ (∃ z, z ∉ C) ∧
      ∃ x y, x ∈ C ∧ y ∈ C ∧ x ≠ y := by
    by_contra hn
    apply htr
    intro C hC hout x y hx hy
    by_contra hne
    exact hn ⟨C,hC,hout,x,y,hx,hy,hne⟩
  obtain ⟨C,hC,hout,hd⟩ := he
  by_cases hs : Strong col C
  · exact Or.inl (proper_strong_cut hh hs hd hout)
  obtain ⟨D,hCD⟩ := exists_overlap col hC hs
  by_cases hspan : ∀ x, x ∈ component col C
  · obtain ⟨⟨a,ha⟩,_,⟨c,hc⟩⟩ := hCD.2.2
    let p := sig col a c
    have hproper : ¬ (components col p).r a c :=
      fun h => spanning_no_path col hCD hspan ha hc h.1
    by_cases hdiv : ∃ x y, (components col p).r x y ∧ x ≠ y
    · exact Or.inl ⟨components col p,real_components_invariant (full_edge_transitive hh) p,
        component_class_module col p,hdiv,⟨a,c,hproper⟩⟩
    · have hsingle : ∀ x y, (components col p).r x y → x = y := by
        intro x y h
        by_contra hne
        exact hdiv ⟨x,y,h,hne⟩
      exact Or.inr (Or.inr (singleton_pure col p hsingle))
  · have hs' := component_strong col hCD
    obtain ⟨x,y,hx,hy,hne⟩ := hd
    have hd' : ∃ x y, x ∈ component col C ∧ y ∈ component col C ∧ x ≠ y :=
      ⟨x,y,⟨C,.refl,hx⟩,⟨C,.refl,hy⟩,hne⟩
    have hout' : ∃ z, z ∉ component col C := by
      by_contra hn
      apply hspan
      intro z
      by_contra h
      exact hn ⟨z,h⟩
    exact Or.inl (proper_strong_cut hh hs' hd' hout')

end NspFormalization.ModuleDecomposition
