import NspFormalization.ComponentRepair

namespace NspFormalization.ProfileNormalization

open ExteriorProfiles
universe u v w i l
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {V : S → Type i} {L : Type l}

abbrev Edge (V : S → Type i) := Sigma V × Sigma V
abbrev Colour (A : Palette S X) (e : Edge V) := A.Colour e.1.1 e.2.1

def colour (f : Assignment V X) (e : Edge V) : Colour A e :=
  A.colour e.1.1 e.2.1 (f e.1.1 e.1.2) (f e.2.1 e.2.2)

/-- The selected level of an edge is fixed by the retained coordinate and
    band data; visible edges have no selected level. -/
abbrev Layout (V : S → Type i) (L : Type l) := Edge V → Option L

/-- An inclusion test of profiles, or exact equality at a visible edge. -/
def Extends (R : Rule A L) (layout : Layout V L) (f g : Assignment V X) : Prop :=
  (∀ e, layout e = none → colour (A := A) g e = colour (A := A) f e) ∧
  ∀ e k, layout e = some k → R.Includes k (colour f e) (colour g e)

theorem extends_refl (R : Rule A L) (layout : Layout V L) (f : Assignment V X) :
    Extends R layout f f := ⟨fun _ _ => rfl, fun _ k _ => R.includes_refl k _⟩

theorem extends_trans (R : Rule A L) (layout : Layout V L) {f g h : Assignment V X}
    (hfg : Extends R layout f g) (hgh : Extends R layout g h) : Extends R layout f h :=
  ⟨fun e he => (hgh.1 e he).trans (hfg.1 e he),
    fun e k he => R.includes_trans k (hfg.2 e k he) (hgh.2 e k he)⟩

/-- Only edges at this one selected level may be changed. All affected
    profiles are included. In particular every other level is exact. -/
def LevelEdit (R : Rule A L) (layout : Layout V L) (k : L) (f g : Assignment V X) : Prop :=
  (∀ e, layout e ≠ some k → colour (A := A) g e = colour (A := A) f e) ∧
  ∀ e, layout e = some k → R.Includes k (colour f e) (colour g e)

theorem levelEdit_extends (R : Rule A L) (layout : Layout V L) {k : L} {f g : Assignment V X}
    (h : LevelEdit R layout k f g) : Extends R layout f g := by
  refine ⟨fun e he => h.1 e (by simp [he]), ?_⟩
  intro e j he
  by_cases hk : j = k
  · subst j; exact h.2 e he
  · rw [h.1 e (by simpa [he] using hk)]
    exact R.includes_refl j _

theorem levelEdit_other (R : Rule A L) (layout : Layout V L) {k j : L} {f g : Assignment V X}
    (h : LevelEdit R layout k f g) (hne : j ≠ k) (e : Edge V) (he : layout e = some j) :
    colour (A := A) g e = colour (A := A) f e := h.1 e (by simpa [he] using hne)

/-- The cardinality computation is on the fixed finite typed profile
    universe, not on a choice of real exterior representatives. -/
noncomputable def entries [Finite S] [∀ s t, Finite (A.Colour s t)]
    (R : Rule A L) (k : L) {s t : S} (c : A.Colour s t) : Finset (Entry A s t) := by
  classical
  let : Finite (Entry A s t) := entry_finite s t
  let : Fintype (Entry A s t) := Fintype.ofFinite _
  exact Finset.univ.filter (R.Profile k c)

theorem mem_entries [Finite S] [∀ s t, Finite (A.Colour s t)]
    (R : Rule A L) (k : L) {s t : S} (c : A.Colour s t) (e : Entry A s t) :
    e ∈ entries R k c ↔ R.Profile k c e := by
  classical
  simp [entries]

theorem entries_subset [Finite S] [∀ s t, Finite (A.Colour s t)]
    (R : Rule A L) (k : L) {s t : S} {c d : A.Colour s t} (h : R.Includes k c d) :
    entries R k c ⊆ entries R k d := by
  intro e he
  exact (mem_entries R k d e).mpr (h e ((mem_entries R k c e).mp he))

theorem entries_card_lt [Finite S] [∀ s t, Finite (A.Colour s t)]
    (R : Rule A L) (k : L) {s t : S} {c d : A.Colour s t}
    (h : R.Includes k c d) (hn : ¬ R.Includes k d c) :
    (entries R k c).card < (entries R k d).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨entries_subset R k h, ?_⟩
  intro he
  apply hn
  intro e hed
  exact (mem_entries R k c e).mp (he ▸ (mem_entries R k d e).mpr hed)

noncomputable def score [Finite S] [∀ s t, Finite (A.Colour s t)]
    (R : Rule A L) (layout : Layout V L) (f : Assignment V X) (e : Edge V) : Nat :=
  match layout e with
  | none => 0
  | some k => (entries R k (colour f e)).card

noncomputable def potential [Finite S] [∀ s t, Finite (A.Colour s t)]
    (R : Rule A L) (layout : Layout V L) (f : Assignment V X) (es : List (Edge V)) : Nat :=
  (es.map (score R layout f)).sum

theorem score_mono [Finite S] [∀ s t, Finite (A.Colour s t)]
    (R : Rule A L) (layout : Layout V L) {f g : Assignment V X}
    (h : Extends R layout f g) (e : Edge V) : score R layout f e ≤ score R layout g e := by
  cases he : layout e with
  | none => simp [score,he]
  | some k =>
    simp only [score,he]
    exact Finset.card_le_card (entries_subset R k (h.2 e k he))

private theorem sum_map_le {T : Type*} (xs : List T) (f g : T → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem sum_map_lt {T : Type*} (xs : List T) (f g : T → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) {z : T} (hz : z ∈ xs) (hlt : f z < g z) :
    (xs.map f).sum < (xs.map g).sum := by
  induction xs with
  | nil => simp at hz
  | cons x xs ih =>
    have hx := h x (by simp)
    have htail : ∀ y ∈ xs, f y ≤ g y := fun y hy => h y (by simp [hy])
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hz with he | he
    · subst x
      have ht := sum_map_le xs f g htail
      omega
    · have ht := ih htail he
      omega

theorem potential_mono [Finite S] [∀ s t, Finite (A.Colour s t)]
    (R : Rule A L) (layout : Layout V L) {f g : Assignment V X} (es : List (Edge V))
    (h : Extends R layout f g) : potential R layout f es ≤ potential R layout g es :=
  sum_map_le es _ _ (fun e _ => score_mono R layout h e)

theorem potential_strict [Finite S] [∀ s t, Finite (A.Colour s t)]
    (R : Rule A L) (layout : Layout V L) {f g : Assignment V X} (es : List (Edge V))
    (h : Extends R layout f g) (e : Edge V) (he : e ∈ es) (k : L) (hk : layout e = some k)
    (hs : ¬ R.Includes k (colour g e) (colour f e)) : potential R layout f es < potential R layout g es := by
  apply sum_map_lt es _ _ (fun p _ => score_mono R layout h p) he
  simp only [score,hk]
  exact entries_card_lt R k (h.2 e k hk) hs

/-- A fixed finite list covers all ordered edges, also for an empty family. -/
theorem finite_edges (h : FiniteFamily V) : ∃ es : List (Edge V), ∀ e, e ∈ es := by
  classical
  let : Finite (Sigma V) := h.to_finite
  let : Fintype (Sigma V) := Fintype.ofFinite _
  exact ⟨(Finset.univ : Finset (Edge V)).toList,fun _ => by simp⟩

/-- All scores have one uniform bound. This uses finite fine labels;
    it does not require the space of actual assignments to be finite. -/
theorem potential_bounded [Finite S] [∀ s t, Finite (A.Colour s t)]
    (R : Rule A L) (layout : Layout V L) (es : List (Edge V)) :
    ∃ b : Nat, ∀ f : Assignment V X, potential R layout f es ≤ b := by
  classical
  let bound (e : Edge V) : Nat :=
    letI : Finite (Entry A e.1.1 e.2.1) := entry_finite _ _
    letI : Fintype (Entry A e.1.1 e.2.1) := Fintype.ofFinite _
    (Finset.univ : Finset (Entry A e.1.1 e.2.1)).card
  refine ⟨(es.map bound).sum, fun f => sum_map_le es _ _ ?_⟩
  intro e _
  cases he : layout e with
  | none => simp [score,he]
  | some k =>
    simp only [score,he]
    unfold bound entries
    exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Maximality is measured among the specified *actual* permitted colours,
    not among all possibly unrealized members of the palette. -/
def MaximalAt (R : Rule A L) (k : L) (allowed : (e : Edge V) → Colour A e → Prop)
    (f : Assignment V X) (e : Edge V) : Prop :=
  ∀ c, allowed e c → R.Includes k (colour f e) c → R.Includes k c (colour f e)

def Normalized (R : Rule A L) (layout : Layout V L) (allowed : (e : Edge V) → Colour A e → Prop)
    (f : Assignment V X) : Prop :=
  ∀ e k, layout e = some k → MaximalAt R k allowed f e

/-- A local improvement is a real eligible witness. The new colour need
    not equal the target: inclusion of its profile is sufficient. -/
def RepairComplete (R : Rule A L) (layout : Layout V L)
    (eligible : Assignment V X → Prop) (allowed : (e : Edge V) → Colour A e → Prop) : Prop :=
  ∀ f, eligible f → ∀ e k, layout e = some k → ∀ c, allowed e c →
    R.Includes k (colour f e) c → ¬ R.Includes k c (colour f e) →
    ∃ g, eligible g ∧ LevelEdit R layout k f g ∧ R.Includes k c (colour g e)

/-- Finite maximum of the hidden-profile potential on the same variable
    family, retaining exact visible labels and all old profile entries. -/
theorem normalize [Finite S] [∀ s t, Finite (A.Colour s t)]
    (R : Rule A L) (layout : Layout V L) (eligible : Assignment V X → Prop)
    (allowed : (e : Edge V) → Colour A e → Prop) (hf : FiniteFamily V)
    (repair : RepairComplete R layout eligible allowed) (f₀ : Assignment V X) (h₀ : eligible f₀) :
    ∃ f, eligible f ∧ Extends R layout f₀ f ∧ Normalized R layout allowed f := by
  classical
  obtain ⟨es,hcover⟩ := finite_edges hf
  obtain ⟨bound,hbound⟩ := potential_bounded R layout es
  let P (n : Nat) := ∃ f : Assignment V X, eligible f ∧ Extends R layout f₀ f ∧ potential R layout f es = n
  have p₀ : P (potential R layout f₀ es) := ⟨f₀,h₀,extends_refl R layout f₀,rfl⟩
  obtain ⟨f,hf,he,hmax⟩ := Nat.findGreatest_spec (P := P) (hbound f₀) p₀
  refine ⟨f,hf,he,?_⟩
  intro e k hk c hc hinc
  by_contra hn
  obtain ⟨g,hg,hpatch,hcnew⟩ := repair f hf e k hk c hc hinc hn
  have hfg := levelEdit_extends R layout hpatch
  have hn' : ¬ R.Includes k (colour g e) (colour f e) := fun hback => hn (R.includes_trans k hcnew hback)
  have hp := potential_strict R layout es hfg e (hcover e) k hk hn'
  have pnew : P (potential R layout g es) := ⟨g,hg,extends_trans R layout he hfg,rfl⟩
  have hb := Nat.le_findGreatest (P := P) (hbound g) pnew
  omega

/-- An already maximal profile cannot change under a monotone repair
    if its resulting fine colour is still one of the permitted colours. -/
theorem retains_maximal (R : Rule A L) (layout : Layout V L)
    (allowed : (e : Edge V) → Colour A e → Prop) {f g : Assignment V X}
    (hfg : Extends R layout f g) (e : Edge V) (k : L) (hk : layout e = some k)
    (hm : MaximalAt R k allowed f e) (hg : allowed e (colour g e)) :
    R.Includes k (colour g e) (colour f e) := hm _ hg (hfg.2 e k hk)

end NspFormalization.ProfileNormalization

namespace NspFormalization.ProfileNormalization

open ExteriorProfiles OrderPlacement TwoBlockRepair ComponentRepair
universe u v w a l
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {J : S → Type v} {g : Assignment J X} {α : Type a} [LinearOrder α]
variable {L : Type l} {R : Rule A L} {level : L} {C : LocalOrder A g α}
variable {E P Q : S → Type v}

/-- A single index at a specified real sort. -/
abbrev One (s : S) (r : S) := ULift.{v} (PLift (r = s))

def one (s : S) : One.{u,v} s s := ⟨⟨rfl⟩⟩

def oneAssignment {s : S} {P : S → Type v} (x : P s) : ∀ r, One.{u,v} s r → P r :=
  fun _ i => i.down.down.symm ▸ x

@[simp] theorem oneAssignment_one {s : S} {P : S → Type v} (x : P s) :
    oneAssignment x s (one s) = x := rfl

theorem one_finite (s : S) : FiniteFamily (One.{u,v} s) := by
  refine ⟨[⟨s,one s⟩],?_⟩
  rintro ⟨r,⟨⟨h⟩⟩⟩
  subst r
  simp [one]

variable (B : BlockPair C R level E P Q)

/-- A single edge prescription needs no extra mixed triangle hypothesis.
    Repeated singleton indices give the genuine diagonal colour. -/
def onePrescription {s t : S} (x : P s) (y : Q t) (c : A.Colour s t) (forward : Bool)
    (hc : R.Includes level (A.colour s t (B.left s x) (B.right t y)) c)
    (hs : SignRealized C forward c) : B.Prescription (One.{u,v} s) (One.{u,v} t) forward where
  leftIndex := oneAssignment x
  rightIndex := oneAssignment y
  leftFinite := one_finite s
  rightFinite := one_finite t
  cross := fun r q a b => a.down.down.symm ▸ b.down.down.symm ▸ c
  inclusion := by
    rintro r q ⟨⟨hr⟩⟩ ⟨⟨hq⟩⟩
    subst r; subst q
    exact hc
  sign := by
    rintro r q ⟨⟨hr⟩⟩ ⟨⟨hq⟩⟩
    subst r; subst q
    exact hs
  leftTriangles := by
    rintro r q p ⟨⟨hr⟩⟩ ⟨⟨hq⟩⟩ ⟨⟨hp⟩⟩
    subst r; subst q; subst p
    obtain ⟨a,b,_,_,_,hab⟩ := hs
    exact ⟨a,a,b,((A.identity_iff _ _ _).mpr rfl).trans ((A.identity_iff _ _ _).mpr rfl).symm,hab,hab⟩
  rightTriangles := by
    rintro r q p ⟨⟨hr⟩⟩ ⟨⟨hq⟩⟩ ⟨⟨hp⟩⟩
    subst r; subst q; subst p
    obtain ⟨a,b,_,_,_,hab⟩ := hs
    exact ⟨a,b,b,hab,((A.identity_iff _ _ _).mpr rfl).trans ((A.identity_iff _ _ _).mpr rfl).symm,hab⟩

@[simp] theorem onePrescription_colour {s t : S} (x : P s) (y : Q t) (c : A.Colour s t) (forward : Bool)
    (hc : R.Includes level (A.colour s t (B.left s x) (B.right t y)) c)
    (hs : SignRealized C forward c) : (onePrescription B x y c forward hc hs).cross s t (one s) (one t) = c := rfl

end NspFormalization.ProfileNormalization

namespace NspFormalization.ProfileNormalization

open ExteriorProfiles OrderPlacement TwoBlockRepair ComponentRepair
universe u v w a l
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {J : S → Type v} {g : Assignment J X} {α : Type a} [LinearOrder α]
variable {L : Type l} {R : Rule A L} {level : L} {C : LocalOrder A g α}

/-- The outside test is valid on every strict edge in this actual fibre,
    including candidate colours not yet used by the displayed blocks. -/
def ExactOutside (C : LocalOrder A g α) (R : Rule A L) (level : L) : Prop :=
  ∀ s t r (x : X s) (y : X t) (z : X r), C.Domain s x → C.Domain t y →
    C.value s x ≠ C.value t y →
    (R.outside level s t (Rule.spokes (A := A) x y z) ↔ ¬ C.Domain r z)

abbrev EmptyFamily (S : Type u) : S → Type v := fun _ => ULift.{v} Empty

/-- An arbitrary realized strict colour can be treated as two singleton
    blocks, even when it does not occur in the current finite diagram. -/
def singletonPair (outside : ExactOutside C R level) {s t : S} {x : X s} {y : X t}
    (hx : C.Domain s x) (hy : C.Domain t y) (hne : C.value s x ≠ C.value t y) :
    BlockPair C R level (EmptyFamily S) (One.{u,v} s) (One.{u,v} t) where
  frame := fun _ z => nomatch z.down
  left := oneAssignment x
  right := oneAssignment y
  frameFinite := ⟨[],by rintro ⟨r,⟨z⟩⟩; cases z⟩
  leftFinite := one_finite s
  rightFinite := one_finite t
  leftNonempty := ⟨⟨s,one s⟩⟩
  rightNonempty := ⟨⟨t,one t⟩⟩
  leftValue := C.value s x
  rightValue := C.value t y
  distinct := hne
  leftDom := by rintro r ⟨⟨h⟩⟩; subst r; exact hx
  rightDom := by rintro r ⟨⟨h⟩⟩; subst r; exact hy
  leftSame := by rintro r ⟨⟨h⟩⟩; subst r; rfl
  rightSame := by rintro r ⟨⟨h⟩⟩; subst r; rfl
  exterior := by rintro r ⟨z⟩; cases z
  outside_iff := by
    rintro r q p ⟨⟨hr⟩⟩ ⟨⟨hq⟩⟩ z
    subst r; subst q
    exact outside s t p x y z hx hy hne

/-- Reverse a strict candidate if necessary. Its profile can only increase,
    so a strict enlargement survives conversion to the desired sign. -/
theorem sign_enlarge [Finite S] [∀ s t, Finite (A.Colour s t)]
    [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α]
    (outside : ExactOutside C R level) (forward : Bool) {s t : S} {c : A.Colour s t}
    (hc : ∃ b : Bool, SignRealized C b c)
    (hn : ∀ F : S → Type v, TriangleNormal A F)
    (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    {ref : S} (link : C.FibreLink ref) (htri : C.TriangleFreedom ref)
    (d : A.Colour ref ref) (hd : C.Forward d) (menu : C.SafeMenu d)
    (dense : ∀ l r : α, l < r → ∃ x, C.Domain ref x ∧ l < C.value ref x ∧ C.value ref x < r) :
    ∃ c' : A.Colour s t, SignRealized C forward c' ∧ R.Includes level c c' := by
  obtain ⟨b,x,y,hx,hy,hside,hc⟩ := hc
  have hne : C.value s x ≠ C.value t y := by
    cases b
    · exact ne_of_gt hside
    · exact ne_of_lt hside
  let P := singletonPair outside hx hy hne
  obtain ⟨a,ha⟩ := P.change_sign forward hn hh link htri d hd menu dense
  refine ⟨A.colour s t (a.forward s x) y, ?_, ?_⟩
  · exact P.repaired_sign (P.emptyPrescription forward) ha s t (one s) (one t)
  · rw [← hc]
    exact ha.2.2.2.2 s t (one s) (one t)

end NspFormalization.ProfileNormalization

namespace NspFormalization.ProfileNormalization

open ExteriorProfiles OrderPlacement TwoBlockRepair ComponentRepair
universe u v w a l
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {J : S → Type v} {g : Assignment J X} {α : Type a} [LinearOrder α]
variable {L : Type l} {R : Rule A L} {level : L} {C : LocalOrder A g α}
variable {E : S → Type v} {B : Type v} [LinearOrder B] {V : B → S → Type v}
variable (D : Component C R level E B V)

abbrev old : Assignment (All E V) X := withFrame D.frame (fun s z => D.point z.1 s z.2)

def selectedPair (i j p q : B) : Prop := (p = i ∧ q = j) ∨ (p = j ∧ q = i)

theorem selectedPair_symm {i j p q : B} : selectedPair i j p q ↔ selectedPair i j q p := by
  unfold selectedPair
  tauto

def affected (i j : B) (e : Edge (All E V)) : Prop :=
  match e.1.2,e.2.2 with
  | .inr p,.inr q => selectedPair i j p.1 q.1
  | _,_ => False

/-- If only one unordered pair of blocks is prepared differently, the
    assembled realization preserves every other exact fine label, including
    all labels at other erasure levels. -/
theorem single_pair_edit (layout : Layout (All E V) L) {i j : B} (hij : i < j)
    (hhid : ∀ e, affected (V := V) (E := E) i j e → layout e = some level)
    {charts : D.Charts} (F : D.Assembly charts)
    (keep : ∀ p q (hpq : p < q), ¬ selectedPair i j p q → ∀ s t x y,
      A.colour s t ((charts p q hpq).left s x) ((charts p q hpq).right t y) =
        A.colour s t (D.point p s x) (D.point q t y)) :
    LevelEdit R layout level (old D) F.actual := by
  have exactElse : ∀ e, ¬ affected (V := V) (E := E) i j e → colour (A := A) F.actual e = colour (A := A) (old D) e := by
    rintro ⟨⟨s,x⟩,⟨t,y⟩⟩ h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact F.realizes s t (.inl x) (.inl y)
      | inr y => exact F.realizes s t (.inl x) (.inr y)
    | inr x =>
      cases y with
      | inl y => exact F.realizes s t (.inr x) (.inl y)
      | inr y =>
        exact F.visible_exact (fun p q => ¬ selectedPair i j p q)
          (fun p q hp => fun h' => hp (selectedPair_symm.mpr h')) keep s t x.2 y.2 h
  refine ⟨fun e he => exactElse e (fun ha => he (hhid e ha)), ?_⟩
  intro e he
  by_cases ha : affected (V := V) (E := E) i j e
  · rcases e with ⟨⟨s,x⟩,⟨t,y⟩⟩
    cases x with
    | inl x => exact False.elim ha
    | inr x =>
      cases y with
      | inl y => exact False.elim ha
      | inr y =>
        have hne : x.1 ≠ y.1 := by
          change selectedPair i j x.1 y.1 at ha
          rcases ha with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
          · rw [h₁,h₂]; exact ne_of_lt hij
          · rw [h₁,h₂]; exact ne_of_gt hij
        exact F.profile_inclusion s t x.2 y.2 hne
  · rw [exactElse e ha]
    exact R.includes_refl level _

/-- Realize a strict profile enlargement on one forward edge, leaving
    all other unordered block pairs exact. The resulting assembly keeps
    the old order of all blocks and their actual fibre membership. -/
theorem improve_component [Finite S] [∀ s t, Finite (A.Colour s t)]
    [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α]
    (outside : ExactOutside C R level) (horder : StrictMono D.value)
    (layout : Layout (All E V) L) {i j : B} (hij : i < j)
    (hhid : ∀ e, affected (V := V) (E := E) i j e → layout e = some level)
    {s t : S} (x : V i s) (y : V j t) (c : A.Colour s t)
    (hc : ∃ b : Bool, SignRealized C b c)
    (hinc : R.Includes level (A.colour s t (D.point i s x) (D.point j t y)) c)
    (hf : Component.MixedFreedom (C := C))
    (hn : ∀ F : S → Type v, TriangleNormal A F)
    (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (link : ∀ t, C.FibreLink t) {ref : S} (htri : C.TriangleFreedom ref)
    (d : A.Colour ref ref) (hd : C.Forward d) (menu : C.SafeMenu d)
    (dense : ∀ l r : α, l < r → ∃ x, C.Domain ref x ∧ l < C.value ref x ∧ C.value ref x < r) :
    ∃ charts : D.Charts, ∃ F : D.Assembly charts, LevelEdit R layout level (old D) F.actual ∧
      R.Includes level c (A.colour s t (F.actual s (.inr ⟨i,x⟩)) (F.actual t (.inr ⟨j,y⟩))) := by
  classical
  obtain ⟨c',hs,hinc'⟩ := sign_enlarge outside true hc hn hh (link ref) htri d hd menu dense
  let T := onePrescription (D.pair i j (ne_of_lt hij)) x y c' true (R.includes_trans level hinc hinc') hs
  obtain ⟨chart,hchart⟩ := D.prepare_chart hij T hn hh link htri d hd menu dense
  let charts : D.Charts := fun p q hpq =>
    if h : p = i ∧ q = j then by
      obtain ⟨rfl,rfl⟩ := h
      exact chart
    else D.originalChart (horder hpq)
  obtain ⟨F⟩ := D.assemble charts hf hn hh link
  have keep : ∀ p q (hpq : p < q), ¬ selectedPair i j p q → ∀ r k x y,
      A.colour r k ((charts p q hpq).left r x) ((charts p q hpq).right k y) =
        A.colour r k (D.point p r x) (D.point q k y) := by
    intro p q hpq h r k x y
    have h' : ¬ (p = i ∧ q = j) := fun h' => h (Or.inl h')
    simp [charts,h',Component.originalChart]
  refine ⟨charts,F,single_pair_edit D layout hij hhid F keep,?_⟩
  have he : A.colour s t (F.actual s (.inr ⟨i,x⟩)) (F.actual t (.inr ⟨j,y⟩)) = c' := by
    rw [F.prepared_cross s t x y hij]
    have hc' := hchart s t (one s) (one t)
    change A.colour s t (chart.left s x) (chart.right t y) = c' at hc'
    have hcharts : charts i j hij = chart := by
      unfold charts
      rw [dite_eq_left (And.intro rfl rfl)]
    rw [hcharts]
    exact hc'
  rw [he]
  exact hinc'

end NspFormalization.ProfileNormalization

namespace NspFormalization.ProfileNormalization

open ExteriorProfiles OrderPlacement TwoBlockRepair ComponentRepair
universe u v w a l
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {J : S → Type v} {g : Assignment J X} {α : Type a} [LinearOrder α]
variable {L : Type l} {R : Rule A L} {level : L} {C : LocalOrder A g α}
variable {E : S → Type v} {B : Type v} [LinearOrder B] {V : B → S → Type v}
variable (D : Component C R level E B V)

/-- The selected candidate is allowed to be given in the reverse
    orientation of the block order. -/
theorem improve_component_reverse [Finite S] [∀ s t, Finite (A.Colour s t)]
    [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α]
    (outside : ExactOutside C R level) (horder : StrictMono D.value)
    (layout : Layout (All E V) L) {i j : B} (hij : i < j)
    (hhid : ∀ e, affected (V := V) (E := E) i j e → layout e = some level)
    {s t : S} (x : V i s) (y : V j t) (c : A.Colour t s)
    (hc : ∃ b : Bool, SignRealized C b c)
    (hinc : R.Includes level (A.colour t s (D.point j t y) (D.point i s x)) c)
    (hf : Component.MixedFreedom (C := C))
    (hn : ∀ F : S → Type v, TriangleNormal A F)
    (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (link : ∀ t, C.FibreLink t) {ref : S} (htri : C.TriangleFreedom ref)
    (d : A.Colour ref ref) (hd : C.Forward d) (menu : C.SafeMenu d)
    (dense : ∀ l r : α, l < r → ∃ x, C.Domain ref x ∧ l < C.value ref x ∧ C.value ref x < r) :
    ∃ charts : D.Charts, ∃ F : D.Assembly charts, LevelEdit R layout level (old D) F.actual ∧
      R.Includes level c (A.colour t s (F.actual t (.inr ⟨j,y⟩)) (F.actual s (.inr ⟨i,x⟩))) := by
  have hcv : ∃ a b, A.colour t s a b = c := by
    obtain ⟨_,a,b,_,_,_,hc⟩ := hc
    exact ⟨a,b,hc⟩
  have hc' : ∃ b : Bool, SignRealized C b (A.converse t s c) := by
    obtain ⟨b,a,z,ha,hz,hs,hc⟩ := hc
    refine ⟨!b,z,a,hz,ha,?_,?_⟩
    · cases b <;> exact hs
    · rw [A.colour_converse,hc]
  have hinc' : R.Includes level (A.colour s t (D.point i s x) (D.point j t y)) (A.converse t s c) := by
    rw [A.colour_converse t s (D.point j t y) (D.point i s x)]
    exact R.includes_converse level ⟨_,_,rfl⟩ hinc
  obtain ⟨charts,F,he,hp⟩ := improve_component D outside horder layout hij hhid x y _ hc' hinc' hf hn hh link htri d hd menu dense
  refine ⟨charts,F,he,?_⟩
  have hreal : ∃ a b, A.colour s t a b = A.converse t s c := by
    obtain ⟨a,b,hab⟩ := hcv
    exact ⟨b,a,(A.colour_converse t s a b).trans (congrArg (A.converse t s) hab)⟩
  have hrev := R.includes_converse level hreal hp
  rwa [DiagramGlue.converse_twice hcv, ← A.colour_converse] at hrev

end NspFormalization.ProfileNormalization

namespace NspFormalization.ProfileNormalization

open ExteriorProfiles
universe u v w i j l r
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {V : S → Type i} {W : S → Type j} {L : Type l}

/-- The order on coordinate types points from finer to coarser types.
    For a fixed edge, two distinct applicable selected levels cannot
    straddle one another's immediate child. This is the chain condition
    needed for uniqueness of erasure. -/
theorem unique_of_chain {K : Type r} [Preorder K]
    (parent child : L → K) (agrees : Edge V → K → Prop)
    (applicable : Edge V → L → Prop)
    (up : ∀ e p q, p ≤ q → agrees e p → agrees e q)
    (chain : ∀ e k h, applicable e k → applicable e h → k ≠ h →
      parent k ≤ child h ∨ parent h ≤ child k) :
    ∀ e k h,
      (applicable e k ∧ agrees e (parent k) ∧ ¬ agrees e (child k)) →
      (applicable e h ∧ agrees e (parent h) ∧ ¬ agrees e (child h)) → k = h := by
  intro e k h hk hh
  by_contra hn
  rcases chain e k h hk.1 hh.1 hn with hkh | hhk
  · exact hh.2.2 (up e _ _ hkh hk.2.1)
  · exact hk.2.2 (up e _ _ hhk hh.2.1)

/-- Construct the unique selected level without assuming that every pair
    is hidden. No finiteness of the set of possible levels is needed. -/
noncomputable def layoutOf (hidden : Edge V → L → Prop) : Layout V L := by
  classical
  exact fun e => if h : ∃ k, hidden e k then some (Classical.choose h) else none

theorem layoutOf_some_iff (hidden : Edge V → L → Prop)
    (unique : ∀ e k h, hidden e k → hidden e h → k = h) (e : Edge V) (k : L) :
    layoutOf hidden e = some k ↔ hidden e k := by
  classical
  unfold layoutOf
  split
  next h =>
    constructor
    · intro he
      have he' := Option.some.inj he
      rw [← he']
      exact Classical.choose_spec h
    · intro hk
      exact congrArg some (unique e _ _ (Classical.choose_spec h) hk)
  next h =>
    constructor
    · intro he; contradiction
    · intro hk; exact (h ⟨k,hk⟩).elim

theorem layoutOf_none_iff (hidden : Edge V → L → Prop) (e : Edge V) :
    layoutOf hidden e = none ↔ ∀ k, ¬ hidden e k := by
  classical
  unfold layoutOf
  split
  next h =>
    constructor
    · intro he; contradiction
    · intro hn; obtain ⟨k,hk⟩ := h; exact (hn k hk).elim
  next h => simp only [true_iff]; exact fun k hk => h ⟨k,hk⟩

/-- Reindex a sorted finite chart without identifying different variables
    or changing the sorts of any edge. -/
def edgeMap (f : ∀ s, V s → W s) (e : Edge V) : Edge W :=
  (⟨e.1.1,f e.1.1 e.1.2⟩,⟨e.2.1,f e.2.1 e.2.2⟩)

def reindex (f : ∀ s, V s → W s) (a : Assignment W X) : Assignment V X := fun s x => a s (f s x)

@[simp] theorem colour_reindex (f : ∀ s, V s → W s) (a : Assignment W X) (e : Edge V) :
    colour (A := A) (reindex f a) e = colour (A := A) a (edgeMap f e) := rfl

/-- A repair certified on a component together with its entire exterior
    is a repair on the original indices after a sorted reindexing. -/
theorem reindex_levelEdit (R : Rule A L) (layout : Layout W L)
    (f : ∀ s, V s → W s) {a b : Assignment W X} {k : L}
    (h : LevelEdit R layout k a b) :
    LevelEdit R (fun e => layout (edgeMap f e)) k (reindex f a) (reindex f b) :=
  ⟨fun e he => h.1 (edgeMap f e) he, fun e he => h.2 (edgeMap f e) he⟩

theorem reindex_extends (R : Rule A L) (layout : Layout W L)
    (f : ∀ s, V s → W s) {a b : Assignment W X} (h : Extends R layout a b) :
    Extends R (fun e => layout (edgeMap f e)) (reindex f a) (reindex f b) :=
  ⟨fun e he => h.1 (edgeMap f e) he, fun e k he => h.2 (edgeMap f e) k he⟩

/-- A sorted equivalence preserves and reflects the entire level-edit
    condition, not just its restriction to a subchart. -/
theorem reindex_levelEdit_iff (R : Rule A L) (layout : Layout W L)
    (f : ∀ s, V s ≃ W s) {a b : Assignment W X} {k : L} :
    LevelEdit R (fun e => layout (edgeMap (fun s => f s) e)) k
      (reindex (fun s => f s) a) (reindex (fun s => f s) b) ↔ LevelEdit R layout k a b := by
  constructor
  · intro h
    have he (e : Edge W) : edgeMap (fun s => f s) (edgeMap (fun s => (f s).symm) e) = e := by
      rcases e with ⟨⟨s,x⟩,⟨t,y⟩⟩
      exact Prod.ext (congrArg (Sigma.mk s) ((f s).apply_symm_apply x))
        (congrArg (Sigma.mk t) ((f t).apply_symm_apply y))
    refine ⟨?_,?_⟩
    · intro e hn
      have hh := h.1 (edgeMap (fun s => (f s).symm) e) (by change layout (edgeMap (fun s => f s) (edgeMap (fun s => (f s).symm) e)) ≠ some k; rwa [he e])
      simp only [colour_reindex] at hh
      exact Eq.mp (congrArg (fun p : Edge W => colour (A := A) b p = colour (A := A) a p) (he e)) hh
    · intro e hn
      have hh := h.2 (edgeMap (fun s => (f s).symm) e) (by change layout (edgeMap (fun s => f s) (edgeMap (fun s => (f s).symm) e)) = some k; rwa [he e])
      simp only [colour_reindex] at hh
      exact Eq.mp (congrArg (fun p : Edge W => R.Includes k (colour a p) (colour b p)) (he e)) hh
  · exact reindex_levelEdit R layout (fun s => f s)

end NspFormalization.ProfileNormalization
