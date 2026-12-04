import NspFormalization.RecurrentSeparation

namespace NspFormalization.CutGeometry
open SignedWalks DirectedWalks
universe u w
variable {α : Type u} {K : Type w}

abbrev CutClass (E : Setoid α) (o : α) := {x : α // E.r o x}

def ColourInvariant (col : α → α → K) (E : Setoid α) : Prop :=
  ∀ a b c d, col a b = col c d → (E.r a b ↔ E.r c d)

def Refines (F E : Setoid α) : Prop := ∀ a b, F.r a b → E.r a b

def MinimalCut (col : α → α → K) (E : Setoid α) : Prop :=
  ColourInvariant col E ∧ (∃ x y, E.r x y ∧ x ≠ y) ∧
  ∀ F : Setoid α, ColourInvariant col F → Refines F E →
    (∃ x y, F.r x y ∧ x ≠ y) → Refines E F

def PairAlign (col : α → α → K) : Prop :=
  ∀ a b c d, col a b = col c d → ∃ e : α ≃ α,
    e a = c ∧ e b = d ∧ ∀ x y, col (e x) (e y) = col x y

def PointAlign (col : α → α → K) : Prop :=
  ∀ a b, ∃ e : α ≃ α, e a = b ∧ ∀ x y, col (e x) (e y) = col x y

theorem PointAlign.of_pair {col : α → α → K} (ha : PairAlign col)
    (hd : ∀ a b, col a a = col b b) : PointAlign col := by
  intro a b
  obtain ⟨e,he,_,hcol⟩ := ha a a b b (hd a b)
  exact ⟨e,he,hcol⟩

/-- Every pair in a cut class can be moved into the selected class by
    aligning its first endpoint with the root. -/
theorem align_to_class {col : α → α → K} (ha : PointAlign col)
    {E : Setoid α} (hE : ColourInvariant col E) (o a b : α) (hab : E.r a b) :
    ∃ x y : CutClass E o, col a b = col x.val y.val := by
  obtain ⟨e,he,hcol⟩ := ha a o
  have hy : E.r o (e b) := by
    rw [← he]
    exact (hE _ _ _ _ (hcol a b)).mpr hab
  exact ⟨⟨o,E.iseqv.refl o⟩,⟨e b,hy⟩,by change col a b = col o (e b); rw [← he,hcol]⟩

/-- An equivalence on one class given by its internal orbital colours
    extends canonically to an invariant refinement of the ambient cut. -/
def LiftRel (col : α → α → K) (E : Setoid α) (o : α)
    (F : Setoid (CutClass E o)) (a b : α) : Prop :=
  E.r a b ∧ ∃ x y : CutClass E o, F.r x y ∧ col a b = col x.val y.val

noncomputable def liftSetoid {col : α → α → K} (ha : PointAlign col)
    {E : Setoid α} (hE : ColourInvariant col E) (o : α)
    (F : Setoid (CutClass E o)) (hF : ColourInvariant (fun x y : CutClass E o => col x.val y.val) F) : Setoid α where
  r := LiftRel col E o F
  iseqv := by
    have transported (a b : α) (e : α ≃ α) (hcol : ∀ x y, col (e x) (e y) = col x y)
        (ha : E.r o (e a)) (hb : E.r o (e b)) :
        LiftRel col E o F a b ↔ F.r ⟨e a,ha⟩ ⟨e b,hb⟩ := by
      constructor
      · rintro ⟨_,x,y,hxy,he⟩
        exact (hF _ _ x y ((hcol a b).trans he)).mpr hxy
      · intro h
        exact ⟨(hE a b _ _ (hcol a b).symm).mpr (E.iseqv.trans (E.iseqv.symm ha) hb),_,_,h,(hcol a b).symm⟩
    constructor
    · intro a
      obtain ⟨e,he,hcol⟩ := ha a o
      have h : E.r o (e a) := by rw [he]; exact E.iseqv.refl _
      exact (transported a a e hcol h h).mpr (F.iseqv.refl _)
    · intro a b hab
      obtain ⟨e,he,hcol⟩ := ha a o
      have h₁ : E.r o (e a) := by rw [he]; exact E.iseqv.refl _
      have h₂ : E.r o (e b) := by rw [← he]; exact (hE _ _ _ _ (hcol a b)).mpr hab.1
      exact (transported b a e hcol h₂ h₁).mpr (F.iseqv.symm ((transported a b e hcol h₁ h₂).mp hab))
    · intro a b c hab hbc
      obtain ⟨e,he,hcol⟩ := ha a o
      have h₁ : E.r o (e a) := by rw [he]; exact E.iseqv.refl _
      have h₂ : E.r o (e b) := by rw [← he]; exact (hE _ _ _ _ (hcol a b)).mpr hab.1
      have h₃ : E.r o (e c) := by rw [← he]; exact (hE _ _ _ _ (hcol a c)).mpr (E.iseqv.trans hab.1 hbc.1)
      exact (transported a c e hcol h₁ h₃).mpr (F.iseqv.trans ((transported a b e hcol h₁ h₂).mp hab)
        ((transported b c e hcol h₂ h₃).mp hbc))

theorem lift_invariant {col : α → α → K} (ha : PointAlign col) {E : Setoid α}
    (hE : ColourInvariant col E) (o : α) (F : Setoid (CutClass E o))
    (hF : ColourInvariant (fun x y : CutClass E o => col x.val y.val) F) :
    ColourInvariant col (liftSetoid ha hE o F hF) := by
  intro a b c d he
  change LiftRel col E o F a b ↔ LiftRel col E o F c d
  unfold LiftRel
  rw [hE a b c d he,he]

theorem lift_restrict {col : α → α → K} (ha : PointAlign col) {E : Setoid α}
    (hE : ColourInvariant col E) (o : α) (F : Setoid (CutClass E o))
    (hF : ColourInvariant (fun x y : CutClass E o => col x.val y.val) F)
    (x y : CutClass E o) : (liftSetoid ha hE o F hF).r x.val y.val ↔ F.r x y := by
  change LiftRel col E o F x.val y.val ↔ _
  constructor
  · rintro ⟨_,a,b,hab,he⟩
    exact (hF x y a b he).mpr hab
  · intro h
    exact ⟨E.iseqv.trans (E.iseqv.symm x.property) y.property,x,y,h,rfl⟩

/-- The selected class of a least nontrivial cut is primitive for its
    internal orbital palette. -/
theorem class_primitive {col : α → α → K} (ha : PointAlign col) {E : Setoid α}
    (hmin : MinimalCut col E) (o : α) (F : Setoid (CutClass E o))
    (hF : ColourInvariant (fun x y : CutClass E o => col x.val y.val) F)
    (hn : ∃ x y, F.r x y ∧ x ≠ y) : ∀ x y, F.r x y := by
  let G := liftSetoid ha hmin.1 o F hF
  obtain ⟨x,y,hxy,hne⟩ := hn
  have hG := hmin.2.2 G (lift_invariant ha hmin.1 o F hF) (fun _ _ h => h.1)
    ⟨x.val,y.val,(lift_restrict ha hmin.1 o F hF x y).mpr hxy,fun he => hne (Subtype.ext he)⟩
  intro x y
  exact (lift_restrict ha hmin.1 o F hF x y).mp (hG _ _ (E.iseqv.trans (E.iseqv.symm x.property) y.property))

/-- Infinite least-cut classes have no proper finite invariant quotient. -/
theorem class_no_finite {col : α → α → K} (ha : PointAlign col) {E : Setoid α}
    (hmin : MinimalCut col E) (o : α) [Infinite (CutClass E o)] (F : Setoid (CutClass E o))
    (hF : ColourInvariant (fun x y : CutClass E o => col x.val y.val) F) (hf : Finite (Quotient F)) :
    ∀ x y, F.r x y := by
  classical
  apply class_primitive ha hmin o F hF
  by_contra hn
  have hinj : Function.Injective (Quotient.mk F) := by
    intro a b h
    by_contra hne
    exact hn ⟨a,b,Quotient.exact h,hne⟩
  let : Finite (CutClass E o) := Finite.of_injective _ hinj
  exact not_finite (CutClass E o)

/-- Strong reachability is an equivalence whenever every edge returns. -/
def componentSetoid (R : Digraph α) (hret : ∀ x y, R x y → ∃ n, Directed R y n x) : Setoid α where
  r x y := ∃ n, Directed R x n y
  iseqv := by
    have rev {x y : α} {n : Nat} (h : Directed R x n y) : ∃ m, Directed R y m x := by
      induction h with
      | nil x => exact ⟨0,.nil x⟩
      | cons h _ ih =>
        obtain ⟨m,hm⟩ := ih
        obtain ⟨k,hk⟩ := hret _ _ h
        exact ⟨_,hm.append hk⟩
    exact ⟨fun x => ⟨0,.nil x⟩,fun ⟨_,h⟩ => rev h,fun ⟨_,h⟩ ⟨_,g⟩ => ⟨_,h.append g⟩⟩

/-- An actual diversity orbital inside the bottom cut is connected on
    each class by minimality, provided all its edges return. -/
theorem class_strong {col : α → α → K} (ha : PairAlign col) {E : Setoid α}
    (hmin : MinimalCut col E) (o : α) (x y : CutClass E o) (hne : x ≠ y)
    (hrec : ∀ a b : α, ∃ n, Directed (fun p q => col p q = col a b) b n a) :
    StronglyConnected (fun a b : CutClass E o => col a.val b.val = col x.val y.val) := by
  let R : Digraph α := fun a b => col a b = col x.val y.val
  have hinside (a b : α) (h : R a b) : E.r a b := (hmin.1 _ _ _ _ h).mpr (E.iseqv.trans (E.iseqv.symm x.property) y.property)
  have hret (a b : α) (h : R a b) : ∃ n, Directed R b n a := by
    obtain ⟨n,hn⟩ := hrec a b
    exact ⟨n,hn.map id (fun p q hp => hp.trans h)⟩
  let F := componentSetoid R hret
  have hF : ColourInvariant col F := by
    intro a b c d h
    obtain ⟨e,ha,hb,hcol⟩ := ha a b c d h
    constructor
    · rintro ⟨n,hn⟩
      exact ⟨n,by simpa only [ha,hb] using hn.map e (fun p q hp => (hcol p q).trans hp)⟩
    · rintro ⟨n,hn⟩
      have he (p q : α) : R p q → R (e.symm p) (e.symm q) := by
        intro hp
        change col p q = _ at hp
        change col (e.symm p) (e.symm q) = _
        rw [← hcol (e.symm p) (e.symm q),e.apply_symm_apply,e.apply_symm_apply]
        exact hp
      have ha' : e.symm c = a := by rw [← ha,e.symm_apply_apply]
      have hb' : e.symm d = b := by rw [← hb,e.symm_apply_apply]
      exact ⟨n,by simpa only [ha',hb'] using hn.map e.symm he⟩
  have href : Refines F E := by
    intro a b h
    obtain ⟨n,hn⟩ := h
    induction hn with
    | nil => exact E.iseqv.refl _
    | cons h _ ih => exact E.iseqv.trans (hinside _ _ h) ih
  have hFE := hmin.2.2 F hF href ⟨x.val,y.val,⟨1,Directed.edge rfl⟩,fun he => hne (Subtype.ext he)⟩
  have liftwalk {a b : α} {n : Nat} (h : Directed R a n b) (ha : E.r o a) :
      ∃ hb : E.r o b, Directed (fun p q : CutClass E o => col p.val q.val = col x.val y.val) ⟨a,ha⟩ n ⟨b,hb⟩ := by
    induction h with
    | nil => exact ⟨ha,.nil _⟩
    | cons he _ ih =>
      obtain ⟨hb,hb'⟩ := ih (E.iseqv.trans ha (hinside _ _ he))
      exact ⟨hb,.cons he hb'⟩
  intro a b
  obtain ⟨n,hn⟩ := hFE a.val b.val (E.iseqv.trans (E.iseqv.symm a.property) b.property)
  obtain ⟨_,hh⟩ := liftwalk hn a.property
  exact ⟨n,hh⟩

/-- There is a least nontrivial cut in any finite palette with linearly
    ordered invariant equivalences. Minimality itself needs no chain. -/
theorem exists_minimalCut [Finite K] (col : α → α → K) (hn : ∃ a b : α, a ≠ b) :
    ∃ E : Setoid α, MinimalCut col E := by
  classical
  let : Fintype K := Fintype.ofFinite K
  let colors (E : Setoid α) : Finset K := Finset.univ.filter (fun k => ∃ a b, E.r a b ∧ col a b = k)
  have hnonempty : ∃ n : Nat, ∃ E : Setoid α, ColourInvariant col E ∧
      (∃ x y, E.r x y ∧ x ≠ y) ∧ (colors E).card = n := by
    let U : Setoid α := ⟨fun _ _ => True,⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩⟩
    obtain ⟨a,b,hab⟩ := hn
    exact ⟨(colors U).card,U,fun _ _ _ _ _ => Iff.rfl,⟨a,b,trivial,hab⟩,rfl⟩
  obtain ⟨E,hE,hdiv,hcard⟩ := Nat.find_spec hnonempty
  refine ⟨E,hE,hdiv,?_⟩
  intro F hF href hFn
  have sub : colors F ⊆ colors E := by
    intro k hk
    obtain ⟨_,a,b,hab,hc⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,b,href _ _ hab,hc⟩
  have hc : (colors E).card ≤ (colors F).card := by
    rw [hcard]
    exact Nat.find_min' hnonempty ⟨F,hF,hFn,rfl⟩
  have he := Finset.eq_of_subset_of_card_le sub hc
  intro a b hab
  have hm : col a b ∈ colors E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,b,hab,rfl⟩
  rw [← he] at hm
  obtain ⟨_,c,d,hcd,hd⟩ := Finset.mem_filter.mp hm
  exact (hF c d a b hd).mp hcd

/-- The selected minimal cut is least among nontrivial cuts in a chain. -/
theorem minimal_least {col : α → α → K} {E : Setoid α} (hE : MinimalCut col E)
    (hchain : ∀ F G : Setoid α, ColourInvariant col F → ColourInvariant col G → Refines F G ∨ Refines G F)
    (F : Setoid α) (hF : ColourInvariant col F) (hn : ∃ a b, F.r a b ∧ a ≠ b) : Refines E F := by
  rcases hchain F E hF hE.1 with h | h
  · exact hE.2.2 F hF h hn
  · exact h

/-- A nontrivial invariant equivalence on a transitive palette has no
    singleton class. -/
theorem classes_nontrivial {col : α → α → K} (ha : PointAlign col) {E : Setoid α}
    (hE : ColourInvariant col E) (hn : ∃ a b, E.r a b ∧ a ≠ b) :
    ∀ x, ∃ y, E.r x y ∧ x ≠ y := by
  obtain ⟨a,b,hab,hne⟩ := hn
  intro x
  obtain ⟨e,he,hcol⟩ := ha a x
  refine ⟨e b,?_,?_⟩
  · rw [← he]; exact (hE _ _ _ _ (hcol a b)).mpr hab
  · rw [← he]; exact fun h => hne (e.injective h)

end NspFormalization.CutGeometry
