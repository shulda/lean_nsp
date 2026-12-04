import NspFormalization.CutCompletion
import NspFormalization.CutGeometry

namespace NspFormalization.CutRigidity

open SignedWalks DirectedWalks

universe u v w k
variable {D : Type u} {A : Type v} {G : Type w}

/-- The order automorphisms supplied by an action. Only the displayed
    invariance, transitivity and orbit hypotheses are needed below. -/
abbrev Action (G : Type w) (D : Type u) [LinearOrder D] := G → D ≃o D

variable [LinearOrder D] [LinearOrder A]

def Transitive (act : Action G D) : Prop := ∀ x y, ∃ g, act g x = y

def Invariant (act : Action G D) (R : D → D → Prop) : Prop :=
  ∀ g x y, R (act g x) (act g y) ↔ R x y

def Primitive (act : Action G D) : Prop :=
  ∀ E : Setoid D, Invariant act E.r → (∃ x y, E.r x y ∧ x ≠ y) → ∀ x y, E.r x y

/-- A finite family of representatives of ordered pair orbits. -/
def FinitePairs (act : Action G D) : Prop :=
  ∃ reps : List (D × D), ∀ x y, ∃ p ∈ reps, ∃ g, act g p.1 = x ∧ act g p.2 = y

/-- The two orientations are the only invariant strict linear orders. -/
def UniqueOrder (act : Action G D) : Prop :=
  ∀ R : D → D → Prop, (∀ x, ¬ R x x) →
    (∀ x y z, R x y → R y z → R x z) →
    (∀ x y, x ≠ y → R x y ∨ R y x) → Invariant act R →
    (∀ x y, R x y ↔ x < y) ∨ (∀ x y, R x y ↔ y < x)

def Equivariant (act : Action G D) (tar : Action G A) (f : D → A) : Prop :=
  ∀ g x, f (act g x) = tar g (f x)

def DenseImage (f : D → A) : Prop := ∀ a b, a < b → ∃ x, a < f x ∧ f x < b

/-- A finite orbital palette with actual alignment gives finite pair representatives. -/
theorem finitePairs_of_colours {K : Type k} [Finite K] (act : Action G D) (col : D → D → K)
    (align : ∀ a b c d, col a b = col c d → ∃ g, act g a = c ∧ act g b = d) :
    FinitePairs act := by
  classical
  let C := {c : K // ∃ a b, col a b = c}
  let : Fintype C := Fintype.ofFinite _
  let rep (c : C) : D × D :=
    (Classical.choose c.property, Classical.choose (Classical.choose_spec c.property))
  have spec (c : C) : col (rep c).1 (rep c).2 = c.val :=
    Classical.choose_spec (Classical.choose_spec c.property)
  refine ⟨Finset.univ.toList.map rep, ?_⟩
  intro x y
  let c : C := ⟨col x y, x, y, rfl⟩
  exact ⟨rep c, List.mem_map.mpr ⟨c, by simp, rfl⟩, align _ _ x y (spec c)⟩

/-- Graph connectivity plus finitely many pair orbits gives a uniform
    finite diameter, with respect to the actual edge relation. -/
theorem bounded_diameter (act : Action G D) (hf : FinitePairs act)
    (R : D → D → Prop) (hi : Invariant act R) (hc : StronglyConnected R) :
    ∃ n : Nat, ∀ x y, ∃ m ≤ n, Directed R x m y := by
  obtain ⟨reps, hrep⟩ := hf
  have bound (ps : List (D × D)) : ∃ n : Nat, ∀ p ∈ ps, ∃ m ≤ n, Directed R p.1 m p.2 := by
    induction ps with
    | nil => exact ⟨0, by simp⟩
    | cons p ps ih =>
      obtain ⟨n, hn⟩ := hc p.1 p.2
      obtain ⟨m, hm⟩ := ih
      refine ⟨max n m, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨n, Nat.le_max_left _ _, hn⟩
      · obtain ⟨l, hl, hw⟩ := hm q hq
        exact ⟨l, le_trans hl (Nat.le_max_right _ _), hw⟩
  obtain ⟨n, hn⟩ := bound reps
  refine ⟨n, ?_⟩
  intro x y
  obtain ⟨p,hp,g,hx,hy⟩ := hrep x y
  obtain ⟨m,hm,hw⟩ := hn p hp
  refine ⟨m,hm,?_⟩
  have h := hw.map (act g) (fun a b h => (hi g a b).mpr h)
  rwa [hx,hy] at h

/-- Any invariant symmetric graph with one nonloop edge is connected
    under a primitive action. -/
theorem connected_of_primitive (act : Action G D) (hp : Primitive act)
    (R : D → D → Prop) (hi : Invariant act R)
    (hs : ∀ x y, R x y → R y x) (hne : ∃ x y, R x y ∧ x ≠ y) :
    StronglyConnected R := by
  let E := CutGeometry.componentSetoid R (fun x y h => ⟨1, Directed.edge (hs x y h)⟩)
  have hE : Invariant act E.r := by
    intro g x y
    change (∃ n, Directed R (act g x) n (act g y)) ↔ ∃ n, Directed R x n y
    constructor
    · rintro ⟨n,h⟩
      have h' := h.map (act g).symm (fun a b hab => by
        apply (hi g ((act g).symm a) ((act g).symm b)).mp
        simpa using hab)
      exact ⟨n, by simpa using h'⟩
    · rintro ⟨n,h⟩
      exact ⟨n,h.map (act g) (fun a b hab => (hi g a b).mpr hab)⟩
  obtain ⟨x,y,hxy,hne⟩ := hne
  exact hp E hE ⟨x,y,⟨1,Directed.edge hxy⟩,hne⟩

/-- Pulling back an order by an equivariant injection gives an invariant
    strict linear order. -/
theorem monotone_or_antitone (act : Action G D) (tar : Action G A)
    (hu : UniqueOrder act) (f : D → A) (hf : Function.Injective f)
    (he : Equivariant act tar f) : StrictMono f ∨ StrictAnti f := by
  have h := hu (fun x y => f x < f y) (fun _ => lt_irrefl _)
    (fun _ _ _ => lt_trans) (fun x y hn => lt_or_gt_of_ne (fun h => hn (hf h)))
    (by intro g x y; change f (act g x) < f (act g y) ↔ f x < f y; rw [he g x,he g y]; exact (tar g).strictMono.lt_iff_lt)
  rcases h with h | h
  · exact Or.inl (fun x y hxy => (h x y).mpr hxy)
  · exact Or.inr (fun x y hxy => (h y x).mpr hxy)

/-- Edges lie strictly between a point and its displaced image, in either direction. -/
def intervalEdge (f g : D → A) (x y : D) : Prop :=
  (f x < f y ∧ f y < g x) ∨ (f y < f x ∧ f x < g y)

omit [LinearOrder D] in
theorem intervalEdge_symm (f g : D → A) (x y : D) :
    intervalEdge f g x y → intervalEdge f g y x := by
  intro h; exact h.elim Or.inr Or.inl

omit [LinearOrder D] in
/-- All walks of bounded length stay in an upper bounded part of the order.
    No completeness or Archimedean property of the ambient order is needed. -/
theorem interval_walk_bound [NoMaxOrder A] (f g : D → A)
    (hd : DenseImage f) (hfg : ∀ x, f x < g x)
    (hm : ∀ x y, f x ≤ f y → g x ≤ g y) (n : Nat) (b : D) :
    ∃ c : D, ∀ x y k, k ≤ n → f x ≤ f b → Directed (intervalEdge f g) x k y → f y ≤ f c := by
  induction n generalizing b with
  | zero =>
    refine ⟨b, ?_⟩
    intro x y k hk hx hw
    have he : k = 0 := by omega
    subst k
    rw [← hw.nil_eq]
    exact hx
  | succ n ih =>
    obtain ⟨z,hz⟩ := exists_gt (g b)
    obtain ⟨b',hb',_⟩ := hd _ _ hz
    have hbb : f b ≤ f b' := le_of_lt ((hfg b).trans hb')
    obtain ⟨c,hc⟩ := ih b'
    refine ⟨c, ?_⟩
    intro x y k hk hx hw
    cases hw with
    | nil => exact hc _ _ 0 (Nat.zero_le _) (hx.trans hbb) (.nil _)
    | @cons x z y k he hw =>
      apply hc z y k (by omega) _ hw
      rcases he with he | he
      · exact le_of_lt (lt_of_lt_of_le he.2 ((hm x b hx).trans (le_of_lt hb')))
      · exact (le_of_lt he.1).trans (hx.trans hbb)

/-- The rigidity argument for two strictly displaced equivariant maps,
    already expressed in the order induced by the first map. -/
theorem no_displacement [NoMaxOrder A] [Nonempty D]
    (act : Action G D) (tar : Action G A) (hp : Primitive act) (hf : FinitePairs act)
    (f g : D → A) (ef : Equivariant act tar f) (eg : Equivariant act tar g)
    (hd : DenseImage f) (hfg : ∀ x, f x < g x)
    (hm : ∀ x y, f x ≤ f y → g x ≤ g y) : False := by
  classical
  let R := intervalEdge f g
  have hi : Invariant act R := by
    intro a x y
    change intervalEdge f g (act a x) (act a y) ↔ intervalEdge f g x y
    simp only [intervalEdge,ef a,eg a,(tar a).strictMono.lt_iff_lt]
  let x : D := Classical.choice inferInstance
  obtain ⟨y,hxy,hyg⟩ := hd _ _ (hfg x)
  have he : R x y := Or.inl ⟨hxy,hyg⟩
  have hne : x ≠ y := fun h => (lt_irrefl _ : ¬ f x < f x) (h ▸ hxy)
  obtain ⟨n,hn⟩ := bounded_diameter act hf R hi
    (connected_of_primitive act hp R hi (intervalEdge_symm f g) ⟨x,y,he,hne⟩)
  obtain ⟨b,hb⟩ := interval_walk_bound f g hd hfg hm n x
  obtain ⟨z,hz⟩ := exists_gt (f b)
  obtain ⟨t,ht,_⟩ := hd _ _ hz
  obtain ⟨m,hm',hw⟩ := hn x t
  exact (not_le_of_gt ht) (hb x t m hm' (le_refl _) hw)

/-- Equivariant dense injections into an endpoint-free ordered target
    are unique under the stated primitive finite-orbit hypotheses. -/
theorem rigid_dense [NoMaxOrder A] (act : Action G D) (tar : Action G A)
    (ht : Transitive act) (hp : Primitive act) (hf : FinitePairs act) (hu : UniqueOrder act)
    (f g : D → A) (fi : Function.Injective f) (gi : Function.Injective g)
    (ef : Equivariant act tar f) (eg : Equivariant act tar g)
    (df : DenseImage f) (dg : DenseImage g) : f = g := by
  classical
  have impossible (p q : D → A) (pi : Function.Injective p) (qi : Function.Injective q)
      (ep : Equivariant act tar p) (eq : Equivariant act tar q)
      (dp : DenseImage p) (x : D) (hx : p x < q x) : False := by
    let : Nonempty D := ⟨x⟩
    have hlt (y : D) : p y < q y := by
      obtain ⟨a,ha⟩ := ht x y
      have h := (tar a).strictMono hx
      rwa [← ep,← eq,ha] at h
    have hmono : ∀ a b, p a ≤ p b → q a ≤ q b := by
      have opposite : ¬ (∀ a b, p a < p b → q b < q a) := by
        intro h
        obtain ⟨z,hz⟩ := exists_gt (q x)
        obtain ⟨y,hy,_⟩ := dp _ _ hz
        exact (not_lt_of_ge (le_of_lt (hlt y))) ((h x y ((hlt x).trans hy)).trans hy)
      rcases monotone_or_antitone act tar hu p pi ep with mp | mp <;>
        rcases monotone_or_antitone act tar hu q qi eq with mq | mq
      · intro a b h
        exact mq.monotone (mp.le_iff_le.mp h)
      · exfalso
        exact opposite (fun a b h => mq (mp.lt_iff_lt.mp h))
      · exfalso
        apply opposite
        intro a b h
        exact mq (by
          by_contra hn
          exact (not_le_of_gt h) (mp.antitone (le_of_not_gt hn)))
      · intro a b h
        apply mq.antitone
        by_contra hn
        exact (not_le_of_gt (mp (lt_of_not_ge hn))) h
    exact no_displacement act tar hp hf p q ep eq dp hlt hmono
  funext x
  rcases lt_trichotomy (f x) (g x) with h | h | h
  · exact False.elim (impossible f g fi gi ef eg df x h)
  · exact h
  · exact False.elim (impossible g f gi fi eg ef dg x h)

/-- An action on the underlying order induces its action on open cuts. -/
def cutAction (act : Action G A) : Action G (OpenCut A) := fun g => OpenCut.mapIso (act g)

/-- The cut rigidity lemma in its original form. -/
theorem rigid_cut [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A]
    (act : Action G D) (tar : Action G A) (ht : Transitive act) (hp : Primitive act)
    (hf : FinitePairs act) (hu : UniqueOrder act) (f g : D → OpenCut A)
    (fi : Function.Injective f) (gi : Function.Injective g)
    (ef : Equivariant act (cutAction tar) f) (eg : Equivariant act (cutAction tar) g)
    (df : DenseImage f) (dg : DenseImage g) : f = g :=
  rigid_dense act (cutAction tar) ht hp hf hu f g fi gi ef eg df dg

/-- A constant equivariant map into proper cuts would contradict
    transitivity of the target action. -/
theorem injective_cut_of_primitive [Nonempty D] (act : Action G D) (tar : Action G A)
    (hp : Primitive act) (ht : Transitive tar) (f : D → OpenCut A)
    (he : Equivariant act (cutAction tar) f) : Function.Injective f := by
  classical
  intro x y hxy
  by_contra hn
  let E : Setoid D := ⟨fun a b => f a = f b, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩
  have hi : Invariant act E.r := by
    intro g a b
    change f (act g a) = f (act g b) ↔ f a = f b
    rw [he g a, he g b]
    exact (cutAction tar g).injective.eq_iff
  have hc := hp E hi ⟨x,y,hxy,hn⟩
  obtain ⟨a,ha⟩ := (f x).nonempty
  obtain ⟨b,hb⟩ := (f x).proper
  obtain ⟨g,hg⟩ := ht a b
  have hfix : OpenCut.map (tar g) (f x) = f x := (he g x).symm.trans (hc (act g x) x)
  have hmem : tar g a ∈ OpenCut.map (tar g) (f x) := by
    rw [OpenCut.mem_map, (tar g).symm_apply_apply]
    exact ha
  rw [hfix,hg] at hmem
  exact hb hmem

/-- The absence of image cuts in a nonempty interval would identify
    distinct points under the comparison equivalence. -/
theorem dense_cut_of_primitive [DenselyOrdered A] [NoMinOrder A] [Nonempty D]
    (act : Action G D) (tar : Action G A) (hp : Primitive tar)
    (f : D → OpenCut A) (he : Equivariant act (cutAction tar) f) : DenseImage f := by
  classical
  intro L U hlu
  by_contra hn
  obtain ⟨a,hLa,haU⟩ := OpenCut.principal_dense hlu
  obtain ⟨b,hab,hbU⟩ := OpenCut.principal_dense haU
  have hne : a ≠ b := fun h => (lt_irrefl _ : ¬ OpenCut.principal a < OpenCut.principal a) (h ▸ hab)
  let E : Setoid A := ⟨fun a b => ∀ d, a ∈ f d ↔ b ∈ f d,
    ⟨fun _ _ => Iff.rfl,fun h d => (h d).symm,fun h k d => (h d).trans (k d)⟩⟩
  have hi : Invariant tar E.r := by
    intro g a b
    change (∀ d, tar g a ∈ f d ↔ tar g b ∈ f d) ↔ ∀ d, a ∈ f d ↔ b ∈ f d
    have trans (d : D) (z : A) : tar g z ∈ f (act g d) ↔ z ∈ f d := by
      rw [he g d]
      change tar g z ∈ OpenCut.map (tar g) (f d) ↔ z ∈ f d
      simp
    constructor
    · intro h d
      exact (trans d a).symm.trans ((h (act g d)).trans (trans d b))
    · intro h d
      obtain ⟨e,he'⟩ := (act g).surjective d
      rw [← he']
      exact (trans e a).trans ((h e).trans (trans e b).symm)
  have hrel : E.r a b := by
    intro d
    have notmid : ¬ (L < f d ∧ f d < U) := fun h => hn ⟨d,h⟩
    constructor
    · intro ha
      by_contra hb
      have h₁ : L < f d := hLa.trans (OpenCut.principal_lt_iff.mpr ha)
      have h₂ : f d ≤ OpenCut.principal b := fun z hz => OpenCut.lt_of_mem_notMem hz hb
      exact notmid ⟨h₁,lt_of_le_of_lt h₂ hbU⟩
    · intro hb
      exact (f d).lower (le_of_lt (OpenCut.principal_strictMono.lt_iff_lt.mp hab)) hb
  have hc := hp E hi ⟨a,b,hrel,hne⟩
  let d : D := Classical.choice inferInstance
  obtain ⟨x,hx⟩ := (f d).nonempty
  obtain ⟨y,hy⟩ := (f d).proper
  exact hy ((hc x y d).mp hx)

/-- In the primitive transitive case on both sides, the density and
    injectivity hypotheses of rigidity follow from equivariance. -/
theorem rigid_primitive_cut [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A] [Nonempty D]
    (act : Action G D) (tar : Action G A) (ht : Transitive act) (hp : Primitive act)
    (tt : Transitive tar) (tp : Primitive tar) (hf : FinitePairs act) (hu : UniqueOrder act)
    (f g : D → OpenCut A) (ef : Equivariant act (cutAction tar) f)
    (eg : Equivariant act (cutAction tar) g) : f = g :=
  rigid_cut act tar ht hp hf hu f g
    (injective_cut_of_primitive act tar hp tt f ef) (injective_cut_of_primitive act tar hp tt g eg)
    ef eg (dense_cut_of_primitive act tar tp f ef) (dense_cut_of_primitive act tar tp g eg)

end NspFormalization.CutRigidity
