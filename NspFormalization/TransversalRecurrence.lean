import NspFormalization.TransversalCuts

namespace NspFormalization.TransversalRecurrence
open DirectedWalks
universe v
variable {α : Type v} {R : α → α → Prop}

/-- Read a directed walk as an indexed path, with specified endpoints. -/
theorem path_of_walk {x y : α} {n : Nat} (h : Directed R x n y) :
    ∃ a : Nat → α, a 0 = x ∧ a n = y ∧ ∀ i < n, R (a i) (a (i+1)) := by
  induction h with
  | nil x => exact ⟨fun _ => x,rfl,rfl,by omega⟩
  | @cons x y z n h htail ih =>
    obtain ⟨a,ha,hz,he⟩ := ih
    let b : Nat → α := fun i => if i = 0 then x else a (i-1)
    refine ⟨b,by simp [b],by simp [b,hz],?_⟩
    intro i hi
    cases i with
    | zero => simpa [b,ha] using h
    | succ i => simpa [b] using he i (by omega)

/-- Conversely, the indexed edges define the directed walk. -/
theorem walk_of_path (a : Nat → α) (n : Nat) (h : ∀ i < n, R (a i) (a (i+1))) :
    Directed R (a 0) n (a n) := by
  induction n generalizing a with
  | zero => exact .nil _
  | succ n ih =>
    let b (i : Nat) := a (i+1)
    exact .cons (h 0 (by omega)) (ih b (fun i hi => h (i+1) (by omega)))

/-- A closed indexed path has a periodic extension with the same edges. -/
theorem periodic_edges (a : Nat → α) {n : Nat} (hn : 0 < n) (hc : a n = a 0)
    (he : ∀ i < n, R (a i) (a (i+1))) :
    ∀ i, R (a (i % n)) (a ((i+1) % n)) := by
  intro i
  have hlt : i % n < n := Nat.mod_lt _ hn
  have hmod : (i+1) % n = (i % n+1) % n := by
    rw [Nat.add_mod, Nat.add_mod (i % n) 1 n, Nat.mod_mod]
  rw [hmod]
  by_cases h : i % n+1 = n
  · rw [h,Nat.mod_self]
    have ht := he _ hlt
    rw [h,hc] at ht
    exact ht
  · rw [Nat.mod_eq_of_lt (by omega : i % n+1 < n)]
    exact he _ hlt

/-- Fold the first `m+1` cyclic shifts of an indexed word. -/
def fold (j : α → α → α) (a : Nat → α) : Nat → Nat → α
  | 0,i => a i
  | m+1,i => j (fold j a m i) (a (i+(m+1)))

theorem fold_edges (j : α → α → α) (a : Nat → α)
    (hj : ∀ x y z w, R x y → R z w → R (j x z) (j y w)) (he : ∀ i, R (a i) (a (i+1))) :
    ∀ m i, R (fold j a m i) (fold j a m (i+1)) := by
  intro m
  induction m with
  | zero => exact he
  | succ m ih =>
    intro i
    apply hj _ _ _ _ (ih i)
    have heq : i+1+(m+1) = i+(m+1)+1 := by omega
    rw [heq]
    exact he _

theorem fold_period (j : α → α → α) (a : Nat → α) {n : Nat}
    (hp : ∀ i, a (i+n) = a i) : ∀ m i, fold j a m (i+n) = fold j a m i := by
  intro m
  induction m with
  | zero => exact hp
  | succ m ih =>
    intro i
    simp only [fold,ih]
    have heq : i+n+(m+1) = i+(m+1)+n := by omega
    rw [heq,hp]

theorem fold_reflect (j : α → α → α) (a : Nat → α) (E : Setoid α)
    (hj : ∀ x y z w, E.r (j x z) (j y w) → E.r x y ∧ E.r z w) :
    ∀ m i l, E.r (fold j a m i) (fold j a m l) → ∀ k ≤ m, E.r (a (i+k)) (a (l+k)) := by
  intro m
  induction m with
  | zero =>
    intro i l h k hk
    have hk0 : k = 0 := by omega
    subst k
    simpa [fold] using h
  | succ m ih =>
    intro i l h k hk
    have h' := hj _ _ _ _ h
    by_cases hkm : k = m+1
    · simpa [hkm] using h'.2
    · exact ih i l h'.1 k (by omega)

/-- The unique owner at position zero separates all pairs of positions
    after folding cyclic shifts. -/
theorem fold_separated (j : α → α → α) (a : Nat → α) (E : Setoid α) {n : Nat}
    (hp : a n = a 0) (hf : ∀ i, 0 < i → i < n → ¬ E.r (a i) (a 0))
    (hj : ∀ x y z w, E.r (j x z) (j y w) → E.r x y ∧ E.r z w)
    {i l : Nat} (hi : i < n) (hl : l < n)
    (h : E.r (fold j a n i) (fold j a n l)) : i = l := by
  have less (i l : Nat) (hl : l < n) (hil : i < l)
      (h : E.r (fold j a n i) (fold j a n l)) : False := by
    have hk := fold_reflect j a E hj n i l h (n-l) (by omega)
    have heq : l+(n-l) = n := by omega
    rw [heq,hp] at hk
    exact hf _ (by omega) (by omega) hk
  rcases Nat.lt_trichotomy i l with he | he | he
  · exact (less i l hl he h).elim
  · exact he
  · exact (less l i hi he (E.iseqv.symm h)).elim


/-- The selected fine colour has a positive closed directed walk. -/
def Returns (R : α → α → Prop) : Prop := ∃ x : α, ∃ n : Nat, 0 < n ∧ Directed R x n x

/-- A periodic walk with a fresh owner can be folded into a separated one. -/
theorem separated_path (E : Setoid α) (j : α → α → α) (a : Nat → α) {n : Nat}
    (hn : 0 < n) (hc : a n = a 0) (he : ∀ i < n, R (a i) (a (i+1)))
    (hf : ∀ i, 0 < i → i < n → ¬ E.r (a i) (a 0))
    (hj : ∀ x y z w, R x y → R z w → R (j x z) (j y w))
    (hjE : ∀ x y z w, E.r (j x z) (j y w) → E.r x y ∧ E.r z w) :
    ∃ b : Nat → α, b n = b 0 ∧ (∀ i < n, R (b i) (b (i+1))) ∧
      ∀ i l, i < n → l < n → E.r (b i) (b l) → i = l := by
  let w (i : Nat) := a (i % n)
  have wperiod (i : Nat) : w (i+n) = w i := by simp [w]
  have wzero : w n = w 0 := by simp [w]
  have wf (i : Nat) (hi : 0 < i) (hi' : i < n) : ¬ E.r (w i) (w 0) := by
    simpa [w,Nat.mod_eq_of_lt hi'] using hf i hi hi'
  refine ⟨fold j w n,?_,fun i _ => fold_edges j w hj (periodic_edges a hn hc he) n i,?_⟩
  · simpa using fold_period j w wperiod n 0
  · intro i l hi hl h
    exact fold_separated j w E wzero wf hjE hi hl h

section Native
open AgeExtensionSchedule CutGeometry TransversalAge BinaryExtraction PacketSwaps RootedGrid
open Cslib.Complexity
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {s : S}
variable {E : Setoid (X s)} {M : Model.{0,v,0} (language A s)}
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)] [Infinite (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hE : ColourInvariant (A.colour s s) E) (floor : TopCuts.AboveFloor A s E)
include hn hh hno hE floor

/-- Folding on the actual fine carrier needs only preservation of the
    selected external colour and reflection of equality of cut owners.
    In the packet case, evaluate on the single owner sort and lift. -/
theorem folding_data {p : A.Colour s s} {x y : X s}
    (hxy : A.colour s s x y = p) (hcross : ¬ E.r x y) :
    (∃ a b c : X s, A.colour s s a b = p ∧ A.colour s s b c = p ∧ A.colour s s a c = p) ∧
    ∃ j : X s → X s → X s,
      (∀ a b c d, A.colour s s a b = p → A.colour s s c d = p → A.colour s s (j a c) (j b d) = p) ∧
      (∀ a b c d, E.r (j a c) (j b d) → E.r a b ∧ E.r c d) := by
  classical
  by_cases hm : ∃ F : Setoid (X s), ColourInvariant (A.colour s s) F ∧ TwoPointClasses F
  · obtain ⟨F,hF,hTwo⟩ := hm
    let he := full_edge_transitive hh
    let hna := StandardNonhard.no_nae hno (fun _ => relocates_of_homogeneous hh)
    let P := Packet.ofCut hTwo hF he x
    have href : Refines P.setoid E := fun a b h => floor F hF hTwo a b
      ((Packet.ofCut_domain_iff hTwo hF he x a b).mp h)
    have hid : p ≠ A.identity s := fun h => hcross (((A.identity_iff s x y).mp (hxy.trans h)) ▸ E.iseqv.refl x)
    have hmate : p ≠ P.m := fun h => hcross (href x y (Or.inr ((P.reads x y).mp (hxy.trans h))))
    let q : P.External := ⟨p,hid,hmate⟩
    obtain ⟨f,hf,hc,hi⟩ := StandardSortFactors.owner_injection P he hna hh hn hno
    have ha := ModuleFreeInjection.pair_align (OwnerQuotient.homogeneous P he hna hh)
    have hread (a b : X s) : A.colour s s a b = p ↔ P.qcolour he hna (P.owner a) (P.owner b) = some q :=
      PacketSquares.external_iff P he hna q a b
    obtain ⟨a,b,c,hab,hbc,hac⟩ := SelfSquares.mono_triangle hf hi
      (show SelfSquares.Occurs (A := P.ownerPalette he hna) (s := ()) (some q) from ⟨P.owner x,P.owner y,(hread x y).mp hxy⟩)
    have lift_colour {a b : P.Owner} (h : P.qcolour he hna a b = some q) :
        A.colour s s (P.representative a) (P.representative b) = p := by
      apply (hread _ _).mpr
      rw [P.owner_representative,P.owner_representative]
      exact h
    refine ⟨⟨P.representative a,P.representative b,P.representative c,lift_colour hab,lift_colour hbc,lift_colour hac⟩,?_⟩
    let G : Setoid P.Owner := ⟨fun a b => E.r (P.representative a) (P.representative b),
      ⟨fun a => E.iseqv.refl _,fun h => E.iseqv.symm h,fun h h' => E.iseqv.trans h h'⟩⟩
    have hg : ColourInvariant ((P.ownerPalette he hna).colour () ()) G := by
      intro a b c d h
      apply hE
      exact (P.fine_qcolour he hna a b).symm.trans ((congrArg P.fine h).trans (P.fine_qcolour he hna c d))
    have hrep (a : X s) : E.r (P.representative (P.owner a)) a :=
      href _ _ ((P.owner_eq_iff _ _).mp (P.owner_representative _))
    have hown (a b : X s) : G.r (P.owner a) (P.owner b) ↔ E.r a b := by
      constructor
      · intro h; exact E.iseqv.trans (E.iseqv.symm (hrep a)) (E.iseqv.trans h (hrep b))
      · intro h; exact E.iseqv.trans (hrep a) (E.iseqv.trans h (E.iseqv.symm (hrep b)))
    let j (a b : X s) := P.representative (combine f () (P.owner a) (P.owner b))
    refine ⟨j,?_,?_⟩
    · intro a b c d hp hq
      exact lift_colour (SelfSquares.combine_same hf ((hread _ _).mp hp) ((hread _ _).mp hq))
    · intro a b c d h
      have h' : G.r (combine f () (P.owner a) (P.owner c)) (combine f () (P.owner b) (P.owner d)) := h
      obtain ⟨h₁,h₂⟩ := (SelfSquares.combine_cut_iff hf hc hi ha hg _ _ _ _).mp h'
      exact ⟨(hown _ _).mp h₁,(hown _ _).mp h₂⟩
  · obtain ⟨f,hf,hc,hi⟩ := StandardSortFactors.self_injection hh hn (fun F hF hTwo => hm ⟨F,hF,hTwo⟩) hno
    have ha := ModuleFreeInjection.pair_align (StandardSortFactors.self_homogeneous hh (s := s))
    have hmono := SelfSquares.mono_triangle hf hi
      (show SelfSquares.Occurs (A := StandardSortFactors.selfPalette A s) (s := ()) p from ⟨x,y,hxy⟩)
    exact ⟨hmono,combine f (),fun a b c d hp hq => SelfSquares.combine_same hf hp hq,
      fun a b c d h => (SelfSquares.combine_cut_iff hf hc hi ha hE a b c d).mp h⟩

omit hE floor hno hn [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)] [Infinite (X s)] in
/-- A realized transitive monochromatic triangle can be placed over any
    ordered pair of its colour by actual homogeneity. -/
theorem subdivide {p : A.Colour s s} {x y : X s}
    (hxy : A.colour s s x y = p)
    (hmono : ∃ a b c : X s, A.colour s s a b = p ∧ A.colour s s b c = p ∧ A.colour s s a c = p) :
    ∃ z, A.colour s s x z = p ∧ A.colour s s z y = p := by
  obtain ⟨a,b,c,hab,hbc,hac⟩ := hmono
  obtain ⟨g,ha,hc,hpres⟩ := ModuleFreeInjection.pair_align (StandardSortFactors.self_homogeneous hh (s := s)) a c x y (hac.trans hxy.symm)
  refine ⟨g b,?_,?_⟩
  · rw [← ha]; exact (hpres a b).trans hab
  · rw [← hc]; exact (hpres b c).trans hbc

/-- Subdivide the first edge, choosing a new cut owner outside all the
    finitely many old owners, and start the new walk at that point. -/
theorem fresh_path (proper : TopCuts.Proper E) {p : A.Colour s s}
    (cross : ∀ a b, A.colour s s a b = p → ¬ E.r a b)
    (hmono : ∃ a b c : X s, A.colour s s a b = p ∧ A.colour s s b c = p ∧ A.colour s s a c = p)
    {x y : X s} {n : Nat} (hxy : A.colour s s x y = p)
    (hwalk : Directed (fun a b => A.colour s s a b = p) y n x) :
    ∃ a : Nat → X s, a (n+2) = a 0 ∧
      (∀ i < n+2, A.colour s s (a i) (a (i+1)) = p) ∧
      ∀ i, 0 < i → i < n+2 → ¬ E.r (a i) (a 0) := by
  obtain ⟨v,hvy,hvx,he⟩ := path_of_walk hwalk
  obtain ⟨z,hxz,hzy⟩ := subdivide hh hxy hmono
  let b : Bool → X s := fun i => if i then x else y
  let bad : List (X s × Quotient E) := (List.range (n+1)).map (fun i => (z,Quotient.mk E (v i)))
  have outside : ∀ q ∈ bad, ∀ i, ¬ E.r (b i) q.1 := by
    intro q hq i
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hq
    cases i
    · exact fun h => cross z y hzy (E.iseqv.symm h)
    · exact cross x z hxz
  obtain ⟨g,hg,havoid⟩ := SelfOwnerFreshness.avoid_owners hn hh hno E hE floor proper b bad outside
  let z' := g.forward s z
  have hfixx : g.forward s x = x := hg true
  have hfixy : g.forward s y = y := hg false
  have hxz' : A.colour s s x z' = p := by
    have h := g.preserves s s x z
    rw [hfixx] at h
    exact h.trans hxz
  have hz'y : A.colour s s z' y = p := by
    have h := g.preserves s s z y
    rw [hfixy] at h
    exact h.trans hzy
  let a (i : Nat) := if i = 0 ∨ i = n+2 then z' else v (i-1)
  refine ⟨a,by simp [a],?_,?_⟩
  · intro i hi
    by_cases h0 : i = 0
    · subst i; simpa [a,hvy] using hz'y
    · by_cases hend : i+1 = n+2
      · have hi' : i-1 = n := by omega
        have hne : i ≠ n+2 := by omega
        simpa [a,h0,hne,hend,hi',hvx] using hxz'
      · have hlt : i-1 < n := by omega
        have hne : i ≠ n+2 := by omega
        have hstep : i-1+1 = i := by omega
        have hne' : i ≠ n+1 := by omega
        simpa [a,h0,hne,hend,hstep,hne'] using he (i-1) hlt
  · intro i hi hi' h
    have h0 : i ≠ 0 := by omega
    have hne : i ≠ n+2 := by omega
    have h' : E.r (v (i-1)) z' := by simpa [a,h0,hne] using h
    have hm : (z,Quotient.mk E (v (i-1))) ∈ bad := by
      apply List.mem_map.mpr
      exact ⟨i-1,List.mem_range.mpr (by omega),rfl⟩
    exact havoid _ hm (Quotient.sound (E.iseqv.symm h'))

end Native

section Age
open AgeExtensionSchedule CutGeometry TransversalAge
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {s : S}
variable {E : Setoid (X s)} {M : Model.{0,v,0} (language A s)}

/-- A separated finite closed walk embeds into every exact-age limit. -/
theorem to_transversal (hAge : ExactAge E M) {p : A.Colour s s}
    (a : Nat → X s) {n : Nat} (hn : 0 < n) (hc : a n = a 0)
    (he : ∀ i < n, A.colour s s (a i) (a (i+1)) = p)
    (hsep : ∀ i l, i < n → l < n → E.r (a i) (a l) → i = l) :
    Returns (fun b c : M.Point () => M.colour () () b c = p) := by
  classical
  let F : Finset (X s) := (Finset.range n).image a
  have hs : ∀ x ∈ F, ∀ y ∈ F, E.r x y → x = y := by
    intro x hx y hy h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hy
    exact congrArg a (hsep i l (Finset.mem_range.mp hi) (Finset.mem_range.mp hl) h)
  let U : Index E := ⟨F,hs⟩
  obtain ⟨k⟩ := (hAge (model A s U) (model_finite U)).mpr
    ⟨toAmbient U,fun a b h => Subtype.ext (hs a.val a.property b.val b.property h)⟩
  let u (i : Nat) : (model A s U).Point () := ⟨a (i % n),Finset.mem_image.mpr ⟨i % n,Finset.mem_range.mpr (Nat.mod_lt _ hn),rfl⟩⟩
  let b (i : Nat) := k.map () (u i)
  have hb (i : Nat) : M.colour () () (b i) (b (i+1)) = p :=
    (k.preserves () () (u i) (u (i+1))).trans (periodic_edges (R := fun x y : X s => A.colour s s x y = p) a hn hc he i)
  have hbc : b n = b 0 := by
    apply congrArg (k.map ())
    apply Subtype.ext
    simp [u]
  have hw := walk_of_path (R := fun x y : M.Point () => M.colour () () x y = p) b n (fun i _ => hb i)
  rw [hbc] at hw
  exact ⟨b 0,n,hn,hw⟩

/-- A positive closed walk on the limit lifts through its exact finite age;
    it may repeat its vertices. -/
theorem from_transversal (hAge : ExactAge E M) {p : A.Colour s s}
    (h : Returns (fun b c : M.Point () => M.colour () () b c = p)) :
    Returns (fun a b : X s => A.colour s s a b = p) := by
  classical
  obtain ⟨x,n,hn,hwalk⟩ := h
  obtain ⟨a,ha,hc,he⟩ := path_of_walk hwalk
  let F := (Finset.range n).image a
  obtain ⟨k,hk,_⟩ := lift_finite hAge F
  let u (i : Nat) : {x : M.Point () // x ∈ F} := ⟨a (i % n),Finset.mem_image.mpr ⟨i % n,Finset.mem_range.mpr (Nat.mod_lt _ hn),rfl⟩⟩
  let b (i : Nat) := k (u i)
  have hb (i : Nat) : A.colour s s (b i) (b (i+1)) = p :=
    (hk (u i) (u (i+1))).trans (periodic_edges (R := fun x y : M.Point () => M.colour () () x y = p) a hn (hc.trans ha.symm) he i)
  have hbc : b n = b 0 := by
    apply congrArg k
    apply Subtype.ext
    simp [u]
  have hw := walk_of_path (R := fun x y : X s => A.colour s s x y = p) b n (fun i _ => hb i)
  rw [hbc] at hw
  exact ⟨b 0,n,hn,hw⟩

end Age

section NativeTransfer
open AgeExtensionSchedule CutGeometry TransversalAge BinaryExtraction
open Cslib.Complexity
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {s : S}
variable {E : Setoid (X s)} {M : Model.{0,v,0} (language A s)}
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)] [Infinite (X s)]

/-- Recurrence of each realized fine colour crossing a proper cut above
    the matching floor is equivalent on the real sort and its exact
    separated transversal. No quotient normality is assumed. -/
theorem returns_iff
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hE : ColourInvariant (A.colour s s) E) (floor : TopCuts.AboveFloor A s E)
    (proper : TopCuts.Proper E) (hAge : ExactAge E M)
    {p : A.Colour s s} {x y : X s} (hxy : A.colour s s x y = p) (hcross : ¬ E.r x y) :
    Returns (fun a b : X s => A.colour s s a b = p) ↔
      Returns (fun a b : M.Point () => M.colour () () a b = p) := by
  constructor
  · intro h
    have cross (a b : X s) (h : A.colour s s a b = p) : ¬ E.r a b :=
      fun he => hcross ((hE _ _ _ _ (h.trans hxy.symm)).mp he)
    obtain ⟨hmono,j,hj,hjE⟩ := folding_data hn hh hno hE floor hxy hcross
    obtain ⟨z,n,hn',hw⟩ := h
    obtain ⟨v,hv,hvend,he⟩ := path_of_walk hw
    have ht : Directed (fun a b : X s => A.colour s s a b = p) (v 1) (n-1) (v 0) := by
      have h := walk_of_path (R := fun a b : X s => A.colour s s a b = p) (fun i => v (i+1)) (n-1)
        (fun i hi => he (i+1) (by omega))
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ n),hvend,hv] using h
    obtain ⟨a,hc,ha,hf⟩ := fresh_path hn hh hno hE floor proper cross hmono (he 0 hn') ht
    obtain ⟨b,hbc,hbe,hbs⟩ := separated_path E j a (by omega) hc ha hf hj hjE
    exact to_transversal hAge b (by omega) hbc hbe hbs
  · exact from_transversal hAge

end NativeTransfer
end NspFormalization.TransversalRecurrence
