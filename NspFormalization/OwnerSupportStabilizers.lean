import NspFormalization.ActualCutForest
import NspFormalization.UnaryOwnerAlgebraicity

namespace NspFormalization.OwnerSupportStabilizers
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance OwnerFrameAlgebraicity CutGeometry BinaryExtraction Cslib.Complexity
universe v i j
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

/-- Use one actual cut quotient for each equivariant isomorphism kind. -/
noncomputable def pick (c : CutIndex.Kind A) : CutIndex A := Classical.choose (Quotient.mk_surjective c)

theorem pick_kind (c : CutIndex.Kind A) : (pick c).kind = c := Classical.choose_spec (Quotient.mk_surjective c)

/-- Globally finite values are not retained generators of a support. -/
abbrev InfiniteKind (A : Palette S X) := {c : CutIndex.Kind A // Infinite (pick c).Point}
abbrev Value (A : Palette S X) := Sigma (fun c : InfiniteKind A => (pick c.val).Point)

abbrev index (x : Value A) : CutIndex A := pick x.1.val

def action (A : Palette S X) : Action (Relabelling A) (Value A) :=
  Action.sigma (fun c => (pick c.val).action)

def Ancestor (x y : Value A) : Prop := ∃ f : CutIndex.Map (index x) (index y), f x.2 = y.2

theorem ancestor_refl (x : Value A) : Ancestor x x := ⟨Hom.id _,rfl⟩

theorem ancestor_trans {x y z : Value A} (h : Ancestor x y) (k : Ancestor y z) : Ancestor x z := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  exact ⟨g.comp f,by rw [Hom.comp_apply,hf,hg]⟩

variable [Finite S] [∀ s t, Finite (A.Colour s t)]

omit [Finite S] in
theorem ancestor_same_kind (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
    {x y : Value A} (h : Ancestor x y) (hk : x.1 = y.1) : x = y := by
  rcases x with ⟨a,x⟩
  rcases y with ⟨b,y⟩
  change a = b at hk
  subst b
  obtain ⟨f,hf⟩ := h
  have he : f = Hom.id _ := CutIndex.map_unique hh hno _ _
  rw [he,Hom.id_apply] at hf
  exact congrArg (Sigma.mk a) hf

omit [Finite S] in
theorem ancestor_antisymm (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
    {x y : Value A} (h : Ancestor x y) (k : Ancestor y x) : x = y := by
  apply ancestor_same_kind hh hno h
  apply Subtype.ext
  have he := (CutIndex.kind_eq_iff (index x) (index y)).mpr ⟨⟨h.choose⟩,⟨k.choose⟩⟩
  simpa only [index,pick_kind] using he

omit [Finite S] [∀ s t, Finite (A.Colour s t)] in
theorem ancestor_fixed {x y : Value A} (h : Ancestor x y) (g : Relabelling A)
    (hx : (index x).action.act g x.2 = x.2) : (index y).action.act g y.2 = y.2 := by
  obtain ⟨f,hf⟩ := h
  rw [← hf]
  exact f.fixed _ g hx

omit [Finite S] in
theorem ancestor_unique (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
    {x y z : Value A} (hy : Ancestor x y) (hz : Ancestor x z) (hk : y.1 = z.1) : y = z := by
  rcases y with ⟨b,y⟩
  rcases z with ⟨c,z⟩
  change b = c at hk
  subst c
  obtain ⟨f,hf⟩ := hy
  obtain ⟨g,hg⟩ := hz
  have he : f = g := CutIndex.map_unique hh hno _ _
  rw [he,hg] at hf
  exact congrArg (Sigma.mk b) hf.symm

theorem ancestors_finite (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
    (x : Value A) : Finite {y : Value A // Ancestor x y} := by
  let : Finite (CutIndex.Kind A) := CutIndex.kind_finite
  let : Finite (InfiniteKind A) := Finite.of_injective Subtype.val Subtype.val_injective
  exact Finite.of_injective (fun y : {y : Value A // Ancestor x y} => y.val.1)
    (fun y z h => Subtype.ext (ancestor_unique hh hno y.property z.property h))

variable {I : Type i} {J : Type j}

def fixing (z : I → Value A) : SubgroupData (Relabelling A) :=
  fixingTuple (fun i => (index (z i)).action) (fun i => (z i).2)

def Alg (z : I → Value A) (y : Value A) : Prop :=
  Finite ((index y).action.Orbit (fixing z) y.2)

def Irredundant (z : I → Value A) : Prop := ∀ i j, i ≠ j → ¬ Ancestor (z i) (z j)

omit [Finite S] [∀ s t, Finite (A.Colour s t)] in
theorem alg_of_fixed {z : I → Value A} {y : Value A}
    (h : ∀ g, (fixing z).mem g → (index y).action.act g y.2 = y.2) : Alg z y := by
  let T := (index y).action
  let H := fixing z
  change Finite (T.Orbit H y.2)
  exact Finite.of_injective (fun _ : T.Orbit H y.2 => ()) (by
    intro a b _
    apply Subtype.ext
    obtain ⟨g,hg,ha⟩ := a.property
    obtain ⟨k,hk,hb⟩ := b.property
    exact (ha.symm.trans (h g hg)).trans ((hb.symm.trans (h k hk)).symm))

omit [Finite S] [∀ s t, Finite (A.Colour s t)] in
theorem alg_of_ancestor {z : I → Value A} {y : Value A} (i : I) (h : Ancestor (z i) y) : Alg z y :=
  alg_of_fixed (fun g hg => ancestor_fixed h g (hg i))

omit [Finite S] [∀ s t, Finite (A.Colour s t)] in
theorem top_orbit_infinite (hh : (full A).EdgeTransitive) (y : Value A) :
    Infinite ((index y).action.Orbit SubgroupData.top y.2) := by
  let : Infinite (index y).Point := y.1.property
  exact Infinite.of_surjective (fun a : (index y).action.Orbit SubgroupData.top y.2 => a.val) (by
    intro x
    obtain ⟨g,hg⟩ := (index y).transitive hh y.2 x
    exact ⟨⟨x,g,trivial,hg⟩,rfl⟩)

variable [DecidableEq S] [∀ s, Countable (X s)]
variable (hn : ∀ L : S → Type v, TriangleNormal A L)
variable (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include hn hh hno in
/-- A finite orbit over a finite retained frame is precisely an ancestor
    readout of one of its entries, using the actual unary algebraicity. -/
theorem alg_iff [Finite I] (z : I → Value A) (y : Value A) :
    Alg z y ↔ ∃ i, Ancestor (z i) y := by
  constructor
  · intro alg
    let σ (i : I) := (index (z i)).sort
    let F (i : I) := (index (z i)).cut
    let hF (i : I) := (index (z i)).invariant
    let E := (index y).cut
    let hE := (index y).invariant
    have halg := UnaryOwnerAlgebraicity.unary_algebraicity hn hh hno σ F hF E hE (fun i => (z i).2) y.2 alg
    rcases halg with he | ⟨i,hi⟩
    · exact (not_finite_iff_infinite.mpr (top_orbit_infinite (full_edge_transitive hh) y) he).elim
    · let : Infinite (index y).Point := y.1.property
      let : Infinite (X (index y).sort) := Infinite.of_surjective (Quotient.mk (index y).cut) Quotient.mk_surjective
      obtain ⟨f,hf⟩ := (unary_owner_iff_map hn hh hno (F i) (hF i) E hE (index y).floor (z i).2 y.2).mp hi
      exact ⟨i,f,hf⟩
  · rintro ⟨i,hi⟩
    exact alg_of_ancestor i hi

omit [Finite S] [∀ s t, Finite (A.Colour s t)] [DecidableEq S] [∀ s, Countable (X s)] in
theorem alg_congr {z : I → Value A} {w : J → Value A}
    (he : ∀ g, (fixing z).mem g ↔ (fixing w).mem g) (y : Value A) : Alg z y ↔ Alg w y := by
  constructor
  · exact orbit_finite_mono (index y).action (fun g => (he g).mpr) y.2
  · exact orbit_finite_mono (index y).action (fun g => (he g).mp) y.2

include hn hh hno in
/-- Equal pointwise stabilizers recover the same unordered irredundant
    generators in the canonical actual owner forest. -/
theorem recover_support [Finite I] [Finite J] (z : I → Value A) (w : J → Value A)
    (hz : Irredundant z) (hw : Irredundant w)
    (he : ∀ g, (fixing z).mem g ↔ (fixing w).mem g) : Set.range z = Set.range w := by
  classical
  have hfree := StandardNonhard.obstructionFree hno hh
  have recovery {U : Type i} {V : Type j} [Finite U] [Finite V]
      (a : U → Value A) (b : V → Value A) (ha : Irredundant a)
      (h : ∀ g, (fixing a).mem g ↔ (fixing b).mem g) (i : U) : ∃ j, b j = a i := by
    have af : Alg a (a i) := alg_of_ancestor i (ancestor_refl _)
    obtain ⟨j,hj⟩ := (alg_iff hn hh hno b (a i)).mp ((alg_congr h _).mp af)
    have bf : Alg b (b j) := alg_of_ancestor j (ancestor_refl _)
    obtain ⟨k,hk⟩ := (alg_iff hn hh hno a (b j)).mp ((alg_congr h _).mpr bf)
    have hki : k = i := by
      by_contra hne
      exact ha k i hne (ancestor_trans hk hj)
    subst k
    exact ⟨j,ancestor_antisymm (full_edge_transitive hh) hfree hj hk⟩
  apply Set.Subset.antisymm
  · rintro x ⟨i,rfl⟩
    exact recovery z w hz he i
  · rintro x ⟨j,rfl⟩
    -- Apply the same argument with the roles exchanged.
    have af : Alg w (w j) := alg_of_ancestor j (ancestor_refl _)
    obtain ⟨i,hi⟩ := (alg_iff hn hh hno z (w j)).mp ((alg_congr he _).mpr af)
    have bf : Alg z (z i) := alg_of_ancestor i (ancestor_refl _)
    obtain ⟨k,hk⟩ := (alg_iff hn hh hno w (z i)).mp ((alg_congr he _).mp bf)
    have hkj : k = j := by
      by_contra hne
      exact hw k j hne (ancestor_trans hk hi)
    subst k
    exact ⟨i,ancestor_antisymm (full_edge_transitive hh) hfree hi hk⟩

end
end NspFormalization.OwnerSupportStabilizers
