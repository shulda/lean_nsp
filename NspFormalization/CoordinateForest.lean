import NspFormalization.OrbitAvoidance
import NspFormalization.CutChain
import NspFormalization.ProfileNormalization
import Mathlib.Data.Fintype.Sigma

namespace NspFormalization.CoordinateForest
open OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
universe g u v w y i j
variable {G : Type g} [Group G]
variable {α : Type u} {β : Type v} {γ : Type w}

/-- All maps use the same acting group. -/
structure Hom (T : Action G α) (U : Action G β) where
  toFun : α → β
  equivariant : ∀ a x, toFun (T.act a x) = U.act a (toFun x)

namespace Hom
variable {T : Action G α} {U : Action G β} {V : Action G γ}

instance : CoeFun (Hom T U) (fun _ => α → β) := ⟨toFun⟩

@[ext] theorem ext {f h : Hom T U} (he : ∀ x, f x = h x) : f = h := by
  cases f; cases h
  simp only [mk.injEq]
  exact funext he

def id (T : Action G α) : Hom T T := ⟨fun x => x,fun _ _ => rfl⟩

def comp (h : Hom U V) (f : Hom T U) : Hom T V :=
  ⟨fun x => h (f x),fun a x => by rw [f.equivariant,h.equivariant]⟩

@[simp] theorem comp_apply (h : Hom U V) (f : Hom T U) (x : α) : h.comp f x = h (f x) := rfl
@[simp] theorem id_apply (x : α) : id T x = x := rfl

def Transitive (T : Action G α) : Prop := ∀ x y, ∃ a, T.act a x = y

def Fixed (T : Action G α) (U : Action G β) (x : α) (y : β) : Prop :=
  ∀ a, T.act a x = x → U.act a y = y

theorem fixed (f : Hom T U) (x : α) : Fixed T U x (f x) := by
  intro a ha
  rw [← f.equivariant,ha]

theorem ext_at (ht : Transitive T) (x : α) {f h : Hom T U} (he : f x = h x) : f = h := by
  apply ext
  intro y
  obtain ⟨a,rfl⟩ := ht x y
  rw [f.equivariant,h.equivariant,he]

theorem surjective (f : Hom T U) (ht : Transitive U) (x : α) : Function.Surjective f := by
  intro y
  obtain ⟨a,ha⟩ := ht (f x) y
  exact ⟨T.act a x,(f.equivariant a x).trans ha⟩

/-- An orbit of a fixed value over one point gives an actual global map. -/
noncomputable def ofFixed (ht : Transitive T) (x : α) (y : β) (hy : Fixed T U x y) : Hom T U := by
  classical
  let r (z : α) : G := Classical.choose (ht x z)
  have hr (z : α) : T.act (r z) x = z := Classical.choose_spec (ht x z)
  have align (a b : G) (he : T.act a x = T.act b x) : U.act a y = U.act b y := by
    apply (U.coset_stabilizer_iff b a y).mp
    apply hy
    exact (T.coset_stabilizer_iff b a x).mpr he
  refine ⟨fun z => U.act (r z) y,?_⟩
  intro a z
  rw [← U.mul_act]
  apply align
  rw [hr,T.mul_act,hr]

theorem ofFixed_apply (ht : Transitive T) (x : α) (y : β) (hy : Fixed T U x y) : ofFixed ht x y hy x = y := by
  change U.act (Classical.choose (ht x x)) y = y
  exact hy _ (Classical.choose_spec (ht x x))

theorem exists_map_iff_fixed (ht : Transitive T) (x : α) (y : β) :
    (∃ f : Hom T U, f x = y) ↔ Fixed T U x y := by
  constructor
  · rintro ⟨f,rfl⟩; exact f.fixed x
  · intro h; exact ⟨ofFixed ht x y h,ofFixed_apply ht x y h⟩

def kernel (f : α → β) : Setoid α where
  r x y := f x = f y
  iseqv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩

/-- Factor a map through a surjective equivariant map with finer kernel. -/
noncomputable def factor (f : Hom T U) (h : Hom T V) (hf : Function.Surjective f)
    (hk : ∀ x y, f x = f y → h x = h y) : Hom U V := by
  let r (z : β) : α := Classical.choose (hf z)
  have hr (z : β) : f (r z) = z := Classical.choose_spec (hf z)
  refine ⟨fun z => h (r z),?_⟩
  intro a z
  rw [← h.equivariant]
  apply hk
  rw [hr,f.equivariant,hr]

theorem factor_apply (f : Hom T U) (h : Hom T V) (hf : Function.Surjective f)
    (hk : ∀ x y, f x = f y → h x = h y) (x : α) : factor f h hf hk (f x) = h x := by
  apply hk
  exact Classical.choose_spec (hf (f x))

theorem factor_unique (f : Hom T U) (h : Hom T V) (hf : Function.Surjective f)
    (hk : ∀ x y, f x = f y → h x = h y) (k : Hom U V) (he : k.comp f = h) : k = factor f h hf hk := by
  apply ext
  intro y
  obtain ⟨x,rfl⟩ := hf y
  rw [factor_apply]
  exact congrArg (fun m : Hom T V => m x) he

/-- Iteration does not leave the equivariant maps. -/
def power (f : Hom T T) : Nat → Hom T T
  | 0 => id T
  | n+1 => f.comp (power f n)

@[simp] theorem power_zero (f : Hom T T) (x : α) : power f 0 x = x := rfl
@[simp] theorem power_succ (f : Hom T T) (n : Nat) (x : α) : power f (n+1) x = f (power f n x) := rfl

theorem power_add (f : Hom T T) (m n : Nat) (x : α) : power f (m+n) x = power f m (power f n x) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add,power_succ,ih,power_succ]

theorem power_surj (f : Hom T T) (hf : Function.Surjective f) (n : Nat) : Function.Surjective (power f n) := by
  induction n with
  | zero => exact fun x => ⟨x,rfl⟩
  | succ n ih => exact hf.comp ih

/-- An equivariant endomorphism is invertible when the point stabilizer has
    only finitely many fixed points. -/
theorem self_injective (f : Hom T T) (ht : Transitive T) (x : α)
    (hfinite : Finite {y : α // Fixed T T x y}) : Function.Injective f := by
  classical
  let : Finite {y : α // Fixed T T x y} := hfinite
  let it (n : Nat) : {y : α // Fixed T T x y} := ⟨power f n x,(power f n).fixed x⟩
  have hn : ¬ Function.Injective it := fun hi => Infinite.not_finite (Finite.of_injective it hi)
  have rep : ∃ m n, m < n ∧ power f m x = power f n x := by
    by_contra h
    apply hn
    intro m n e
    by_contra hne
    rcases lt_or_gt_of_ne hne with hm|hn'
    · exact h ⟨m,n,hm,congrArg Subtype.val e⟩
    · exact h ⟨n,m,hn',congrArg Subtype.val e.symm⟩
  obtain ⟨m,n,hmn,he⟩ := rep
  have hpow : power f m = power f n := ext_at ht x he
  let k := n-m
  have hk : 0 < k := by dsimp [k]; omega
  have hn' : n = k+m := by dsimp [k]; omega
  have hperiod (y : α) : power f k y = y := by
    obtain ⟨z,rfl⟩ := power_surj f (f.surjective ht x) m y
    have e := congrArg (fun h : Hom T T => h z) hpow
    rw [hn',power_add] at e
    exact e.symm
  intro a b hab
  have hcomm (z : α) : power f k z = power f (k-1) (f z) := by
    have e : k = (k-1)+1 := by omega
    calc
      power f k z = power f ((k-1)+1) z := congrArg (fun n => power f n z) e
      _ = power f (k-1) (power f 1 z) := power_add f _ _ _
      _ = power f (k-1) (f z) := rfl
  calc
    a = power f k a := (hperiod a).symm
    _ = power f (k-1) (f a) := hcomm a
    _ = power f (k-1) (f b) := congrArg (power f (k-1)) hab
    _ = power f k b := (hcomm b).symm
    _ = b := hperiod b

/-- Equality of actual point stabilizers, an invariant equivalence. -/
def StabEq (T : Action G α) (x y : α) : Prop := ∀ a, T.act a x = x ↔ T.act a y = y

def stabSetoid (T : Action G α) : Setoid α where
  r := StabEq T
  iseqv := ⟨fun _ _ => Iff.rfl,fun h a => (h a).symm,fun h k a => (h a).trans (k a)⟩

theorem stab_conjugate (T : Action G α) (a b : G) (x : α) :
    T.act b (T.act a x) = T.act a x ↔ T.act (a⁻¹*b*a) x = x := by
  constructor
  · intro h
    rw [T.mul_act,T.mul_act,h,T.inv_act]
  · intro h
    apply T.act_injective a⁻¹
    rw [T.inv_act,← T.mul_act,← T.mul_act]
    exact h

theorem stab_invariant (T : Action G α) (a : G) {x y : α} (h : StabEq T x y) :
    StabEq T (T.act a x) (T.act a y) := by
  intro b
  rw [stab_conjugate,stab_conjugate]
  exact h _

theorem stab_class_finite (x : α) (hfinite : Finite {y : α // Fixed T T x y}) :
    Finite (CutClass (stabSetoid T) x) := by
  let : Finite {y : α // Fixed T T x y} := hfinite
  exact Finite.of_injective (fun y : CutClass (stabSetoid T) x =>
    (⟨y.val,fun a ha => (y.property a).mp ha⟩ : {y : α // Fixed T T x y})) (fun _ _ h => Subtype.ext (congrArg (fun y : {y : α // Fixed T T x y} => y.val) h))

theorem stab_eq_of_injective (f : Hom T T) (hf : Function.Injective f) (x : α) : StabEq T x (f x) := by
  intro a
  rw [← f.equivariant]
  exact ⟨congrArg f,fun h => hf h⟩

end Hom
end NspFormalization.CoordinateForest

namespace NspFormalization.CoordinateForest
open OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
universe u v w y i j
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}

/-- The actual real action on one specified sort. -/
def sortAction (A : Palette S X) (s : S) : Action (Relabelling A) (X s) where
  act a := a.forward s
  one_act _ := rfl
  mul_act _ _ _ := rfl

theorem sort_transitive (hh : (full A).EdgeTransitive) (s : S) : Hom.Transitive (sortAction A s) := by
  intro x y
  obtain ⟨a,_,he⟩ := hh s s (x,x) (y,y)
    (((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm))
  exact ⟨a,congrArg Prod.fst he⟩

variable {α : Type y} {B : Palette Unit (fun _ => α)} {s : S}

noncomputable def projection (Q : Coordinate A s B) : Hom (sortAction A s) (coordinateAction Q) :=
  ⟨Q.value,fun a x => (Q.actionMap_eq a x).symm⟩

theorem coordinate_transitive (Q : Coordinate A s B) (hh : (full A).EdgeTransitive) :
    Hom.Transitive (coordinateAction Q) := by
  intro x y
  obtain ⟨a,rfl⟩ := Q.onto x
  obtain ⟨b,rfl⟩ := Q.onto y
  obtain ⟨g,hg⟩ := sort_transitive hh s a b
  exact ⟨g,(Q.actionMap_eq g a).trans (congrArg Q.value hg)⟩

/-- Fixed points over an actual coordinate value have distinct pair colours. -/
theorem coordinate_fixed_finite (Q : Coordinate A s B) (hh : (full A).EdgeTransitive)
    [Finite (B.Colour () ())] (x : α) :
    Finite {y : α // Hom.Fixed (coordinateAction Q) (coordinateAction Q) x y} := by
  apply Finite.of_injective (fun y : {y : α // Hom.Fixed (coordinateAction Q) (coordinateAction Q) x y} =>
    B.colour () () x y.val)
  intro y z he
  obtain ⟨a,ha,hb⟩ := Q.action_align hh x y.val x z.val he
  exact Subtype.ext ((y.property a ha).symm.trans hb)

theorem coordinate_stab_invariant (Q : Coordinate A s B) (hh : (full A).EdgeTransitive) :
    ColourInvariant (B.colour () ()) (Hom.stabSetoid (coordinateAction Q)) := by
  intro a b c d he
  obtain ⟨g,hg,hg'⟩ := Q.action_align hh a b c d he
  have h₁ : (coordinateAction Q).act g a = c := hg
  have h₂ : (coordinateAction Q).act g b = d := hg'
  change Hom.StabEq (coordinateAction Q) a b ↔ Hom.StabEq (coordinateAction Q) c d
  rw [← h₁,← h₂]
  constructor
  · exact Hom.stab_invariant _ _
  · intro h
    have e := Hom.stab_invariant _ g⁻¹ h
    rwa [(coordinateAction Q).inv_act,(coordinateAction Q).inv_act] at e

/-- Rigidity follows from finite pair orbitals and absence of finite proper
    invariant sections; no unary-algebraicity theorem is used here. -/
theorem coordinate_self_id (Q : Coordinate A s B) (hh : (full A).EdgeTransitive)
    [Finite (B.Colour () ())] (hn : Coordinate.NoFiniteSections B)
    (f : Hom (coordinateAction Q) (coordinateAction Q)) : f = Hom.id _ := by
  apply Hom.ext
  intro x
  have hf := Hom.self_injective f (coordinate_transitive Q hh) x (coordinate_fixed_finite Q hh x)
  have he := Hom.stab_eq_of_injective f hf x
  let E := Hom.stabSetoid (coordinateAction Q)
  have hfin : Finite (CutClass E x) := Hom.stab_class_finite x (coordinate_fixed_finite Q hh x)
  by_contra hne
  have hdiv : ∃ a b : CutClass E x, a ≠ b :=
    ⟨⟨x,E.iseqv.refl x⟩,⟨f x,he⟩,fun h => hne (congrArg (fun z : CutClass E x => z.val) h).symm⟩
  exact Infinite.not_finite (self := Coordinate.infinite_class_of_noFiniteSections
    (coordinate_stab_invariant Q hh) hn x hdiv) hfin

/-- The kernel of any actual equivariant map from a real sort is a cut,
    because equality of fine colours gives a simultaneous real automorphism. -/
theorem real_kernel_invariant {Gα : Type y} (T : Action (Relabelling A) Gα)
    (f : Hom (sortAction A s) T) (hh : (full A).EdgeTransitive) :
    ColourInvariant (A.colour s s) (Hom.kernel f) := by
  intro x y z w hc
  obtain ⟨a,_,he⟩ := hh s s (x,y) (z,w) hc
  have h₁ : (sortAction A s).act a x = z := congrArg Prod.fst he
  have h₂ : (sortAction A s).act a y = w := congrArg Prod.snd he
  change f x = f y ↔ f z = f w
  rw [← h₁,← h₂,f.equivariant,f.equivariant]
  exact ⟨congrArg (T.act a),fun he => T.act_injective a he⟩

/-- Actual coordinates of the original structure, not an arbitrary
    collection of abstract maps. The same real action is used on all of them. -/
structure Family (A : Palette.{u,v,w} S X) (I : Type i) where
  Point : I → Type y
  source : I → S
  palette : (c : I) → Palette.{0,y,w} Unit (fun _ => Point c)
  coord : (c : I) → Coordinate A (source c) (palette c)
  inhabited : ∀ c, Nonempty (Point c)
  finiteColours : ∀ c, Finite ((palette c).Colour () ())
  noSections : ∀ c, Coordinate.NoFiniteSections (palette c)

namespace Family
variable {I : Type i} (F : Family.{u,v,w,y,i} A I)

noncomputable def action (c : I) := coordinateAction (F.coord c)
abbrev Map (c d : I) := Hom (F.action c) (F.action d)

theorem transitive (hh : (full A).EdgeTransitive) (c : I) : Hom.Transitive (F.action c) :=
  coordinate_transitive (F.coord c) hh

theorem map_surj (hh : (full A).EdgeTransitive) {c d : I} (f : F.Map c d) : Function.Surjective f :=
  f.surjective (F.transitive hh d) (Classical.choice (F.inhabited c))

theorem self_id (hh : (full A).EdgeTransitive) (c : I) (f : F.Map c c) : f = Hom.id _ := by
  let : Finite ((F.palette c).Colour () ()) := F.finiteColours c
  exact coordinate_self_id (F.coord c) hh (F.noSections c) f

/-- Comparable real kernels make two outgoing maps factor. -/
theorem factor_alternatives (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
    {c d e : I} (f : F.Map c d) (h : F.Map c e) :
    (∃ k : F.Map d e, k.comp f = h) ∨ (∃ k : F.Map e d, k.comp h = f) := by
  let p := projection (F.coord c)
  let fp := f.comp p
  let hp := h.comp p
  have align : PointAlign (A.colour (F.source c) (F.source c)) := by
    intro a b
    obtain ⟨r,hr⟩ := sort_transitive hh (F.source c) a b
    exact ⟨⟨r.forward _,r.backward _,r.backward_forward _,r.forward_backward _⟩,hr,r.preserves _ _⟩
  rcases CutChain.comparable hno (Hom.kernel fp) (Hom.kernel hp)
      (real_kernel_invariant _ fp hh) (real_kernel_invariant _ hp hh) align with he | he
  · left
    have hk : ∀ x y, f x = f y → h x = h y := by
      intro x y
      obtain ⟨a,rfl⟩ := (F.coord c).onto x
      obtain ⟨b,rfl⟩ := (F.coord c).onto y
      exact he a b
    refine ⟨Hom.factor f h (F.map_surj hh f) hk,?_⟩
    exact Hom.ext (Hom.factor_apply f h (F.map_surj hh f) hk)
  · right
    have hk : ∀ x y, h x = h y → f x = f y := by
      intro x y
      obtain ⟨a,rfl⟩ := (F.coord c).onto x
      obtain ⟨b,rfl⟩ := (F.coord c).onto y
      exact he a b
    refine ⟨Hom.factor h f (F.map_surj hh h) hk,?_⟩
    exact Hom.ext (Hom.factor_apply h f (F.map_surj hh h) hk)

/-- In particular maps into one action are unique. -/
theorem map_unique (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
    {c d : I} (f h : F.Map c d) : f = h := by
  rcases F.factor_alternatives hh hno f h with ⟨k,hk⟩|⟨k,hk⟩
  · rw [F.self_id hh d k] at hk
    exact (Hom.ext (fun _ => rfl) : (Hom.id _).comp f = f).symm.trans hk
  · rw [F.self_id hh d k] at hk
    exact hk.symm.trans (Hom.ext (fun _ => rfl) : (Hom.id _).comp h = h)

/-- Two-way maps are actual equivariant bijections. -/
theorem map_bijective_of_reverse (hh : (full A).EdgeTransitive) {c d : I}
    (f : F.Map c d) (h : F.Map d c) : Function.Bijective f := by
  refine ⟨?_,F.map_surj hh f⟩
  have he := F.self_id hh c (h.comp f)
  intro x y ex
  have e (z : F.Point c) : h (f z) = z := congrArg (fun k : F.Map c c => k z) he
  rw [← e x,← e y,ex]

def Ancestor (c d : I) : Prop := Nonempty (F.Map c d)

theorem ancestor_refl (c : I) : F.Ancestor c c := ⟨Hom.id _⟩
theorem ancestor_trans {c d e : I} (hc : F.Ancestor c d) (hd : F.Ancestor d e) : F.Ancestor c e :=
  ⟨hd.some.comp hc.some⟩

theorem ancestor_chain (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
    {c d e : I} (hd : F.Ancestor c d) (he : F.Ancestor c e) :
    F.Ancestor d e ∨ F.Ancestor e d := by
  rcases F.factor_alternatives hh hno hd.some he.some with ⟨k,_⟩|⟨k,_⟩
  · exact Or.inl ⟨k⟩
  · exact Or.inr ⟨k⟩

end Family
end NspFormalization.CoordinateForest

namespace NspFormalization.CoordinateForest
open OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
universe u v w y i
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {I : Type i} (F : Family.{u,v,w,y,i} A I)
namespace Family

/-- The same uniqueness argument applies directly on a real sort, even
    when that real carrier itself has nontrivial packets. -/
theorem real_map_unique (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
    {s : S} {c : I} (f h : Hom (sortAction A s) (F.action c)) : f = h := by
  by_cases hn : Nonempty (X s)
  · have align : PointAlign (A.colour s s) := by
      intro a b
      obtain ⟨r,hr⟩ := sort_transitive hh s a b
      exact ⟨⟨r.forward _,r.backward _,r.backward_forward _,r.forward_backward _⟩,hr,r.preserves _ _⟩
    rcases CutChain.comparable hno (Hom.kernel f) (Hom.kernel h)
        (real_kernel_invariant _ f hh) (real_kernel_invariant _ h hh) align with hf|hf
    · let k := Hom.factor f h (f.surjective (F.transitive hh c) (Classical.choice hn)) hf
      have he := F.self_id hh c k
      apply Hom.ext
      intro x
      have h₁ := Hom.factor_apply f h (f.surjective (F.transitive hh c) (Classical.choice hn)) hf x
      change k (f x) = h x at h₁
      rw [he] at h₁
      exact h₁
    · let k := Hom.factor h f (h.surjective (F.transitive hh c) (Classical.choice hn)) hf
      have he := F.self_id hh c k
      apply Hom.ext
      intro x
      have h₁ := Hom.factor_apply h f (h.surjective (F.transitive hh c) (Classical.choice hn)) hf x
      change k (h x) = f x at h₁
      rw [he] at h₁
      exact h₁.symm
  · exact Hom.ext (fun x => (hn ⟨x⟩).elim)

/-- When finite orbits over a single value are singletons, algebraicity
    over that value is exactly evaluation of a global map. -/
def SingletonOrbits : Prop := ∀ c d (x : F.Point c) (y : F.Point d),
  Finite ((F.action d).Orbit ((F.action c).stabilizer x) y) → Hom.Fixed (F.action c) (F.action d) x y

theorem algebraic_iff_map (hh : (full A).EdgeTransitive) (hs : F.SingletonOrbits)
    (c d : I) (x : F.Point c) (y : F.Point d) :
    Finite ((F.action d).Orbit ((F.action c).stabilizer x) y) ↔ ∃ f : F.Map c d, f x = y := by
  constructor
  · intro h
    exact (Hom.exists_map_iff_fixed (F.transitive hh c) x y).mpr (hs c d x y h)
  · rintro ⟨f,rfl⟩
    apply Finite.of_injective (fun _ : (F.action d).Orbit ((F.action c).stabilizer x) (f x) => ())
    intro a b _
    apply Subtype.ext
    have read (z : (F.action d).Orbit ((F.action c).stabilizer x) (f x)) : z.val = f x := by
      obtain ⟨g,hg,hz⟩ := z.property
      exact hz.symm.trans (f.fixed x g hg)
    exact (read a).trans (read b).symm

/-- Identify coordinate actions by existence of maps in both directions. -/
def isoSetoid : Setoid I where
  r c d := F.Ancestor c d ∧ F.Ancestor d c
  iseqv := ⟨fun c => ⟨F.ancestor_refl c,F.ancestor_refl c⟩,fun h => ⟨h.2,h.1⟩,
    fun h k => ⟨F.ancestor_trans h.1 k.1,F.ancestor_trans k.2 h.2⟩⟩

abbrev Kind := Quotient F.isoSetoid

def kind (c : I) : F.Kind := Quotient.mk _ c

theorem kind_eq_iff (c d : I) : F.kind c = F.kind d ↔ F.Ancestor c d ∧ F.Ancestor d c :=
  ⟨fun h => Quotient.exact h,fun h => @Quotient.sound _ F.isoSetoid c d h⟩

def kindLE (c d : F.Kind) : Prop := Quotient.liftOn₂ c d F.Ancestor (by
  intro a b a' b' ha hb
  apply propext
  constructor
  · intro h
    exact F.ancestor_trans ha.2 (F.ancestor_trans h hb.1)
  · intro h
    exact F.ancestor_trans ha.1 (F.ancestor_trans h hb.2))

instance : PartialOrder F.Kind where
  le := F.kindLE
  le_refl c := by induction c using Quotient.inductionOn with | _ a => exact F.ancestor_refl a
  le_trans c d e hc hd := by
    induction c,d,e using Quotient.inductionOn₃ with
    | _ a b c => exact F.ancestor_trans hc hd
  le_antisymm c d hc hd := by
    induction c,d using Quotient.inductionOn₂ with
    | _ a b => exact (F.kind_eq_iff a b).mpr ⟨hc,hd⟩

@[simp] theorem kind_le_iff (c d : I) : F.kind c ≤ F.kind d ↔ F.Ancestor c d := Iff.rfl

theorem upper_chain (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
    (c d e : F.Kind) (hd : c ≤ d) (he : c ≤ e) : d ≤ e ∨ e ≤ d := by
  induction c,d,e using Quotient.inductionOn₃ with
  | _ a b c => exact F.ancestor_chain hh hno hd he

theorem kind_finite [Finite I] : Finite F.Kind := Finite.of_surjective F.kind Quotient.mk_surjective

noncomputable def pick (c : F.Kind) : I := Classical.choose (Quotient.mk_surjective c)
@[simp] theorem kind_pick (c : F.Kind) : F.kind (F.pick c) = c := Classical.choose_spec (Quotient.mk_surjective c)

/-- Finiteness of the forest follows from the actual finite palettes, even
    if the index collection contains repeated quotient actions. -/
theorem kind_finite_of_palettes [Finite S] [∀ s, Finite (A.Colour s s)] (hh : (full A).EdgeTransitive) : Finite F.Kind := by
  classical
  let C (s : S) := {E : Setoid (X s) // ColourInvariant (A.colour s s) E}
  let : ∀ s, Finite (C s) := fun s => CutChain.finite_cuts _
  let : Fintype S := Fintype.ofFinite S
  let (s : S) : Fintype (C s) := Fintype.ofFinite _
  let : Finite (Sigma C) := Finite.of_fintype _
  let code (k : F.Kind) : Sigma C :=
    ⟨F.source (F.pick k),Hom.kernel (F.coord (F.pick k)).value,
      real_kernel_invariant _ (projection (F.coord (F.pick k))) hh⟩
  apply Finite.of_injective code
  intro k l he
  let a := F.pick k
  let b := F.pick l
  have hs : F.source a = F.source b := congrArg Sigma.fst he
  have hk : ∀ (x y : X (F.source a)), (F.coord a).value x = (F.coord a).value y ↔
      (F.coord b).value (hs ▸ x) = (F.coord b).value (hs ▸ y) := by
    intro x y
    have read (p q : Sigma C) (h : p = q) (x y : X p.1) :
        p.2.val.r x y ↔ q.2.val.r ((congrArg Sigma.fst h) ▸ x) ((congrArg Sigma.fst h) ▸ y) := by
      subst q
      rfl
    exact read (code k) (code l) he x y
  let pb : Hom (sortAction A (F.source a)) (F.action b) := ⟨fun x => (F.coord b).value (hs ▸ x),by
    intro g x
    have cast_move (s t : S) (h : s = t) (x : X s) : h ▸ (g.forward s x) = g.forward t (h ▸ x) := by subst t; rfl
    exact (congrArg (F.coord b).value (cast_move _ _ hs x)).trans ((F.coord b).actionMap_eq g _).symm⟩
  have hp : Function.Surjective pb := by
    intro z
    obtain ⟨x,hx⟩ := (F.coord b).onto z
    refine ⟨hs.symm ▸ x,?_⟩
    have cast_back (s t : S) (h : s = t) (x : X t) : h ▸ (h.symm ▸ x) = x := by subst t; rfl
    change (F.coord b).value (hs ▸ (hs.symm ▸ x)) = z
    rw [cast_back,hx]
  let pa := projection (F.coord a)
  have h₁ : ∀ x y, pa x = pa y → pb x = pb y := fun x y => (hk x y).mp
  have h₂ : ∀ x y, pb x = pb y → pa x = pa y := fun x y => (hk x y).mpr
  have e : F.kind a = F.kind b := (F.kind_eq_iff a b).mpr
    ⟨⟨Hom.factor pa pb (F.coord a).onto h₁⟩,⟨Hom.factor pb pa hp h₂⟩⟩
  exact (F.kind_pick k).symm.trans (e.trans (F.kind_pick l))

end Family
end NspFormalization.CoordinateForest

namespace NspFormalization.CoordinateForest
open OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
universe u v w y i j
section FiniteForest
variable {K : Type i} [PartialOrder K]

/-- The immediate proper ancestor in a forest is the least strict ancestor. -/
def Parent (child parent : K) : Prop := child < parent ∧ ∀ q, child < q → parent ≤ q

theorem parent_unique {c p q : K} (hp : Parent c p) (hq : Parent c q) : p = q :=
  le_antisymm (hp.2 q hq.1) (hq.2 p hp.1)

/-- A finite partial order whose upper cones are chains has a parent at
    every nonmaximal point. The proof uses a finite rank, not a linear
    ordering of all the incomparable branches. -/
theorem exists_parent [Finite K] (upper : ∀ c d e : K, c ≤ d → c ≤ e → d ≤ e ∨ e ≤ d)
    (c : K) (hn : ∃ q, c < q) : ∃ p, Parent c p := by
  classical
  let : Fintype K := Fintype.ofFinite K
  let below (z : K) := (Finset.univ : Finset K).filter (fun x => x < z)
  have mono {x y : K} (hxy : x < y) : (below x).card < (below y).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_,?_⟩
    · intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ z,lt_trans (Finset.mem_filter.mp hz).2 hxy⟩
    · intro he
      have hx : x ∈ below y := Finset.mem_filter.mpr ⟨Finset.mem_univ x,hxy⟩
      rw [← he] at hx
      exact (lt_irrefl x) (Finset.mem_filter.mp hx).2
  have exist : ∃ n : Nat, ∃ p : K, c < p ∧ (below p).card = n := by
    obtain ⟨q,hq⟩ := hn
    exact ⟨_,q,hq,rfl⟩
  obtain ⟨p,hp,hcard⟩ := Nat.find_spec exist
  refine ⟨p,hp,?_⟩
  intro q hq
  rcases upper c p q hp.le hq.le with h|h
  · exact h
  · by_contra he
    have hl : q < p := lt_of_le_not_ge h he
    have hbound := Nat.find_min' exist (show ∃ r : K, c < r ∧ (below r).card = (below q).card from ⟨q,hq,rfl⟩)
    rw [← hcard] at hbound
    exact (not_lt_of_ge hbound) (mono hl)

/-- Distinct parent-child intervals on one ancestor chain do not overlap
    in their interiors. This is the erasure-level separation condition. -/
theorem parent_intervals (upper : ∀ c d e : K, c ≤ d → c ≤ e → d ≤ e ∨ e ≤ d)
    {root c d p q : K} (hc : root ≤ c) (hd : root ≤ d)
    (hp : Parent c p) (hq : Parent d q) (hne : (c,p) ≠ (d,q)) : p ≤ d ∨ q ≤ c := by
  have hcd : c ≠ d := by
    intro he
    subst d
    exact hne (Prod.ext rfl (parent_unique hp hq))
  rcases upper root c d hc hd with h|h
  · exact Or.inl (hp.2 d (lt_of_le_of_ne h hcd))
  · exact Or.inr (hq.2 c (lt_of_le_of_ne h hcd.symm))
end FiniteForest

variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {I : Type i} (F : Family.{u,v,w,y,i} A I)
namespace Family

theorem has_parent [Finite S] [∀ s, Finite (A.Colour s s)]
    (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A) (c : F.Kind)
    (hn : ∃ q, c < q) : ∃ p, Parent c p := by
  let : Finite F.Kind := F.kind_finite_of_palettes hh
  exact exists_parent (F.upper_chain hh hno) c hn

abbrev KindPoint (c : F.Kind) := F.Point (F.pick c)

/-- Choose the actual, unique map between the selected representatives. -/
noncomputable def kindMap {c d : F.Kind} (h : c ≤ d) : F.Map (F.pick c) (F.pick d) :=
  ((F.kind_le_iff (F.pick c) (F.pick d)).mp (by simpa only [F.kind_pick] using h)).some

theorem kindMap_comp (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
    {c d e : F.Kind} (h : c ≤ d) (k : d ≤ e) :
    (F.kindMap k).comp (F.kindMap h) = F.kindMap (le_trans h k) := F.map_unique hh hno _ _

/-- Equality of the actual readouts from two coordinates in a common ancestor. -/
def Agrees {a b : F.Kind} (x : F.KindPoint a) (y : F.KindPoint b) (c : F.Kind) : Prop :=
  ∃ ha : a ≤ c, ∃ hb : b ≤ c, F.kindMap ha x = F.kindMap hb y

theorem agrees_up (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
    {a b c d : F.Kind} {x : F.KindPoint a} {y : F.KindPoint b} (hcd : c ≤ d)
    (he : F.Agrees x y c) : F.Agrees x y d := by
  obtain ⟨ha,hb,h⟩ := he
  refine ⟨le_trans ha hcd,le_trans hb hcd,?_⟩
  have h₁ := congrArg (fun m : F.Map (F.pick a) (F.pick d) => m x) (F.kindMap_comp hh hno ha hcd)
  have h₂ := congrArg (fun m : F.Map (F.pick b) (F.pick d) => m y) (F.kindMap_comp hh hno hb hcd)
  calc
    _ = F.kindMap hcd (F.kindMap ha x) := h₁.symm
    _ = F.kindMap hcd (F.kindMap hb y) := congrArg (F.kindMap hcd) h
    _ = _ := h₂

/-- For an actual pair of points there is at most one parent-child interval
    where the parent values agree but the child values differ. -/
theorem unique_split (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
    {a b c d p q : F.Kind} {x : F.KindPoint a} {y : F.KindPoint b}
    (hc : a ≤ c) (hd : a ≤ d) (hp : Parent c p) (hq : Parent d q)
    (hep : F.Agrees x y p) (heq : F.Agrees x y q)
    (hnc : ¬ F.Agrees x y c) (hnd : ¬ F.Agrees x y d) : (c,p) = (d,q) := by
  by_contra hne
  rcases parent_intervals (F.upper_chain hh hno) hc hd hp hq hne with h|h
  · exact hnd (F.agrees_up hh hno h hep)
  · exact hnc (F.agrees_up hh hno h heq)

end Family
end NspFormalization.CoordinateForest

namespace NspFormalization.CoordinateForest
open OrbitAvoidance CutGeometry BinaryExtraction CoordinateCharts
universe u v w y i
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {I : Type i} (F : Family.{u,v,w,y,i} A I)
namespace Family
variable {c d : I}

/-- A realized binary colour defines a map precisely when its neighbours
    are in a unique target class for each source class. -/
def CompatibleColour (p : A.Colour (F.source c) (F.source d)) : Prop :=
  (∃ x y, A.colour _ _ x y = p) ∧
  ∀ x x' y y', A.colour _ _ x y = p → A.colour _ _ x' y' = p →
    (F.coord c).value x = (F.coord c).value x' → (F.coord d).value y = (F.coord d).value y'

def WitnessColour (f : F.Map c d) (p : A.Colour (F.source c) (F.source d)) : Prop :=
  ∀ x y, A.colour _ _ x y = p → f ((F.coord c).value x) = (F.coord d).value y

theorem colour_has_neighbour (hh : (full A).EdgeTransitive)
    {p : A.Colour (F.source c) (F.source d)} (hr : ∃ x y, A.colour _ _ x y = p)
    (x : X (F.source c)) : ∃ y, A.colour _ _ x y = p := by
  obtain ⟨a,b,he⟩ := hr
  obtain ⟨g,hg⟩ := sort_transitive hh (F.source c) a x
  refine ⟨g.forward _ b,?_⟩
  change g.forward _ a = x at hg
  rw [← hg,g.preserves,he]

noncomputable def colourMap (hh : (full A).EdgeTransitive)
    {p : A.Colour (F.source c) (F.source d)} (hp : F.CompatibleColour p) : F.Map c d := by
  let r (a : F.Point c) := (F.coord c).rep a
  let n (a : F.Point c) := Classical.choose (F.colour_has_neighbour hh hp.1 (r a))
  have hn (a : F.Point c) : A.colour _ _ (r a) (n a) = p := Classical.choose_spec (F.colour_has_neighbour hh hp.1 (r a))
  refine ⟨fun a => (F.coord d).value (n a),?_⟩
  intro g a
  change (F.coord d).value (n ((F.action c).act g a)) = (F.coord d).actionMap g ((F.coord d).value (n a))
  rw [(F.coord d).actionMap_eq g]
  apply hp.2 (r ((F.action c).act g a)) (g.forward _ (r a)) (n ((F.action c).act g a)) (g.forward _ (n a))
  · exact hn _
  · rw [g.preserves,hn]
  · change (F.coord c).value ((F.coord c).rep ((F.coord c).actionMap g a)) = (F.coord c).value (g.forward _ ((F.coord c).rep a))
    rw [(F.coord c).value_rep,← (F.coord c).actionMap_eq g,(F.coord c).value_rep]

theorem colourMap_witness (hh : (full A).EdgeTransitive)
    {p : A.Colour (F.source c) (F.source d)} (hp : F.CompatibleColour p) :
    F.WitnessColour (F.colourMap hh hp) p := by
  intro x y he
  let a := (F.coord c).value x
  let r := (F.coord c).rep a
  let n := Classical.choose (F.colour_has_neighbour hh hp.1 r)
  change (F.coord d).value n = (F.coord d).value y
  exact hp.2 r x n y (Classical.choose_spec (F.colour_has_neighbour hh hp.1 r)) he ((F.coord c).value_rep a)

theorem colour_map_iff (hh : (full A).EdgeTransitive)
    {p : A.Colour (F.source c) (F.source d)} (hr : ∃ x y, A.colour _ _ x y = p) :
    F.CompatibleColour p ↔ ∃ f : F.Map c d, F.WitnessColour f p := by
  constructor
  · intro hp; exact ⟨F.colourMap hh hp,F.colourMap_witness hh hp⟩
  · rintro ⟨f,hf⟩
    refine ⟨hr,?_⟩
    intro x x' y y' hx hx' he
    rw [← hf x y hx,← hf x' y' hx',he]

/-- Every actual quotient map has a realized witnessing colour, and its
    whole graph is read by an invariant list of fine colours. -/
theorem witness_of_map (hh : (full A).EdgeTransitive) (f : F.Map c d) :
    ∃ p : A.Colour (F.source c) (F.source d), (∃ x y, A.colour _ _ x y = p) ∧ F.WitnessColour f p := by
  let a := Classical.choice (F.inhabited c)
  let x := (F.coord c).rep a
  let y := (F.coord d).rep (f ((F.coord c).value x))
  have hy : (F.coord d).value y = f ((F.coord c).value x) := (F.coord d).value_rep _
  refine ⟨A.colour _ _ x y,⟨x,y,rfl⟩,?_⟩
  intro z w he
  obtain ⟨g,_,hg⟩ := hh _ _ (x,y) (z,w) he.symm
  have h₁ : g.forward _ x = z := congrArg Prod.fst hg
  have h₂ : g.forward _ y = w := congrArg Prod.snd hg
  rw [← h₁,← h₂,← (F.coord c).actionMap_eq g,← (F.coord d).actionMap_eq g,hy]
  exact f.equivariant g _

theorem read_map_graph (hh : (full A).EdgeTransitive) (f : F.Map c d)
    (x : X (F.source c)) (y : X (F.source d)) :
    F.WitnessColour f (A.colour _ _ x y) ↔ f ((F.coord c).value x) = (F.coord d).value y := by
  constructor
  · intro h; exact h x y rfl
  · intro h z w he
    obtain ⟨g,_,hg⟩ := hh _ _ (x,y) (z,w) he.symm
    have h₁ : g.forward _ x = z := congrArg Prod.fst hg
    have h₂ : g.forward _ y = w := congrArg Prod.snd hg
    rw [← h₁,← h₂,← (F.coord c).actionMap_eq g,← (F.coord d).actionMap_eq g]
    exact (f.equivariant g _).trans (congrArg ((F.action d).act g) h)

end Family
end NspFormalization.CoordinateForest
