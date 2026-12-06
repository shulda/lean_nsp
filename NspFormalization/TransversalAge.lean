import NspFormalization.SelfOwnerFreshness
import NspFormalization.HomogeneousLimit

namespace NspFormalization.TransversalAge
open AgeExtensionSchedule CutGeometry OwnerQuotient
open Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {s : S}

/-- Finite real sets separated by a cut. Fine colours are not identified. -/
abbrev Index {α : Type v} (E : Setoid α) :=
  {F : Finset α // ∀ x ∈ F, ∀ y ∈ F, E.r x y → x = y}

abbrev language (A : Palette.{0,v,0} S X) (s : S) := Language.ofPalette (StandardSortFactors.selfPalette A s)

abbrev model (A : Palette.{0,v,0} S X) (s : S) {E : Setoid (X s)} (F : Index E) :
    Model.{0,v,0} (language A s) where
  Point _ := {x : X s // x ∈ F.val}
  colour _ _ x y := A.colour s s x.val y.val
  identity_iff _ x y := (A.identity_iff s x.val y.val).trans
    ⟨Subtype.ext, congrArg Subtype.val⟩
  converse _ _ x y := A.colour_converse s s x.val y.val

theorem model_finite {E : Setoid (X s)} (F : Index E) : FiniteFamily (model A s F).Point := by
  classical
  refine ⟨F.val.attach.toList.map (fun x => ⟨(),x⟩),?_⟩
  rintro ⟨t,x⟩
  cases t
  exact List.mem_map.mpr ⟨x,by simp,rfl⟩

def empty {α : Type v} (E : Setoid α) : Index E := ⟨∅, by simp⟩

def inclusion {E : Setoid (X s)} {F G : Index E} (h : F.val ⊆ G.val) :
    Emb (model A s F) (model A s G) where
  map _ x := ⟨x.val,h x.property⟩
  injective t _ _ e := Subtype.ext (congrArg (fun z : (model A s G).Point t => z.val) e)
  preserves _ _ _ _ := rfl

section Amalgamation
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)]
variable [Infinite (X s)]
variable (hn : ∀ J : S → Type v, TriangleNormal A J)
variable (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {E : Setoid (X s)} (hE : ColourInvariant (A.colour s s) E)
variable (floor : TopCuts.AboveFloor A s E) (proper : TopCuts.Proper E)
include hn hh hno hE floor proper

/-- A separated amalgam of two finite fine diagrams, with no intersection
    of the two images outside the common subdiagram. -/
theorem strong_amalgam (a b c : Index E)
    (f : Emb (model A s a) (model A s b)) (g : Emb (model A s a) (model A s c)) :
    ∃ d : Index E, ∃ i : Emb (model A s b) (model A s d),
      ∃ j : Emb (model A s c) (model A s d), f.trans i = g.trans j ∧
        ∀ x y, i.map () x = j.map () y → ∃ z, f.map () z = x ∧ g.map () z = y := by
  classical
  let B := (model A s b).Point ()
  let C := (model A s c).Point ()
  let D := (model A s a).Point ()
  let fb (z : D) : X s := (f.map () z).val
  let gc (z : D) : X s := (g.map () z).val
  have hfb : Function.Injective fb := fun _ _ e => f.injective () (Subtype.ext e)
  have hgc : Function.Injective gc := fun _ _ e => g.injective () (Subtype.ext e)
  obtain ⟨u,hu⟩ := hh (Only s D) (only_finite (model_finite (A := A) a))
    (onlyAssignment gc) (onlyAssignment fb) (only_injective gc hgc) (only_injective fb hfb)
    (only_preserves gc fb (fun x y => (g.preserves () () x y).trans (f.preserves () () x y).symm))
  have hu' (z : D) : u.forward s (gc z) = fb z := hu s (slot D z)
  let Cnew := {y : C // ∀ z : D, g.map () z ≠ y}
  let : Finite (Sigma (model A s a).Point) := (model_finite (A := A) a).to_finite
  let : Finite (Sigma (model A s b).Point) := (model_finite (A := A) b).to_finite
  let : Finite (Sigma (model A s c).Point) := (model_finite (A := A) c).to_finite
  let : Finite D := Finite.of_injective (fun z : D => (⟨(),z⟩ : Sigma (model A s a).Point)) (by intro x y h; cases h; rfl)
  let : Finite B := Finite.of_injective (fun z : B => (⟨(),z⟩ : Sigma (model A s b).Point)) (by intro x y h; cases h; rfl)
  let : Finite C := Finite.of_injective (fun z : C => (⟨(),z⟩ : Sigma (model A s c).Point)) (by intro x y h; cases h; rfl)
  let : Fintype B := Fintype.ofFinite B
  let : Fintype Cnew := Fintype.ofFinite Cnew
  let bad : List (X s × Quotient E) :=
    (Finset.univ : Finset (Cnew × B)).toList.map
      fun p => (u.forward s p.1.val.val, Quotient.mk E p.2.val)
  have outside : ∀ p ∈ bad, ∀ z : D, ¬ E.r (fb z) p.1 := by
    intro p hp z h
    obtain ⟨⟨y,x⟩,_,rfl⟩ := List.mem_map.mp hp
    change E.r (fb z) (u.forward s y.val.val) at h
    rw [← hu' z] at h
    have h' : E.r (gc z) y.val.val :=
      (hE _ _ _ _ (u.preserves s s _ _)).mp h
    exact y.property z (Subtype.ext (c.property _ (g.map () z).property _ y.val.property h'))
  obtain ⟨w,hw,havoid⟩ := SelfOwnerFreshness.avoid_owners hn hh hno E hE floor proper fb bad outside
  let move (y : X s) := w.forward s (u.forward s y)
  have hinj : Function.Injective move := by
    intro x y he
    have e := congrArg (w.backward s) he
    simp only [move,w.backward_forward] at e
    have e' := congrArg (u.backward s) e
    simpa only [u.backward_forward] using e'
  have hp (x y : X s) : A.colour s s (move x) (move y) = A.colour s s x y :=
    (w.preserves s s _ _).trans (u.preserves s s _ _)
  have base (z : D) : move (gc z) = fb z := by
    change w.forward s (u.forward s (gc z)) = fb z
    rw [hu' z,hw z]
  have cross (x : B) (y : C) (h : E.r x.val (move y.val)) :
      ∃ z : D, f.map () z = x ∧ g.map () z = y := by
    by_cases hbase : ∃ z : D, g.map () z = y
    · obtain ⟨z,hz⟩ := hbase
      have hy : move y.val = fb z := by rw [← hz]; exact base z
      rw [hy] at h
      exact ⟨z,Subtype.ext (b.property _ x.property _ (f.map () z).property h).symm,hz⟩
    · let y' : Cnew := ⟨y,fun z hz => hbase ⟨z,hz⟩⟩
      have hmem : (u.forward s y.val, Quotient.mk E x.val) ∈ bad :=
        List.mem_map.mpr ⟨(y',x),by simp,rfl⟩
      exact (havoid _ hmem (Quotient.sound (E.iseqv.symm h))).elim
  let dset := b.val ∪ c.val.image move
  have dsep : ∀ x ∈ dset, ∀ y ∈ dset, E.r x y → x = y := by
    intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact b.property x hx y hy hxy
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨t,ht,ht'⟩ := cross ⟨x,hx⟩ ⟨z,hz⟩ hxy
      exact (congrArg Subtype.val ht).symm.trans
        ((base t).symm.trans (congrArg (move ∘ Subtype.val) ht'))
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨t,ht,ht'⟩ := cross ⟨y,hy⟩ ⟨z,hz⟩ (E.iseqv.symm hxy)
      exact ((congrArg Subtype.val ht).symm.trans
        ((base t).symm.trans (congrArg (move ∘ Subtype.val) ht'))).symm
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
      exact congrArg move (c.property z hz q hq ((hE _ _ _ _ (hp z q)).mp hxy))
  let d : Index E := ⟨dset,dsep⟩
  let i : Emb (model A s b) (model A s d) := inclusion (fun _ hx => Finset.mem_union_left _ hx)
  let j : Emb (model A s c) (model A s d) := {
    map := fun _ y => ⟨move y.val,Finset.mem_union_right _ (Finset.mem_image_of_mem move y.property)⟩
    injective := fun _ _ _ he => Subtype.ext (hinj (congrArg Subtype.val he))
    preserves := fun _ _ x y => hp x.val y.val }
  refine ⟨d,i,j,Emb.ext ?_,?_⟩
  · intro t z; cases t
    exact Subtype.ext (base z).symm
  · intro x y he
    have hxy : x.val = move y.val := congrArg Subtype.val he
    exact cross x y (hxy ▸ E.iseqv.refl x.val)

end Amalgamation

abbrev ambient (A : Palette.{0,v,0} S X) (s : S) :=
  Model.ofPalette (StandardSortFactors.selfPalette A s)

def toAmbient {E : Setoid (X s)} (F : Index E) : Emb (model A s F) (ambient A s) where
  map _ x := x.val
  injective _ _ _ h := Subtype.ext h
  preserves _ _ _ _ := rfl

/-- The finite charts in the age are exactly the fine diagrams admitting an
    embedding into the ambient sort with separated cut owners. -/
theorem chart_iff {E : Setoid (X s)} (B : Model.{0,v,0} (language A s))
    (hB : FiniteFamily B.Point) :
    (∃ F : Index E, Nonempty (Iso B (model A s F))) ↔
    ∃ f : Emb B (ambient A s), ∀ x y : B.Point (), E.r (f.map () x) (f.map () y) → x = y := by
  classical
  constructor
  · rintro ⟨F,⟨i⟩⟩
    refine ⟨i.emb.trans (toAmbient F),?_⟩
    intro x y h
    apply i.emb.injective ()
    apply Subtype.ext
    exact F.property _ (i.emb.map () x).property _ (i.emb.map () y).property h
  · rintro ⟨f,hf⟩
    let : Finite (Sigma B.Point) := hB.to_finite
    let : Finite (B.Point ()) := Finite.of_injective (fun z : B.Point () => (⟨(),z⟩ : Sigma B.Point))
      (by intro x y h; cases h; rfl)
    let : Fintype (B.Point ()) := Fintype.ofFinite _
    let F : Finset (X s) := Finset.univ.image (f.map ())
    have hF : ∀ x ∈ F, ∀ y ∈ F, E.r x y → x = y := by
      intro x hx y hy he
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
      exact congrArg (f.map ()) (hf a b he)
    let G : Index E := ⟨F,hF⟩
    let e : Emb B (model A s G) := {
      map := fun t x => by cases t; exact ⟨f.map () x,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      injective := by
        intro t x y h; cases t
        exact f.injective () (congrArg (fun q : (model A s G).Point () => q.val) h)
      preserves := by intro t u x y; cases t; cases u; exact f.preserves () () x y }
    refine ⟨G,⟨⟨e,?_⟩⟩⟩
    intro t y; cases t
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp y.property
    exact ⟨x,Subtype.ext hx⟩

/-- A countable enumeration of finite subsets, using finite initial
    segments of an injection to the natural numbers. -/
theorem index_countable {α : Type v} [Countable α] (E : Setoid α) : Countable (Index E) := by
  classical
  obtain ⟨rank,hr⟩ := Countable.exists_injective_nat α
  let C (n : Nat) := {x : α // rank x ≤ n}
  let V (n : Nat) := {F : Index E // ∀ x ∈ F.val, rank x ≤ n}
  let (n : Nat) : Finite (C n) := Finite.of_injective
    (fun x : C n => (⟨rank x.val, Nat.lt_succ_of_le x.property⟩ : Fin (n+1)))
    (by intro x y h; exact Subtype.ext (hr (congrArg Fin.val h)))
  have finiteV (n : Nat) : Finite (V n) := by
    let f (F : V n) : C n → Prop := fun x => x.val ∈ F.val.val
    apply Finite.of_injective f
    intro F G h
    apply Subtype.ext; apply Subtype.ext; ext x
    constructor
    · intro hx
      exact (congrFun h (⟨x,F.property x hx⟩ : C n)).mp hx
    · intro hx
      exact (congrFun h (⟨x,G.property x hx⟩ : C n)).mpr hx
  let (n : Nat) : Finite (V n) := finiteV n
  let f : (Σ n : Nat, V n) → Index E := fun p => p.2.val
  apply Function.Surjective.countable (f := f)
  intro F
  have hb : ∃ n : Nat, ∀ x ∈ F.val.toList, rank x ≤ n := by
    induction F.val.toList with
    | nil => exact ⟨0,by simp⟩
    | cons a xs ih =>
      obtain ⟨n,hn⟩ := ih
      refine ⟨max (rank a) n,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_max_left _ _
      · exact (hn x hx).trans (le_max_right _ _)
  obtain ⟨n,hn⟩ := hb
  exact ⟨⟨n,⟨F,fun x hx => hn x (Finset.mem_toList.mpr hx)⟩⟩,rfl⟩

section Age
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)]
variable [Infinite (X s)]
variable (hn : ∀ J : S → Type v, TriangleNormal A J)
variable (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {E : Setoid (X s)} (hE : ColourInvariant (A.colour s s) E)
variable (floor : TopCuts.AboveFloor A s E) (proper : TopCuts.Proper E)

def emptyEmb (F : Index E) : Emb (model A s (empty E)) (model A s F) where
  map _ x := False.elim (Finset.notMem_empty _ x.property)
  injective _ x _ _ := False.elim (Finset.notMem_empty _ x.property)
  preserves _ _ x _ := False.elim (Finset.notMem_empty _ x.property)

/-- The actual countably indexed age of separated fine diagrams. -/
noncomputable def age : Age.{0,v,0,v} (language A s) (Index E) where
  model := model A s
  finite := model_finite
  inhabited := ⟨empty E⟩
  joint b c := by
    obtain ⟨d,i,j,_,_⟩ := strong_amalgam hn hh hno hE floor proper (empty E) b c (emptyEmb b) (emptyEmb c)
    exact ⟨d,⟨i,j⟩⟩
  amalgam a b c f g := by
    obtain ⟨d,i,j,h,_⟩ := strong_amalgam hn hh hno hE floor proper a b c f g
    exact ⟨d,i,j,h⟩

theorem hereditary : (age hn hh hno hE floor proper).Hereditary := by
  intro B hB h
  obtain ⟨F,⟨f⟩⟩ := h
  apply (chart_iff B hB).mpr
  refine ⟨f.trans (toAmbient F),?_⟩
  intro x y he
  apply f.injective ()
  exact Subtype.ext (F.property _ (f.map () x).property _ (f.map () y).property he)

include hn hh hno hE floor proper in
/-- Construct the actual countable homogeneous limit with exactly the
    finite fine diagrams that admit a separated realization. -/
theorem exists_transversal :
    ∃ M : Model.{0,v,0} (language A s), Countable (Sigma M.Point) ∧ M.FiniteExtension ∧
      (∀ J : Unit → Type v, ExtendsFiniteIsomorphisms M.palette J) ∧
      ∀ B : Model.{0,v,0} (language A s), FiniteFamily B.Point →
        (Nonempty (Emb B M) ↔ ∃ f : Emb B (ambient A s),
          ∀ x y : B.Point (), E.r (f.map () x) (f.map () y) → x = y) := by
  let : Countable (Index E) := index_countable E
  obtain ⟨M,hc,he,hh',ha⟩ := HomogeneousLimit.exists_homogeneous_limit
    (age hn hh hno hE floor proper) (hereditary hn hh hno hE floor proper)
  exact ⟨M,hc,he,hh',fun B hB => (ha B hB).trans (chart_iff B hB)⟩

end Age

/-- Exact age condition expressed in terms of actual separated fine diagrams. -/
def ExactAge (E : Setoid (X s)) (M : Model.{0,v,0} (language A s)) : Prop :=
  ∀ B : Model.{0,v,0} (language A s), FiniteFamily B.Point →
    (Nonempty (Emb B M) ↔ ∃ f : Emb B (ambient A s),
      ∀ x y : B.Point (), E.r (f.map () x) (f.map () y) → x = y)

/-- Lift every finite subset of the limit to real, owner-separated points.
    No normality of any quotient is used in this readout. -/
theorem lift_finite {E : Setoid (X s)} {M : Model.{0,v,0} (language A s)}
    (hAge : ExactAge E M) (F : Finset (M.Point ())) :
    ∃ k : {x : M.Point () // x ∈ F} → X s,
      (∀ x y, A.colour s s (k x) (k y) = M.colour () () x.val y.val) ∧
      (∀ x y, E.r (k x) (k y) → x = y) := by
  classical
  let B : Model.{0,v,0} (language A s) := {
    Point := fun _ => {x : M.Point () // x ∈ F}
    colour := fun _ _ x y => M.colour () () x.val y.val
    identity_iff := fun _ x y => (M.identity_iff () x.val y.val).trans
      ⟨Subtype.ext, congrArg Subtype.val⟩
    converse := fun _ _ x y => M.converse () () x.val y.val }
  let i : Emb B M := {
    map := fun t x => by cases t; exact x.val
    injective := by intro t x y h; cases t; exact Subtype.ext h
    preserves := by intro t u x y; cases t; cases u; rfl }
  have finiteB : FiniteFamily B.Point := by
    refine ⟨F.attach.toList.map (fun x => ⟨(),x⟩),?_⟩
    rintro ⟨t,x⟩; cases t
    exact List.mem_map.mpr ⟨x,Finset.mem_toList.mpr (Finset.mem_attach F x),rfl⟩
  obtain ⟨f,hf⟩ := (hAge B finiteB).mp ⟨i⟩
  exact ⟨f.map (),f.preserves () (),hf⟩

/-- Simultaneous lift of a triangle, allowing repeated vertices. -/
theorem lift_triple {E : Setoid (X s)} {M : Model.{0,v,0} (language A s)}
    (hAge : ExactAge E M) (a b c : M.Point ()) :
    ∃ x y z : X s, A.colour s s x y = M.colour () () a b ∧
      A.colour s s y z = M.colour () () b c ∧
      A.colour s s x z = M.colour () () a c ∧ (E.r x y → a = b) := by
  classical
  let F : Finset (M.Point ()) := {a,b,c}
  obtain ⟨k,hk,hsep⟩ := lift_finite hAge F
  let x : {x : M.Point () // x ∈ F} := ⟨a,by simp [F]⟩
  let y : {x : M.Point () // x ∈ F} := ⟨b,by simp [F]⟩
  let z : {x : M.Point () // x ∈ F} := ⟨c,by simp [F]⟩
  exact ⟨k x,k y,k z,hk x y,hk y z,hk x z,fun h => congrArg Subtype.val (hsep x y h)⟩

/-- Triangle completeness for the transversal limit follows from ordinary
    real triangle completeness and the exact separated age. -/
theorem normal_of_exactAge {E : Setoid (X s)} {M : Model.{0,v,0} (language A s)}
    (hAge : ExactAge E M) (hE : ColourInvariant (A.colour s s) E)
    (hn : ∀ J : S → Type v, TriangleNormal A J) (I : Unit → Type v) :
    TriangleNormal M.palette I := by
  intro d hI hd hs
  have ha : Admissible (StandardSortFactors.selfPalette A s) d := by
    refine ⟨hd.diagonal,hd.converse,?_⟩
    intro t u r i j k; cases t; cases u; cases r
    obtain ⟨a,b,c,hab,hbc,hac⟩ := hd.triangles () () () i j k
    obtain ⟨x,y,z,hxy,hyz,hxz,_⟩ := lift_triple hAge a b c
    exact ⟨x,y,z,hxy.trans hab,hyz.trans hbc,hxz.trans hac⟩
  obtain ⟨g,hg⟩ := StandardSortFactors.self_normal hn I d hI ha hs
  let B : Model.{0,v,0} (language A s) :=
    ⟨I,d,hs,hd.converse⟩
  let f : Emb B (ambient A s) := {
    map := g
    injective := by
      intro t x y h
      apply (hs t x y).mp
      rw [← hg t t x y,h]
      exact ((StandardSortFactors.selfPalette A s).identity_iff t _ _).mpr rfl
    preserves := hg }
  have sep (i j : I ()) (hij : E.r (g () i) (g () j)) : i = j := by
    obtain ⟨a,b,c,hab,_,_⟩ := hd.triangles () () () i j j
    obtain ⟨x,y,z,hxy,_,_,hcut⟩ := lift_triple hAge a b c
    have he : E.r x y := (hE _ _ _ _ ((hg () () i j).trans (hxy.trans hab).symm)).mp hij
    have hab' : a = b := hcut he
    apply (hs () i j).mp
    exact hab.symm.trans ((M.identity_iff () a b).mpr hab')
  obtain ⟨e⟩ := (hAge B hI).mpr ⟨f,sep⟩
  exact ⟨e.map,e.preserves⟩

/-- Actual countable homogeneous triangle-normal transversal with the
    exact separated fine age. -/
theorem exists_normal_transversal [Finite S] [DecidableEq S]
    [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)] [Infinite (X s)]
    (hn : ∀ J : S → Type v, TriangleNormal A J)
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    {E : Setoid (X s)} (hE : ColourInvariant (A.colour s s) E)
    (floor : TopCuts.AboveFloor A s E) (proper : TopCuts.Proper E) :
    ∃ M : Model.{0,v,0} (language A s), Countable (Sigma M.Point) ∧ M.FiniteExtension ∧
      (∀ I : Unit → Type v, ExtendsFiniteIsomorphisms M.palette I) ∧
      (∀ I : Unit → Type v, TriangleNormal M.palette I) ∧ ExactAge E M := by
  obtain ⟨M,hc,he,hh',ha⟩ := exists_transversal hn hh hno hE floor proper
  exact ⟨M,hc,he,hh',normal_of_exactAge ha hE hn,ha⟩

/-- An exact separated age has an infinite limit whenever the owner set
    itself is infinite. -/
theorem infinite_of_exactAge {E : Setoid (X s)} {M : Model.{0,v,0} (language A s)}
    [Infinite (Quotient E)] (hAge : ExactAge E M) : Infinite (M.Point ()) := by
  classical
  apply not_finite_iff_infinite.mp
  intro hfin
  let : Finite (M.Point ()) := hfin
  let : Fintype (M.Point ()) := Fintype.ofFinite _
  let n := Fintype.card (M.Point ()) + 1
  let T := ULift.{v} (Fin n)
  let owner (i : T) : Quotient E := Infinite.natEmbedding (Quotient E) i.down.val
  have owner_inj : Function.Injective owner := by
    intro i j h
    apply ULift.ext; apply Fin.ext
    exact (Infinite.natEmbedding (Quotient E)).injective h
  let k (i : T) : X s := Classical.choose (Quotient.mk_surjective (owner i))
  have hk (i : T) : Quotient.mk E (k i) = owner i := Classical.choose_spec (Quotient.mk_surjective (owner i))
  have sep (i j : T) (h : E.r (k i) (k j)) : i = j := by
    apply owner_inj
    exact (hk i).symm.trans ((Quotient.sound h).trans (hk j))
  have kinj : Function.Injective k := fun i j h => sep i j (h ▸ E.iseqv.refl _)
  let B := (ambient A s).induced (fun _ => T) (fun _ => k) (fun _ => kinj)
  let f := (ambient A s).inducedEmb (fun _ => T) (fun _ => k) (fun _ => kinj)
  let : Finite T := Finite.of_injective (fun i : T => i.down) (by intro i j h; exact ULift.ext h)
  let : Finite (Sigma B.Point) := Finite.of_injective (fun p : Sigma B.Point => (p.2 : T))
    (by rintro ⟨t,x⟩ ⟨u,y⟩ h; cases t; cases u; cases h; rfl)
  obtain ⟨g⟩ := (hAge B FiniteFamily.of_finite).mpr ⟨f,sep⟩
  let : Fintype T := Fintype.ofFinite _
  have hc := Fintype.card_le_of_injective (fun x : T => g.map () x) (g.injective ())
  have hcard : Fintype.card T = n := by
    calc
      Fintype.card T = Fintype.card (Fin n) := Fintype.card_congr Equiv.ulift
      _ = n := Fintype.card_fin n
  rw [hcard] at hc
  omega

end NspFormalization.TransversalAge
