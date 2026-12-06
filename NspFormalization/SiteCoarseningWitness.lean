import NspFormalization.OwnerFrameAlgebraicity

namespace NspFormalization.SiteCoarseningWitness
open OrbitAvoidance CoordinateForest OwnerFrameAlgebraicity
universe g u v i
variable {G : Type g} [Group G] {Z : Type u} {Y : Type v}

section Classes
variable (T : Action G Z) (K : Setoid Z)

def Invariant : Prop := ∀ g x y, K.r x y → K.r (T.act g x) (T.act g y)

def classStab (h : Invariant T K) (s : Z) : SubgroupData G where
  mem g := K.r (T.act g s) s
  one_mem := by rw [T.one_act]
  mul_mem := by
    intro a b ha hb
    rw [T.mul_act]
    exact K.iseqv.trans (h a _ _ hb) ha
  inv_mem := by
    intro a ha
    have he := h a⁻¹ _ _ ha
    rw [T.inv_act] at he
    exact K.iseqv.symm he

theorem pointStab_le (h : Invariant T K) (s : Z) (a : G) (ha : (T.stabilizer s).mem a) :
    (classStab T K h s).mem a := by
  change T.act a s = s at ha
  change K.r (T.act a s) s
  rw [ha]

end Classes

section FiniteOrbits
variable (V : Action G Y) (H : SubgroupData G)

def Alg (x : Y) : Prop := Finite (V.Orbit H x)

theorem alg_move {a : G} (ha : (H).mem a) (x : Y) : Alg V H (V.act a x) ↔ Alg V H x := by
  have same (a : G) (ha : (H).mem a) (x : Y) : Alg V H x → Alg V H (V.act a x) := by
    intro hf
    let f (z : V.Orbit H (V.act a x)) : V.Orbit H x :=
      ⟨z.val,by obtain ⟨b,hb,hz⟩ := z.property; exact ⟨b*a,H.mul_mem hb ha,by rw [V.mul_act,hz]⟩⟩
    exact @Finite.of_injective _ _ hf f (fun _ _ h => Subtype.ext (congrArg (fun z : V.Orbit H x => z.val) h))
  exact ⟨fun h => by simpa only [V.inv_act] using same a⁻¹ (H.inv_mem ha) (V.act a x) h,same a ha x⟩

/-- The diagonal action on a finite family of actual values. -/
def tupleAction (I : Type i) : Action G (I → Y) where
  act a z i := V.act a (z i)
  one_act z := funext (fun i => V.one_act (z i))
  mul_act a b z := funext (fun i => V.mul_act a b (z i))

theorem tuple_orbit_finite {I : Type i} [Finite I] (z : I → Y)
    (h : ∀ i, Alg V H (z i)) : Finite ((tupleAction V I).Orbit H z) := by
  classical
  let : ∀ i, Finite (V.Orbit H (z i)) := h
  let : Fintype I := Fintype.ofFinite I
  let : ∀ i, Fintype (V.Orbit H (z i)) := fun i => Fintype.ofFinite _
  let f (p : (tupleAction V I).Orbit H z) (i : I) : V.Orbit H (z i) :=
    ⟨p.val i,by obtain ⟨a,ha,hp⟩ := p.property; exact ⟨a,ha,congrFun hp i⟩⟩
  exact Finite.of_injective f (fun p q hp => Subtype.ext (funext (fun i => congrArg Subtype.val (congrFun hp i))))

/-- The subgroup fixing the finite-orbit set pointwise inside H. -/
def fixAlg : SubgroupData G := H.inter (V.fixing (Alg V H))

theorem fixAlg_index (hf : Finite {x : Y // Alg V H x}) : H.FiniteIndexIn (fixAlg V H) := by
  classical
  let I := {x : Y // Alg V H x}
  let : Finite I := hf
  let z : I → Y := Subtype.val
  let U := tupleAction V I
  let O := U.Orbit H z
  let : Finite O := tuple_orbit_finite V H z (fun i => i.property)
  let : Fintype O := Fintype.ofFinite O
  let rep (x : O) := Classical.choose x.property
  refine ⟨(Finset.univ : Finset O).toList.map rep,?_⟩
  intro a ha
  let x : O := ⟨U.act a z,a,ha,rfl⟩
  have hr := Classical.choose_spec x.property
  refine ⟨rep x,List.mem_map.mpr ⟨x,by simp,rfl⟩,?_⟩
  change H.mem ((rep x)⁻¹*a) ∧ ∀ y, Alg V H y → V.act ((rep x)⁻¹*a) y = y
  refine ⟨H.mul_mem (H.inv_mem hr.1) ha,?_⟩
  intro y hy
  have he : V.act (rep x) y = V.act a y := congrFun hr.2 (⟨y,hy⟩ : I)
  rw [V.mul_act,← he,V.inv_act]

theorem avoid_nonalg (hf : Finite {x : Y // Alg V H x}) (bad : List (Y × Y))
    (hb : ∀ p ∈ bad, ¬ Alg V H p.1) :
    ∃ a, (fixAlg V H).mem a ∧ ∀ p ∈ bad, V.act a p.1 ≠ p.2 := by
  apply V.avoid
  intro p hp
  apply V.infinite_orbit_of_relative_index H (fixAlg V H) (fixAlg_index V H hf)
  exact not_finite_iff_infinite.mp (hb p hp)

end FiniteOrbits

section Geometry
variable [PartialOrder Y]
variable (T : Action G Z) (V : Action G Y)

/-- Only the finite ancestor and unary-algebraicity interface is used here.
    A constant root can be included as an ancestor of every frame entry. -/
structure Geometry where
  slot : Fin 2 → Hom T V
  jointly_injective : ∀ x y, (∀ i, slot i x = slot i y) → x = y
  finite_upper : ∀ x : Y, Finite {y : Y // x ≤ y}
  upper_chain : ∀ {x y z : Y}, x ≤ y → x ≤ z → y ≤ z ∨ z ≤ y
  order_move : ∀ a (x y : Y), V.act a x ≤ V.act a y ↔ x ≤ y
  ancestor_fixed : ∀ {x y : Y}, x ≤ y → ∀ a, V.act a x = x → V.act a y = y
  unary : ∀ (L : List Y), L ≠ [] → ∀ y,
    Finite (V.Orbit (V.fixing (· ∈ L)) y) → ∃ x ∈ L, x ≤ y

variable (D : Geometry T V) (K : Setoid Z) (hK : Invariant T K) (s : Z)
local notation "H" => classStab T K hK s
local notation "Al" => Alg V H

def Upper (y : Y) : Prop := ∃ i : Fin 2, D.slot i s ≤ y

theorem upper_finite : Finite {y : Y // Upper T V D s y} := by
  classical
  let : ∀ i : Fin 2, Finite {y : Y // D.slot i s ≤ y} := fun i => D.finite_upper _
  let : ∀ i : Fin 2, Fintype {y : Y // D.slot i s ≤ y} := fun i => Fintype.ofFinite _
  let f (y : {y : Y // Upper T V D s y}) : Σ i : Fin 2, {z : Y // D.slot i s ≤ z} :=
    ⟨y.property.choose,⟨y.val,y.property.choose_spec⟩⟩
  exact Finite.of_injective f (fun _ _ he => Subtype.ext (congrArg (fun z : Σ i : Fin 2, {z : Y // D.slot i s ≤ z} => z.2.val) he))

theorem alg_upper (y : Y) (hy : Al y) : Upper T V D s y := by
  let L := [D.slot 0 s,D.slot 1 s]
  have incl (a : G) (ha : (V.fixing (· ∈ L)).mem a) : (H).mem a := by
    apply pointStab_le
    change T.act a s = s
    apply D.jointly_injective
    intro i
    rw [(D.slot i).equivariant]
    have he : i = 0 ∨ i = 1 := by omega
    rcases he with rfl | rfl <;> apply ha <;> simp [L]
  obtain ⟨x,hx,hxy⟩ := D.unary L (by simp [L]) y (orbit_finite_mono V incl y hy)
  simp [L] at hx
  rcases hx with rfl | rfl
  · exact ⟨0,hxy⟩
  · exact ⟨1,hxy⟩

include D in
theorem alg_finite : Finite {y : Y // Al y} := by
  let := upper_finite T V D s
  exact Finite.of_injective (fun y : {y : Y // Al y} => (⟨y.val,alg_upper T V D K hK s y.val y.property⟩ : {y : Y // Upper T V D s y}))
    (fun _ _ he => Subtype.ext (congrArg (fun z : {y : Y // Upper T V D s y} => z.val) he))

/-- A single translate avoids the entire old finite ancestor frame and
    fixes the finite-orbit owner values pointwise. -/
theorem fresh_translate : ∃ a, (H).mem a ∧ (∀ y, Al y → V.act a y = y) ∧
    ∀ x, Upper T V D s x → ¬ Al x → ¬ Upper T V D s (V.act a x) := by
  classical
  let : Finite {y : Y // Upper T V D s y} := upper_finite T V D s
  let : Fintype {y : Y // Upper T V D s y} := Fintype.ofFinite _
  let L := (Finset.univ : Finset {y : Y // Upper T V D s y}).toList.map Subtype.val
  have hL (y : Y) : y ∈ L ↔ Upper T V D s y := by
    constructor
    · intro hy
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
      exact x.property
    · intro hy
      exact List.mem_map.mpr ⟨⟨y,hy⟩,by simp,rfl⟩
  let bad := ((L.filter (fun y => decide (¬ Al y))).product L)
  have hb (p : Y × Y) (hp : p ∈ bad) : ¬ Al p.1 := by
    have he := (List.mem_product.mp hp).1
    exact of_decide_eq_true (List.mem_filter.mp he).2
  obtain ⟨a,ha,havoid⟩ := avoid_nonalg V H (alg_finite T V D K hK s) bad hb
  refine ⟨a,ha.1,ha.2,?_⟩
  intro x hx hn hbad
  apply havoid (x,V.act a x) ?_ rfl
  exact List.mem_product.mpr ⟨List.mem_filter.mpr ⟨(hL x).mpr hx,decide_eq_true hn⟩,(hL _).mpr hbad⟩

/-- A lower value outside the finite-orbit set and below the common
    ancestor can be moved without changing the opposite slot or the bound.
    This is the actual automorphism witness for one of the two coarsenings. -/
theorem coarsening_witness (i j : Fin 2) (c b u : Y)
    (hc : D.slot j s ≤ c) (hu : D.slot i s ≤ u) (hub : u < b) (hbc : b ≤ c)
    (hcommon : ∀ x, D.slot i s ≤ x → D.slot j s ≤ x → c ≤ x)
    (hb : Al b ∨ b = c) (hual : ¬ Al u) :
    ∃ t g, K.r t s ∧ K.r t (T.act g t) ∧ T.act g s = s ∧
      D.slot j (T.act g t) = D.slot j t ∧
      ∃ a, t = T.act a s ∧ V.act g (V.act a b) = V.act a b ∧
        V.act g (V.act a u) ≠ V.act a u := by
  obtain ⟨a,ha,hfix,hfresh⟩ := fresh_translate T V D K hK s
  let t := T.act a s
  let L := [D.slot 0 s,D.slot 1 s,D.slot j t]
  have huold : ¬ Upper T V D s (V.act a u) := hfresh u ⟨i,hu⟩ hual
  have huopp : ¬ D.slot j t ≤ V.act a u := by
    intro he
    change D.slot j (T.act a s) ≤ V.act a u at he
    rw [(D.slot j).equivariant] at he
    exact (not_le_of_gt (lt_of_lt_of_le hub hbc)) (hcommon u hu ((D.order_move a _ _).mp he))
  have hfin : ¬ Finite (V.Orbit (V.fixing (· ∈ L)) (V.act a u)) := by
    intro hf
    obtain ⟨x,hx,hxu⟩ := D.unary L (by simp [L]) _ hf
    simp [L] at hx
    rcases hx with rfl | rfl | rfl
    · exact huold ⟨0,hxu⟩
    · exact huold ⟨1,hxu⟩
    · exact huopp hxu
  have move : ∃ g, (V.fixing (· ∈ L)).mem g ∧ V.act g (V.act a u) ≠ V.act a u := by
    by_contra hn
    apply hfin
    have fixed (g : G) (hg : (V.fixing (· ∈ L)).mem g) : V.act g (V.act a u) = V.act a u := by
      by_contra he
      exact hn ⟨g,hg,he⟩
    exact Finite.of_injective (fun _ : V.Orbit (V.fixing (· ∈ L)) (V.act a u) => ()) (by
      intro x y _
      obtain ⟨g,hg,hx⟩ := x.property
      obtain ⟨k,hk,hy⟩ := y.property
      exact Subtype.ext (hx.symm.trans ((fixed g hg).trans ((fixed k hk).symm.trans hy))))
  obtain ⟨g,hg,hgu⟩ := move
  have hgs : T.act g s = s := by
    apply D.jointly_injective
    intro l
    rw [(D.slot l).equivariant]
    have he : l = 0 ∨ l = 1 := by omega
    rcases he with rfl | rfl <;> apply hg <;> simp [L]
  have hgj : V.act g (D.slot j t) = D.slot j t := hg _ (by simp [L])
  have hgb : V.act g (V.act a b) = V.act a b := by
    rcases hb with hab | rfl
    · rw [hfix b hab]
      obtain ⟨l,hl⟩ := alg_upper T V D K hK s b hab
      apply D.ancestor_fixed hl g
      rw [← (D.slot l).equivariant,hgs]
    · apply D.ancestor_fixed (x := D.slot j t) (y := V.act a b) ?_ g hgj
      change D.slot j (T.act a s) ≤ V.act a b
      rw [(D.slot j).equivariant]
      exact (D.order_move a _ _).mpr hc
  have ht : K.r t s := ha
  refine ⟨t,g,ht,?_,hgs,?_,a,rfl,hgb,hgu⟩
  · exact K.iseqv.trans ht (K.iseqv.symm (by simpa only [hgs] using hK g t s ht))
  · rw [(D.slot j).equivariant,hgj]

end Geometry

section Slice
variable (T : Action G Z) (V : Action G Y) (K : Setoid Z) (hK : Invariant T K)

include hK in
/-- A checked local slice kernel propagates to all slices of the same
    transitive site orbit, with the original bound readout unchanged. -/
theorem propagate (opp bound : Hom T V) (ht : Hom.Transitive T) (t : Z)
    (localKernel : ∀ x y, opp x = opp t → opp y = opp t → bound x = bound y → K.r x y) :
    ∀ x y, opp x = opp y → bound x = bound y → K.r x y := by
  intro x y hxy hby
  obtain ⟨a,ha⟩ := ht x t
  have hx : opp (T.act a x) = opp t := congrArg opp ha
  have hy : opp (T.act a y) = opp t := by rw [opp.equivariant,← hxy,← opp.equivariant,ha]
  have hb : bound (T.act a x) = bound (T.act a y) := by rw [bound.equivariant,bound.equivariant,hby]
  simpa only [T.inv_act] using hK a⁻¹ _ _ (localKernel _ _ hx hy hb)

end Slice
end NspFormalization.SiteCoarseningWitness

namespace NspFormalization.SiteCoarseningWitness
open OrbitAvoidance CoordinateForest OwnerFrameAlgebraicity
universe g u v
variable {Y : Type v} [PartialOrder Y]

theorem list_least (L : List Y) (hne : L ≠ [])
    (hc : ∀ x ∈ L, ∀ y ∈ L, x ≤ y ∨ y ≤ x) :
    ∃ x ∈ L, ∀ y ∈ L, x ≤ y := by
  induction L with
  | nil => exact (hne rfl).elim
  | cons a L ih =>
    by_cases hL : L = []
    · subst L
      exact ⟨a,by simp,by simp⟩
    · obtain ⟨m,hm,hmin⟩ := ih hL (fun x hx y hy => hc x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
      rcases hc a (by simp) m (List.mem_cons_of_mem _ hm) with ham | hma
      · refine ⟨a,by simp,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact le_rfl
        · exact ham.trans (hmin y hy)
      · refine ⟨m,List.mem_cons_of_mem _ hm,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hma
        · exact hmin y hy

theorem finite_least (P : Y → Prop) (hfinite : Finite {x : Y // P x})
    (hex : ∃ x, P x) (hc : ∀ x y, P x → P y → x ≤ y ∨ y ≤ x) :
    ∃ x, P x ∧ ∀ y, P y → x ≤ y := by
  classical
  let : Finite {x : Y // P x} := hfinite
  let : Fintype {x : Y // P x} := Fintype.ofFinite _
  let L := (Finset.univ : Finset {x : Y // P x}).toList.map Subtype.val
  have hL (x : Y) : x ∈ L ↔ P x := by
    constructor
    · intro hx
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
      exact z.property
    · intro hx
      exact List.mem_map.mpr ⟨⟨x,hx⟩,by simp,rfl⟩
  obtain ⟨p,hp⟩ := hex
  have hn : L ≠ [] := by
    intro he
    have h := (hL p).mpr hp
    rw [he] at h
    exact List.not_mem_nil h
  obtain ⟨x,hx,hm⟩ := list_least L hn (fun a ha b hb => hc a b ((hL a).mp ha) ((hL b).mp hb))
  exact ⟨x,(hL x).mp hx,fun y hy => hm y ((hL y).mpr hy)⟩

variable {G : Type g} [Group G] {Z : Type u}
variable (T : Action G Z) (V : Action G Y) (D : Geometry T V) (K : Setoid Z)
variable (hK : Invariant T K) (s : Z)
local notation "H" => classStab T K hK s
local notation "Al" => Alg V H

/-- The selected bound is the least ancestor lying in the finite-orbit set
    or equal to the specified least common ancestor. -/
theorem choose_bound (i : Fin 2) (c : Y) (hc : D.slot i s ≤ c) :
    ∃ b, D.slot i s ≤ b ∧ b ≤ c ∧ (Al b ∨ b = c) ∧
      ∀ x, D.slot i s ≤ x → (Al x ∨ x = c) → b ≤ x := by
  let P (x : Y) := D.slot i s ≤ x ∧ (Al x ∨ x = c)
  let : Finite {x : Y // D.slot i s ≤ x} := D.finite_upper _
  have hf : Finite {x : Y // P x} := Finite.of_injective
    (fun x : {x : Y // P x} => (⟨x.val,x.property.1⟩ : {x : Y // D.slot i s ≤ x}))
    (fun _ _ h => Subtype.ext (congrArg (fun z : {x : Y // D.slot i s ≤ x} => z.val) h))
  obtain ⟨b,hb,hmin⟩ := finite_least P hf ⟨c,hc,Or.inr rfl⟩ (fun _ _ hx hy => D.upper_chain hx.1 hy.1)
  exact ⟨b,hb.1,hmin c ⟨hc,Or.inr rfl⟩,hb.2,fun x hx he => hmin x ⟨hx,he⟩⟩

/-- When coarsening is nontrivial, choose the immediate predecessor along
    the finite actual ancestor chain. It is not in the finite-orbit set. -/
theorem predecessor (i : Fin 2) (b : Y) (hb : D.slot i s < b)
    (hmin : ∀ x, D.slot i s ≤ x → Al x → b ≤ x) :
    ∃ u, D.slot i s ≤ u ∧ u < b ∧ ¬ Al u ∧
      ∀ x, D.slot i s ≤ x → x < b → x ≤ u := by
  let P (x : Y) := D.slot i s ≤ x ∧ x < b
  let : Finite {x : Y // D.slot i s ≤ x} := D.finite_upper _
  have hf : Finite {x : Y // P x} := Finite.of_injective
    (fun x : {x : Y // P x} => (⟨x.val,x.property.1⟩ : {x : Y // D.slot i s ≤ x}))
    (fun _ _ h => Subtype.ext (congrArg (fun z : {x : Y // D.slot i s ≤ x} => z.val) h))
  obtain ⟨u,hu,hmax⟩ := @finite_least (OrderDual Y) _ P hf ⟨D.slot i s,le_rfl,hb⟩
    (fun x y hx hy => (D.upper_chain hx.1 hy.1).symm)
  exact ⟨u,hu.1,hu.2,fun h => (not_le_of_gt hu.2) (hmin u hu.1 h),fun x hx hxb => hmax x ⟨hx,hxb⟩⟩

section Descend
variable {B : Type v} (p : Z → B) (onto : Function.Surjective p)

/-- Descend an equivalence after proving that it contains the actual
    projection kernel. No section or choice of representatives is assumed. -/
noncomputable def descendSetoid : Setoid B where
  r a b := K.r (Classical.choose (onto a)) (Classical.choose (onto b))
  iseqv := ⟨fun _ => K.iseqv.refl _,K.iseqv.symm,K.iseqv.trans⟩

include onto in
theorem descend_iff (ker : ∀ x y, p x = p y → K.r x y) (x y : Z) :
    (descendSetoid K p onto).r (p x) (p y) ↔ K.r x y := by
  have hx := ker (Classical.choose (onto (p x))) x (Classical.choose_spec (onto (p x)))
  have hy := ker (Classical.choose (onto (p y))) y (Classical.choose_spec (onto (p y)))
  exact ⟨fun h => K.iseqv.trans (K.iseqv.symm hx) (K.iseqv.trans h hy),
    fun h => K.iseqv.trans hx (K.iseqv.trans h (K.iseqv.symm hy))⟩
end Descend

include hK in
theorem descend_invariant {B : Type v} (U : Action G B) (p : Hom T U) (onto : Function.Surjective p)
    (ker : ∀ x y, p x = p y → K.r x y) : Invariant U (descendSetoid K p onto) := by
  intro a x y h
  obtain ⟨x,rfl⟩ := onto x
  obtain ⟨y,rfl⟩ := onto y
  rw [← p.equivariant,← p.equivariant]
  exact (descend_iff K p onto ker _ _).mpr (hK a _ _ ((descend_iff K p onto ker _ _).mp h))

end NspFormalization.SiteCoarseningWitness
