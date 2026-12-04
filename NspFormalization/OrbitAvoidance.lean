import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Finite.Basic
import NspFormalization.MultiGapPlacement
import NspFormalization.CoordinateCharts

namespace NspFormalization.OrbitAvoidance
universe u v w
variable {G : Type u} [Group G]

/-- The subgroup interface used by finite coset covers. -/
structure SubgroupData (G : Type u) [Group G] where
  mem : G → Prop
  one_mem : mem 1
  mul_mem : ∀ {a b}, mem a → mem b → mem (a * b)
  inv_mem : ∀ {a}, mem a → mem a⁻¹

namespace SubgroupData
variable (H K : SubgroupData G)

def top : SubgroupData G := ⟨fun _ => True,trivial,fun _ _ => trivial,fun _ => trivial⟩

def inter : SubgroupData G := ⟨fun a => H.mem a ∧ K.mem a,⟨H.one_mem,K.one_mem⟩,
  fun ha hb => ⟨H.mul_mem ha.1 hb.1,K.mul_mem ha.2 hb.2⟩,fun ha => ⟨H.inv_mem ha.1,K.inv_mem ha.2⟩⟩

def InCoset (a x : G) : Prop := H.mem (a⁻¹ * x)

theorem coset_mul_iff (a g x : G) : H.InCoset a (g * x) ↔ H.InCoset (g⁻¹ * a) x := by
  simp [InCoset,mul_assoc]

theorem coset_same {a x y : G} (hx : H.InCoset a x) (hy : H.InCoset a y) :
    H.mem (x⁻¹ * y) := by
  have h := H.mul_mem (H.inv_mem hx) hy
  change H.mem ((a⁻¹ * x)⁻¹ * (a⁻¹ * y)) at h
  simpa [mul_assoc] using h

theorem not_coset_of_mul {a x y : G} (hx : ¬ H.InCoset a x) (hy : H.mem y) : ¬ H.InCoset a (x * y) := by
  intro h
  have h' := H.mul_mem h (H.inv_mem hy)
  change H.mem ((a⁻¹ * (x * y)) * y⁻¹) at h'
  exact hx (by simpa [InCoset,mul_assoc] using h')

/-- A finite family of left K-cosets covers H. Representatives need not
    lie in H; this is equivalent to finite relative index. -/
def FiniteIndexIn : Prop := ∃ reps : List G, ∀ x, H.mem x → ∃ a ∈ reps, K.InCoset a x

def Cover (L : List (SubgroupData G)) : Prop := ∃ reps : SubgroupData G → List G,
  ∀ x, H.mem x → ∃ K ∈ L, ∃ a ∈ reps K, K.InCoset a x

theorem finiteIndex_trans {H K L : SubgroupData G}
    (hHK : H.FiniteIndexIn K) (hKL : K.FiniteIndexIn L) : H.FiniteIndexIn L := by
  obtain ⟨as,ha⟩ := hHK
  obtain ⟨bs,hb⟩ := hKL
  refine ⟨as.flatMap (fun a => bs.map (a * ·)),?_⟩
  intro x hx
  obtain ⟨a,ham,ha'⟩ := ha x hx
  obtain ⟨b,hbm,hb'⟩ := hb (a⁻¹ * x) ha'
  refine ⟨a*b,List.mem_flatMap.mpr ⟨a,ham,List.mem_map.mpr ⟨b,hbm,rfl⟩⟩,?_⟩
  simpa [InCoset,mul_assoc] using hb'

/-- Finite coset cover lemma, in relative form inside H. The induction
    stays in the ambient group and restricts to intersections, so no
    separate quotient-group or subgroup type construction is necessary. -/
theorem finite_index_of_cover (L : List (SubgroupData G)) (H : SubgroupData G) (hc : H.Cover L) :
    ∃ K ∈ L, H.FiniteIndexIn K := by
  classical
  induction L generalizing H with
  | nil =>
    obtain ⟨reps,h⟩ := hc
    obtain ⟨K,hK,_,_,_⟩ := h 1 H.one_mem
    exact (List.not_mem_nil hK).elim
  | cons K L ih =>
    by_cases hK : H.FiniteIndexIn K
    · exact ⟨K,by simp,hK⟩
    obtain ⟨reps,h⟩ := hc
    have ex : ∃ g, H.mem g ∧ ∀ a ∈ reps K, ¬ K.InCoset a g := by
      by_contra hn
      apply hK
      refine ⟨reps K,?_⟩
      intro g hg
      by_contra hn'
      exact hn ⟨g,hg,fun a ha hga => hn' ⟨a,ha,hga⟩⟩
    obtain ⟨g,hg,havoid⟩ := ex
    have hinter : (H.inter K).Cover L := by
      refine ⟨fun M => (reps M).map (g⁻¹ * ·),?_⟩
      intro x hx
      obtain ⟨M,hM,a,ha,hax⟩ := h (g*x) (H.mul_mem hg hx.1)
      rcases List.mem_cons.mp hM with he | hm
      · subst M
        exact (K.not_coset_of_mul (havoid a ha) hx.2 hax).elim
      · exact ⟨M,hm,g⁻¹*a,List.mem_map.mpr ⟨a,ha,rfl⟩,(M.coset_mul_iff a g x).mp hax⟩
    obtain ⟨M,hM,bs,hbs⟩ := ih (H.inter K) hinter
    let base (a : G) : G := if e : ∃ y, H.mem y ∧ K.InCoset a y then Classical.choose e else 1
    have hbase (a : G) (e : ∃ y, H.mem y ∧ K.InCoset a y) : H.mem (base a) ∧ K.InCoset a (base a) := by
      simpa only [base,dite_eq_left e] using Classical.choose_spec e
    let more : List G := (reps K).flatMap (fun a => bs.map (base a * ·))
    have hcover : H.Cover L := by
      refine ⟨fun N => reps N ++ more,?_⟩
      intro x hx
      obtain ⟨N,hN,a,ha,hax⟩ := h x hx
      rcases List.mem_cons.mp hN with he | hn
      · subst N
        have e := hbase a ⟨x,hx,hax⟩
        have hrel : (H.inter K).mem ((base a)⁻¹*x) :=
          ⟨H.mul_mem (H.inv_mem e.1) hx,K.coset_same e.2 hax⟩
        obtain ⟨b,hb,hbx⟩ := hbs _ hrel
        refine ⟨M,hM,base a*b,List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩)),?_⟩
        simpa [InCoset,mul_assoc] using hbx
      · exact ⟨N,hn,a,List.mem_append.mpr (Or.inl ha),hax⟩
    obtain ⟨N,hN,hidx⟩ := ih H hcover
    exact ⟨N,List.mem_cons_of_mem _ hN,hidx⟩

end SubgroupData
/-- Left actions; no finiteness of the set of points is assumed. -/
structure Action (G : Type u) [Group G] (Y : Type v) where
  act : G → Y → Y
  one_act : ∀ x, act 1 x = x
  mul_act : ∀ g h x, act (g*h) x = act g (act h x)

namespace Action
variable {Y : Type v} (T : Action G Y)
open SubgroupData

theorem inv_act (g : G) (x : Y) : T.act g⁻¹ (T.act g x) = x := by
  rw [← T.mul_act,inv_mul_cancel,T.one_act]

theorem act_inv (g : G) (x : Y) : T.act g (T.act g⁻¹ x) = x := by
  rw [← T.mul_act,mul_inv_cancel,T.one_act]

theorem act_injective (g : G) : Function.Injective (T.act g) := by
  intro x y he
  simpa only [T.inv_act] using congrArg (T.act g⁻¹) he

def stabilizer (x : Y) : SubgroupData G where
  mem g := T.act g x = x
  one_mem := T.one_act x
  mul_mem := by intro a b ha hb; rw [T.mul_act,hb,ha]
  inv_mem := by
    intro a ha
    have he := congrArg (T.act a⁻¹) ha
    rw [T.inv_act] at he
    exact he.symm

theorem coset_stabilizer_iff (a g : G) (x : Y) : (T.stabilizer x).InCoset a g ↔ T.act g x = T.act a x := by
  change T.act (a⁻¹*g) x = x ↔ _
  rw [T.mul_act]
  constructor
  · intro h; simpa only [T.act_inv] using congrArg (T.act a) h
  · intro h; rw [h,T.inv_act]

def Orbit (H : SubgroupData G) (x : Y) := {y : Y // ∃ g, H.mem g ∧ T.act g x = y}

theorem finite_orbit_iff_index (H : SubgroupData G) (x : Y) :
    Finite (T.Orbit H x) ↔ H.FiniteIndexIn (T.stabilizer x) := by
  classical
  constructor
  · intro hf
    let : Finite (T.Orbit H x) := hf
    let : Fintype (T.Orbit H x) := Fintype.ofFinite _
    let rep (y : T.Orbit H x) : G := Classical.choose y.property
    refine ⟨(Finset.univ : Finset (T.Orbit H x)).toList.map rep,?_⟩
    intro g hg
    let y : T.Orbit H x := ⟨T.act g x,g,hg,rfl⟩
    refine ⟨rep y,List.mem_map.mpr ⟨y,by simp,rfl⟩,?_⟩
    exact (T.coset_stabilizer_iff _ _ _).mpr (Classical.choose_spec y.property).2.symm
  · rintro ⟨reps,hr⟩
    let ys := (reps.map (fun g => T.act g x)).toFinset
    have hy (y : T.Orbit H x) : y.val ∈ ys := by
      obtain ⟨g,hg,hx⟩ := y.property
      obtain ⟨a,ha,hag⟩ := hr g hg
      apply List.mem_toFinset.mpr
      exact List.mem_map.mpr ⟨a,ha,((T.coset_stabilizer_iff _ _ _).mp hag).symm.trans hx⟩
    exact Finite.of_injective (fun y : T.Orbit H x => (⟨y.val,hy y⟩ : ↥ys)) (by
      intro y z h; exact Subtype.ext (congrArg (fun w : ↥ys => w.val) h))

theorem infinite_orbit_of_relative_index (H K : SubgroupData G)
    (hHK : H.FiniteIndexIn K) (x : Y) (hinf : Infinite (T.Orbit H x)) : Infinite (T.Orbit K x) := by
  rw [← not_finite_iff_infinite] at hinf ⊢
  intro hf
  exact hinf ((T.finite_orbit_iff_index _ _).mpr (finiteIndex_trans hHK ((T.finite_orbit_iff_index _ _).mp hf)))

/-- The orbit stays infinite on passing from the full group to a
    subgroup of finite index. -/
theorem infinite_orbit_of_finite_index (H : SubgroupData G)
    (hH : (SubgroupData.top : SubgroupData G).FiniteIndexIn H) (x : Y)
    (hinf : Infinite (T.Orbit SubgroupData.top x)) : Infinite (T.Orbit H x) := by
  exact T.infinite_orbit_of_relative_index _ _ hH x hinf

/-- Avoid finitely many prescribed equalities, inside any subgroup H,
    provided that the source points have infinite H-orbits. -/
theorem avoid (H : SubgroupData G) (bad : List (Y × Y))
    (hinf : ∀ p ∈ bad, Infinite (T.Orbit H p.1)) :
    ∃ g, H.mem g ∧ ∀ p ∈ bad, T.act g p.1 ≠ p.2 := by
  classical
  by_contra hn
  let rep (p : Y × Y) : G := if e : ∃ g, T.act g p.1 = p.2 then Classical.choose e else 1
  have hre (p : Y × Y) (e : ∃ g, T.act g p.1 = p.2) : T.act (rep p) p.1 = p.2 := by
    simpa only [rep,dite_eq_left e] using Classical.choose_spec e
  have hc : H.Cover (bad.map (fun p => T.stabilizer p.1)) := by
    refine ⟨fun _ => bad.map rep,?_⟩
    intro g hg
    have he : ∃ p ∈ bad, T.act g p.1 = p.2 := by
      by_contra h
      exact hn ⟨g,hg,fun p hp he => h ⟨p,hp,he⟩⟩
    obtain ⟨p,hp,hgp⟩ := he
    refine ⟨T.stabilizer p.1,List.mem_map.mpr ⟨p,hp,rfl⟩,rep p,List.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
    exact (T.coset_stabilizer_iff _ _ _).mpr (hgp.trans (hre p ⟨g,hgp⟩).symm)
  obtain ⟨K,hK,hidx⟩ := finite_index_of_cover _ H hc
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hK
  exact (not_finite_iff_infinite.mpr (hinf p hp)) ((T.finite_orbit_iff_index _ _).mpr hidx)

def fixing (F : Y → Prop) : SubgroupData G where
  mem g := ∀ x, F x → T.act g x = x
  one_mem x _ := T.one_act x
  mul_mem := by intro a b ha hb x hx; rw [T.mul_act,hb x hx,ha x hx]
  inv_mem := by
    intro a ha x hx
    have he := congrArg (T.act a⁻¹) (ha x hx)
    rw [T.inv_act] at he
    exact he.symm

def preserving (F : Y → Prop) : SubgroupData G where
  mem g := ∀ x, F (T.act g x) ↔ F x
  one_mem x := by rw [T.one_act]
  mul_mem := by intro a b ha hb x; rw [T.mul_act,ha,hb]
  inv_mem := by
    intro a ha x
    have h := ha (T.act a⁻¹ x)
    rw [T.act_inv] at h
    exact h.symm

/-- Combining different point spaces, with one common acting group. -/
def sigma {I : Type w} {Y : I → Type v} (T : ∀ i, Action G (Y i)) : Action G (Sigma Y) where
  act g p := ⟨p.1,(T p.1).act g p.2⟩
  one_act := by rintro ⟨i,x⟩; rw [(T i).one_act]
  mul_act := by rintro g h ⟨i,x⟩; change Sigma.mk i ((T i).act (g*h) x) = _; rw [(T i).mul_act]

end Action

section RealAction
open SubgroupData
variable {S : Type u} {X : S → Type v} {A : Palette S X}

private theorem relabel_ext (a b : Relabelling A) (h : a.forward = b.forward) : a = b := by
  have hb : a.backward = b.backward := by
    funext s x
    calc
      a.backward s x = a.backward s (a.forward s (b.backward s x)) := by rw [h,b.forward_backward]
      _ = b.backward s x := a.backward_forward s _
  cases a; cases b; cases h; cases hb; rfl

private def inverse (a : Relabelling A) : Relabelling A where
  forward := a.backward
  backward := a.forward
  backward_forward := a.forward_backward
  forward_backward := a.backward_forward
  preserves s t x y := by
    have h := a.preserves s t (a.backward s x) (a.backward t y)
    simpa only [a.forward_backward] using h.symm

/-- Composition of actual colour-preserving permutations. -/
instance relabellingGroup : Group (Relabelling A) where
  one := Relabelling.id A
  mul a b := b.thenMove a
  inv := inverse
  mul_assoc _ _ _ := relabel_ext _ _ rfl
  one_mul _ := relabel_ext _ _ rfl
  mul_one _ := relabel_ext _ _ rfl
  inv_mul_cancel a := relabel_ext _ _ (by funext s x; exact a.backward_forward s x)

/-- The group acts on the actual total sorted carrier. -/
def realAction (A : Palette S X) : Action (Relabelling A) (Sigma X) where
  act a p := ⟨p.1,a.forward p.1 p.2⟩
  one_act := by rintro ⟨s,x⟩; rfl
  mul_act := by rintro a b ⟨s,x⟩; rfl

/-- The finite avoidance lemma over a real frame, with the orbit condition
    stated for its actual pointwise stabilizer. -/
theorem avoid_over_frame (A : Palette S X) (F : Sigma X → Prop) (bad : List (Sigma X × Sigma X))
    (hi : ∀ p ∈ bad, Infinite ((realAction A).Orbit ((realAction A).fixing F) p.1)) :
    ∃ a : Relabelling A, (∀ p, F p → (realAction A).act a p = p) ∧
      ∀ p ∈ bad, (realAction A).act a p.1 ≠ p.2 :=
  (realAction A).avoid ((realAction A).fixing F) bad hi

/-- The descended action on an actual quotient is a group action; the
    laws follow by evaluating both sides at real representatives. -/
noncomputable def coordinateAction {α : Type w} {B : Palette Unit (fun _ => α)} {s : S}
    (Q : CoordinateCharts.Coordinate A s B) : Action (Relabelling A) α where
  act := Q.actionMap
  one_act x := by
    obtain ⟨r,rfl⟩ := Q.onto x
    rw [Q.actionMap_eq]
    rfl
  mul_act a b x := by
    obtain ⟨r,rfl⟩ := Q.onto x
    rw [Q.actionMap_eq,Q.actionMap_eq,Q.actionMap_eq]
    rfl

end RealAction
end NspFormalization.OrbitAvoidance
