import NspFormalization.CutRigidity

namespace NspFormalization.DenseGapCuts
open CutRigidity
universe u v w
variable {D : Type u} {A : Type v} {G : Type w}
variable [LinearOrder D] [LinearOrder A]

section Pullback
variable [NoMinOrder A] [NoMaxOrder A]
variable (e : D → A) (em : StrictMono e) (ed : DenseImage e)

/-- Pull a cut back to a dense suborder. No transitivity on the surrounding
    interval is necessary. -/
def pull (L : OpenCut A) : OpenCut D where
  carrier := {d | e d ∈ L}
  nonempty := by
    obtain ⟨a,ha⟩ := L.nonempty
    obtain ⟨b,hb⟩ := exists_lt a
    obtain ⟨d,_,hd⟩ := ed b a hb
    exact ⟨d,L.lower hd.le ha⟩
  proper := by
    obtain ⟨a,ha⟩ := L.proper
    obtain ⟨b,hb⟩ := exists_gt a
    obtain ⟨d,hd,_⟩ := ed a b hb
    exact ⟨d,fun h => ha (L.lower hd.le h)⟩
  lower := fun h hd => L.lower (em.monotone h) hd
  rounded := by
    intro d hd
    obtain ⟨a,ha,hda⟩ := L.rounded _ hd
    obtain ⟨b,hdb,hba⟩ := ed (e d) a hda
    exact ⟨b,L.lower hba.le ha,em.lt_iff_lt.mp hdb⟩

@[simp] theorem mem_pull (L : OpenCut A) (d : D) :
    d ∈ pull e em ed L ↔ e d ∈ L := Iff.rfl

theorem pull_injective : Function.Injective (pull e em ed) := by
  intro L U h
  apply OpenCut.ext
  have transfer (L U : OpenCut A) (h : pull e em ed L = pull e em ed U)
      (a : A) (ha : a ∈ L) : a ∈ U := by
    obtain ⟨b,hb,hab⟩ := L.rounded a ha
    obtain ⟨d,had,hdb⟩ := ed a b hab
    have hd : d ∈ pull e em ed L := L.lower hdb.le hb
    rw [h] at hd
    exact U.lower had.le hd
  exact fun a => ⟨transfer L U h a,transfer U L h.symm a⟩

theorem pull_equivariant (act : Action G D) (tar : Action G A)
    (he : Equivariant act tar e) (g : G) (L : OpenCut A) :
    pull e em ed (OpenCut.map (tar g) L) = OpenCut.map (act g) (pull e em ed L) := by
  apply OpenCut.ext
  intro d
  simp only [mem_pull,OpenCut.mem_map]
  have h : (tar g).symm (e d) = e ((act g).symm d) := by
    apply (tar g).injective
    rw [(tar g).apply_symm_apply,← he g ((act g).symm d),(act g).apply_symm_apply]
  rw [h]

end Pullback

section DenseOrders

theorem dense_order (e : D → A) (em : StrictMono e) (ed : DenseImage e) : DenselyOrdered D :=
  ⟨fun a b hab => by
    obtain ⟨d,ha,hb⟩ := ed (e a) (e b) (em hab)
    exact ⟨d,em.lt_iff_lt.mp ha,em.lt_iff_lt.mp hb⟩⟩

theorem no_min_order [NoMinOrder A] (e : D → A) (em : StrictMono e) (ed : DenseImage e) : NoMinOrder D :=
  ⟨fun d => by
    obtain ⟨a,ha⟩ := exists_lt (e d)
    obtain ⟨b,_,hb⟩ := ed a (e d) ha
    exact ⟨b,em.lt_iff_lt.mp hb⟩⟩

theorem no_max_order [NoMaxOrder A] (e : D → A) (em : StrictMono e) (ed : DenseImage e) : NoMaxOrder D :=
  ⟨fun d => by
    obtain ⟨a,ha⟩ := exists_gt (e d)
    obtain ⟨b,hb,_⟩ := ed (e d) a ha
    exact ⟨b,em.lt_iff_lt.mp hb⟩⟩

end DenseOrders

section Rigidity
variable [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A] [Nonempty D]

/-- A dense reference orbit suffices for rigidity in a larger interval;
    the surrounding action need not be transitive or primitive. -/
theorem cut_eq_principal (act : Action G D) (tar : Action G A)
    (ht : Transitive act) (hp : Primitive act) (hf : FinitePairs act) (hu : UniqueOrder act)
    (e : D → A) (em : StrictMono e) (ed : DenseImage e) (he : Equivariant act tar e)
    (b : D → OpenCut A) (hb : Equivariant act (cutAction tar) b) :
    ∀ d, b d = OpenCut.principal (e d) := by
  let : DenselyOrdered D := dense_order e em ed
  let : NoMinOrder D := no_min_order e em ed
  let : NoMaxOrder D := no_max_order e em ed
  let f (d : D) := pull e em ed (b d)
  have ef : Equivariant act (cutAction act) f := by
    intro g d
    change pull e em ed (b (act g d)) = OpenCut.map (act g) (pull e em ed (b d))
    rw [hb g d]
    exact pull_equivariant e em ed act tar he g (b d)
  have ep : Equivariant act (cutAction act) (OpenCut.principal (A := D)) := by
    intro g d
    exact (OpenCut.map_principal (act g) d).symm
  have eq := rigid_primitive_cut act act ht hp ht hp hf hu f OpenCut.principal ef ep
  intro d
  apply pull_injective e em ed
  calc
    pull e em ed (b d) = OpenCut.principal d := congrFun eq d
    _ = pull e em ed (OpenCut.principal (e d)) := by
      apply OpenCut.ext
      intro x
      exact em.lt_iff_lt.symm

end Rigidity

/-- Transporting a new type as its distinguished point moves. -/
def FamilyEquivariant (act : Action G D) (tar : Action G A) (C : D → Set A) : Prop :=
  ∀ g d a, tar g a ∈ C (act g d) ↔ a ∈ C d

section Bounds
variable (act : Action G D) (tar : Action G A) (C : D → Set A)

theorem bounded_above_all (ht : Transitive act) (hc : FamilyEquivariant act tar C)
    {d : D} (h : ∃ b, ∀ x ∈ C d, x ≤ b) : ∀ t, ∃ b, ∀ x ∈ C t, x ≤ b := by
  obtain ⟨b,hb⟩ := h
  intro t
  obtain ⟨g,hg⟩ := ht d t
  refine ⟨tar g b,?_⟩
  intro x hx
  rw [← hg] at hx
  have hm : (tar g).symm x ∈ C d := (hc g d _).mp (by simpa using hx)
  simpa using (tar g).monotone (hb _ hm)

theorem bounded_below_all (ht : Transitive act) (hc : FamilyEquivariant act tar C)
    {d : D} (h : ∃ b, ∀ x ∈ C d, b ≤ x) : ∀ t, ∃ b, ∀ x ∈ C t, b ≤ x := by
  obtain ⟨b,hb⟩ := h
  intro t
  obtain ⟨g,hg⟩ := ht d t
  refine ⟨tar g b,?_⟩
  intro x hx
  rw [← hg] at hx
  have hm : (tar g).symm x ∈ C d := (hc g d _).mp (by simpa using hx)
  simpa using (tar g).monotone (hb _ hm)

variable [DenselyOrdered A] [NoMinOrder A]

theorem sup_equivariant (hc : FamilyEquivariant act tar C) (hne : ∀ d, ∃ x, x ∈ C d)
    (hb : ∀ d, ∃ b, ∀ x ∈ C d, x ≤ b) :
    Equivariant act (cutAction tar) (fun d => OpenCut.supPoints (C d) (hne d) (hb d)) := by
  intro g d
  apply OpenCut.ext
  intro a
  change (∃ t ∈ C (act g d), a < t) ↔ ∃ t ∈ C d, (tar g).symm a < t
  constructor
  · rintro ⟨t,ht,hat⟩
    exact ⟨(tar g).symm t,(hc g d _).mp (by simpa using ht),(tar g).symm.strictMono hat⟩
  · rintro ⟨t,ht,hat⟩
    exact ⟨tar g t,(hc g d t).mpr ht,by simpa using (tar g).strictMono hat⟩

theorem inf_equivariant (hc : FamilyEquivariant act tar C) (hne : ∀ d, ∃ x, x ∈ C d)
    (hb : ∀ d, ∃ b, ∀ x ∈ C d, b ≤ x) :
    Equivariant act (cutAction tar) (fun d => OpenCut.infPoints (C d) (hne d) (hb d)) := by
  intro g d
  apply OpenCut.ext
  intro a
  change (∃ b, a < b ∧ ∀ t ∈ C (act g d), b ≤ t) ↔
    ∃ b, (tar g).symm a < b ∧ ∀ t ∈ C d, b ≤ t
  constructor
  · rintro ⟨b,hab,hb'⟩
    refine ⟨(tar g).symm b,(tar g).symm.strictMono hab,?_⟩
    intro t ht
    have h := (tar g).symm.monotone (hb' (tar g t) ((hc g d t).mpr ht))
    simpa using h
  · rintro ⟨b,hab,hb'⟩
    refine ⟨tar g b,by simpa using (tar g).strictMono hab,?_⟩
    intro t ht
    have h := (tar g).monotone (hb' ((tar g).symm t) ((hc g d _).mp (by simpa using ht)))
    simpa using h

end Bounds

section Ends
variable [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A] [Nonempty D]
variable (act : Action G D) (tar : Action G A)
variable (ht : Transitive act) (hp : Primitive act) (hf : FinitePairs act) (hu : UniqueOrder act)
variable (e : D → A) (em : StrictMono e) (ed : DenseImage e) (he : Equivariant act tar e)
variable (C : D → Set A) (hc : FamilyEquivariant act tar C) (hne : ∀ d, ∃ x, x ∈ C d)

include ht hp hf hu em ed he hc hne

/-- A new type to the right of its distinguished point is coinitial at that
    point and cofinal at the upper end of the old gap. -/
theorem ends_right (hr : ∀ d x, x ∈ C d → e d < x) :
    (∀ d b, e d < b → ∃ x ∈ C d, x < b) ∧ (∀ d b, ∃ x ∈ C d, b < x) := by
  classical
  have lb (d : D) : ∃ b, ∀ x ∈ C d, b ≤ x := ⟨e d,fun x hx => (hr d x hx).le⟩
  let inf (d : D) := OpenCut.infPoints (C d) (hne d) (lb d)
  have ei := cut_eq_principal act tar ht hp hf hu e em ed he inf
    (inf_equivariant act tar C hc hne lb)
  constructor
  · intro d b hdb
    by_contra h
    obtain ⟨a,hda,hab⟩ := exists_between hdb
    have hm : a ∈ inf d := ⟨b,hab,fun x hx => le_of_not_gt (fun hxb => h ⟨x,hx,hxb⟩)⟩
    rw [ei d] at hm
    exact (not_lt_of_ge hda.le) hm
  · intro d b
    by_contra h
    have bd : ∃ u, ∀ x ∈ C d, x ≤ u := ⟨b,fun x hx => le_of_not_gt (fun hbx => h ⟨x,hx,hbx⟩)⟩
    have ub := bounded_above_all act tar C ht hc bd
    let sup (t : D) := OpenCut.supPoints (C t) (hne t) (ub t)
    have es := cut_eq_principal act tar ht hp hf hu e em ed he sup
      (sup_equivariant act tar C hc hne ub)
    obtain ⟨x,hx⟩ := hne d
    have hm : e d ∈ sup d := ⟨x,hx,hr d x hx⟩
    rw [es d] at hm
    exact lt_irrefl _ hm

/-- The left-hand version, using the same open-cut convention. -/
theorem ends_left (hl : ∀ d x, x ∈ C d → x < e d) :
    (∀ d b, b < e d → ∃ x ∈ C d, b < x) ∧ (∀ d b, ∃ x ∈ C d, x < b) := by
  classical
  have ub (d : D) : ∃ b, ∀ x ∈ C d, x ≤ b := ⟨e d,fun x hx => (hl d x hx).le⟩
  let sup (d : D) := OpenCut.supPoints (C d) (hne d) (ub d)
  have es := cut_eq_principal act tar ht hp hf hu e em ed he sup
    (sup_equivariant act tar C hc hne ub)
  constructor
  · intro d b hbd
    by_contra h
    have hm : b ∈ OpenCut.principal (e d) := hbd
    rw [← es d] at hm
    obtain ⟨x,hx,hbx⟩ := hm
    exact h ⟨x,hx,hbx⟩
  · intro d b
    by_contra h
    have bd : ∃ u, ∀ x ∈ C d, u ≤ x := ⟨b,fun x hx => le_of_not_gt (fun hxb => h ⟨x,hx,hxb⟩)⟩
    have lb := bounded_below_all act tar C ht hc bd
    let inf (t : D) := OpenCut.infPoints (C t) (hne t) (lb t)
    have ei := cut_eq_principal act tar ht hp hf hu e em ed he inf
      (inf_equivariant act tar C hc hne lb)
    obtain ⟨x,hx⟩ := hne d
    have hm : x ∈ OpenCut.principal (e d) := hl d x hx
    rw [← ei d] at hm
    obtain ⟨u,hxu,hu'⟩ := hm
    exact (not_lt_of_ge (hu' x hx)) hxu

end Ends

section Partition
variable {K : Type u}
variable (act : Action G A) (colour : A → K)
variable (hc : ∀ g x, colour (act g x) = colour x)

/-- The order action on one part of an invariant finite partition. -/
def fibreAction (k : K) : Action G {x : A // colour x = k} := fun g => {
  toFun := fun x => ⟨act g x.val,(hc g x.val).trans x.property⟩
  invFun := fun x => ⟨(act g).symm x.val,by
    have h := hc g ((act g).symm x.val)
    rw [(act g).apply_symm_apply] at h
    exact h.symm.trans x.property⟩
  left_inv := fun x => Subtype.ext ((act g).symm_apply_apply x.val)
  right_inv := fun x => Subtype.ext ((act g).apply_symm_apply x.val)
  map_rel_iff' := by
    intro x y
    change act g x.val ≤ act g y.val ↔ x.val ≤ y.val
    exact (act g).le_iff_le }

omit [LinearOrder D] in
/-- A nonempty open interval contains two distinct points of one colour. -/
theorem same_colour_inside [DenselyOrdered A] [Finite K] (colour : A → K) {a b : A} (hab : a < b) :
    ∃ x y, a < x ∧ x < b ∧ a < y ∧ y < b ∧ x ≠ y ∧ colour x = colour y := by
  classical
  let B := {x : A // a < x ∧ x < b}
  obtain ⟨x,hax,hxb⟩ := exists_between hab
  have step (z : B) : ∃ t : B, z.val < t.val := by
    obtain ⟨t,hzt,htb⟩ := exists_between z.property.2
    exact ⟨⟨t,z.property.1.trans hzt,htb⟩,hzt⟩
  let next (z : B) := Classical.choose (step z)
  let seq : Nat → B := Nat.rec ⟨x,hax,hxb⟩ (fun _ z => next z)
  have mono : StrictMono (fun n => (seq n).val) := strictMono_nat_of_lt_succ
    (fun n => Classical.choose_spec (step (seq n)))
  have hn : ¬ Function.Injective (fun n => colour (seq n).val) := by
    intro hi
    let : Finite Nat := Finite.of_injective _ hi
    exact not_finite Nat
  obtain ⟨i,j,he,hij⟩ := Function.not_injective_iff.mp hn
  exact ⟨(seq i).val,(seq j).val,(seq i).property.1,(seq i).property.2,
    (seq j).property.1,(seq j).property.2,fun h => hij (mono.injective h),he⟩

omit [LinearOrder D] in
include hc in
/-- Once every nonempty primitive part is coinitial and cofinal, every part
    is dense. An interval missing one part would give a nontrivial proper
    comparison equivalence on another part. -/
theorem dense_partition [DenselyOrdered A] [Finite K]
    (hp : ∀ k, Primitive (fibreAction act colour hc k))
    (hend : ∀ k, (∃ x, colour x = k) → ∀ z : A,
      (∃ x, colour x = k ∧ x < z) ∧ (∃ x, colour x = k ∧ z < x))
    {k : K} (hne : ∃ x, colour x = k) :
    ∀ a b, a < b → ∃ x, colour x = k ∧ a < x ∧ x < b := by
  classical
  intro a b hab
  by_contra hm
  obtain ⟨x,y,hax,hxb,hay,hyb,hne',hcol⟩ := same_colour_inside colour hab
  let q := colour x
  let E : Setoid {z : A // colour z = q} := {
    r := fun u v => ∀ c, colour c = k → (u.val < c ↔ v.val < c)
    iseqv := ⟨fun _ _ _ => Iff.rfl,fun h c hc' => (h c hc').symm,
      fun h h' c hc' => (h c hc').trans (h' c hc')⟩ }
  have hi : Invariant (fibreAction act colour hc q) E.r := by
    intro g u v
    change (∀ c, colour c = k → (act g u.val < c ↔ act g v.val < c)) ↔
      ∀ c, colour c = k → (u.val < c ↔ v.val < c)
    constructor
    · intro h c hck
      simpa only [(act g).strictMono.lt_iff_lt] using h (act g c) ((hc g c).trans hck)
    · intro h c hck
      have hck' : colour ((act g).symm c) = k := by
        rw [← hc g ((act g).symm c),(act g).apply_symm_apply,hck]
      have hh := h ((act g).symm c) hck'
      constructor
      · intro hu
        have hu' := (act g).symm.strictMono hu
        rw [(act g).symm_apply_apply] at hu'
        have hv := (act g).strictMono (hh.mp hu')
        simpa using hv
      · intro hv
        have hv' := (act g).symm.strictMono hv
        rw [(act g).symm_apply_apply] at hv'
        have hu := (act g).strictMono (hh.mpr hv')
        simpa using hu
  let x' : {z : A // colour z = q} := ⟨x,rfl⟩
  let y' : {z : A // colour z = q} := ⟨y,hcol.symm⟩
  have he : E.r x' y' := by
    intro c hck
    change x < c ↔ y < c
    constructor
    · intro h
      by_contra hn
      exact hm ⟨c,hck,hax.trans h,lt_of_le_of_lt (le_of_not_gt hn) hyb⟩
    · intro h
      by_contra hn
      exact hm ⟨c,hck,hay.trans h,lt_of_le_of_lt (le_of_not_gt hn) hxb⟩
  have hu := hp q E hi ⟨x',y',he,fun h => hne' (congrArg Subtype.val h)⟩
  obtain ⟨c,hck⟩ := hne
  obtain ⟨⟨z,hz,hzc⟩,w,hw,hcw⟩ := hend q ⟨x,rfl⟩ c
  have h := hu ⟨z,hz⟩ ⟨w,hw⟩ c hck
  exact (not_lt_of_ge hcw.le) (h.mp hzc)

end Partition
end NspFormalization.DenseGapCuts
