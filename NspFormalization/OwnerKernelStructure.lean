import NspFormalization.OwnerSiteCoarsening

namespace NspFormalization.OwnerKernelStructure
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction
open OwnerSiteCoarsening SiteCoarseningWitness
universe v u
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
variable [∀ s t, Finite (A.Colour s t)]
local notation "P" => Point A ht hf
local notation "W" => OwnerSiteCoarsening.action ht hf

theorem alg_ancestor (H : SubgroupData (Relabelling A)) {x y : P}
    (hxy : x ≤ y) (hx : Alg (W) H x) : Alg (W) H y := by
  obtain ⟨reps,hr⟩ := ((W).finite_orbit_iff_index H x).mp hx
  apply ((W).finite_orbit_iff_index H y).mpr
  refine ⟨reps,?_⟩
  intro g hg
  obtain ⟨a,ha,he⟩ := hr g hg
  exact ⟨a,ha,fixed_of_le ht hf hxy (a⁻¹*g) he⟩

variable {Z : Type u} (T : Action (Relabelling A) Z)
variable (htrans : Hom.Transitive T) (D : Geometry T (OwnerSiteCoarsening.action ht hf))
variable (K : Setoid Z) (hK : Invariant T K) (s : Z)
local notation "Al" => Alg (W) (classStab T K hK s)

structure Bounds (c : P) (B : Fin 2 → Hom T (OwnerSiteCoarsening.action ht hf)) : Prop where
  common : ∀ i, D.slot i s ≤ c
  least_common : ∀ x, D.slot 0 s ≤ x → D.slot 1 s ≤ x → c ≤ x
  below : ∀ i, D.slot i s ≤ B i s ∧ B i s ≤ c
  eligible : ∀ i, Al (B i s) ∨ B i s = c
  least_alg : ∀ i x, D.slot i s ≤ x → Al x → B i s ≤ x
  ker : ∀ x y, B 0 x = B 0 y → B 1 x = B 1 y → K.r x y

variable {c : Point A ht hf} {B : Fin 2 → Hom T (OwnerSiteCoarsening.action ht hf)}

include htrans in
theorem redundant (h : Bounds ht hf T D K hK s c B) (i j : Fin 2) (hij : i ≠ j)
    (he : B i s = c) : ∀ x y, B j x = B j y → K.r x y := by
  have hji : B j s ≤ B i s := he ▸ (h.below j).2
  intro x y heq
  have heq' := kernel_mono ht hf T htrans s (B j) (B i) hji x y heq
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · have hj : j = 1 := by omega
    subst j
    exact h.ker x y heq' heq
  · have hj : j = 0 := by omega
    subst j
    exact h.ker x y heq heq'

theorem bounds_incomparable (h : Bounds ht hf T D K hK s c B)
    (hn : ∀ i, B i s ≠ c) (i j : Fin 2) (hij : i ≠ j) : ¬ B i s ≤ B j s := by
  intro he
  have hci : c ≤ B j s := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · have hj : j = 1 := by omega
      subst j
      exact h.least_common _ ((h.below 0).1.trans he) (h.below 1).1
    · have hj : j = 0 := by omega
      subst j
      exact h.least_common _ (h.below 0).1 ((h.below 1).1.trans he)
  exact hn j (le_antisymm (h.below j).2 hci)

theorem bounds_alg (h : Bounds ht hf T D K hK s c B)
    (hn : ∀ i, B i s ≠ c) (i : Fin 2) : Al (B i s) :=
  (h.eligible i).resolve_right (hn i)

theorem alg_iff_bounds (h : Bounds ht hf T D K hK s c B)
    (hn : ∀ i, B i s ≠ c) (x : P) : Al x ↔ ∃ i, B i s ≤ x := by
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := alg_upper T (W) D K hK s x hx
    exact ⟨i,h.least_alg i x hi hx⟩
  · rintro ⟨i,hi⟩
    exact alg_ancestor ht hf _ hi (bounds_alg ht hf T D K hK s h hn i)

theorem permutes_bounds (h : Bounds ht hf T D K hK s c B)
    (hn : ∀ i, B i s ≠ c) (g : Relabelling A) (hg : (classStab T K hK s).mem g)
    (i : Fin 2) : ∃ j, (W).act g (B i s) = B j s := by
  have hai : Al ((W).act g (B i s)) :=
    (alg_move (W) _ hg _).mpr (bounds_alg ht hf T D K hK s h hn i)
  obtain ⟨j,hj⟩ := (alg_iff_bounds ht hf T D K hK s h hn _).mp hai
  have hji : (W).act g⁻¹ (B j s) ≤ B i s := by
    have he := (order_move ht hf g⁻¹ _ _).mpr hj
    rwa [(W).inv_act] at he
  have haj : Al ((W).act g⁻¹ (B j s)) :=
    (alg_move (W) _ ((classStab T K hK s).inv_mem hg) _).mpr
      (bounds_alg ht hf T D K hK s h hn j)
  obtain ⟨k,hk⟩ := (alg_iff_bounds ht hf T D K hK s h hn _).mp haj
  have hki : k = i := by
    by_contra he
    exact bounds_incomparable ht hf T D K hK s h hn k i he (hk.trans hji)
  subst k
  have e := le_antisymm hji hk
  exact ⟨j,by simpa only [(W).act_inv] using (congrArg ((W).act g) e).symm⟩

include htrans hK in
theorem related_support (h : Bounds ht hf T D K hK s c B)
    (hn : ∀ i, B i s ≠ c) {x y : Z} (hxy : K.r x y) :
    Set.range (fun i => B i x) = Set.range (fun i => B i y) := by
  have base (z : Z) (hz : K.r z s) : Set.range (fun i => B i z) = Set.range (fun i => B i s) := by
    obtain ⟨g,rfl⟩ := htrans s z
    have hg : (classStab T K hK s).mem g := hz
    apply Set.Subset.antisymm
    · rintro _ ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := permutes_bounds ht hf T D K hK s h hn g hg i
      exact ⟨j,by change B j s = B i (T.act g s); rw [(B i).equivariant,hj]⟩
    · rintro _ ⟨j,rfl⟩
      obtain ⟨i,hi⟩ := permutes_bounds ht hf T D K hK s h hn g⁻¹ ((classStab T K hK s).inv_mem hg) j
      exact ⟨i,by change B i (T.act g s) = B j s; rw [(B i).equivariant,← hi,(W).act_inv]⟩
  obtain ⟨a,ha⟩ := htrans s x
  let z := T.act a⁻¹ y
  have hz : K.r z s := by
    have h := hK a⁻¹ y x (K.iseqv.symm hxy)
    rw [← ha,T.inv_act] at h
    exact h
  have hbase := base z hz
  have hx (i : Fin 2) : B i x = (W).act a (B i s) := by rw [← ha,(B i).equivariant]
  have hy (i : Fin 2) : B i y = (W).act a (B i z) := by
    rw [show y = T.act a z from (T.act_inv a y).symm,(B i).equivariant]
  apply Set.Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    have he : B i s ∈ Set.range (fun i => B i z) := hbase.symm ▸ (Set.mem_range_self i)
    obtain ⟨j,hj⟩ := he
    exact ⟨j,by change B j y = B i x; change B j z = B i s at hj; rw [hx,hy,hj]⟩
  · rintro _ ⟨i,rfl⟩
    have he : B i z ∈ Set.range (fun i => B i s) := hbase ▸ (Set.mem_range_self i)
    obtain ⟨j,hj⟩ := he
    exact ⟨j,by change B j x = B i y; change B j s = B i z at hj; rw [hx,hy,hj]⟩

end
end NspFormalization.OwnerKernelStructure

namespace NspFormalization.OwnerKernelStructure
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction
open OwnerSiteCoarsening SiteCoarseningWitness
universe v u
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
variable [∀ s t, Finite (A.Colour s t)]
local notation "P" => Point A ht hf
local notation "W" => OwnerSiteCoarsening.action ht hf
variable {Z : Type u} (T : Action (Relabelling A) Z)
variable (htrans : Hom.Transitive T) (K : Setoid Z) (hK : Invariant T K) (s : Z)

include htrans hK s in
/-- A single actual coordinate kernel gives a cut classification of the
    remaining equivalence, with the universal case retained as root. -/
theorem single_kernel (B : Hom T (OwnerSiteCoarsening.action ht hf))
    (ker : ∀ x y, B x = B y → K.r x y) :
    ∃ d : Hom T (W), ∀ x y, K.r x y ↔ d x = d y := by
  cases hB : B s with
  | root =>
    let d : Hom T (W) := ⟨fun _ => Point.root,fun _ _ => rfl⟩
    have he : B = d := Hom.ext_at htrans s hB
    refine ⟨d,?_⟩
    intro x y
    exact ⟨fun _ => rfl,fun _ => ker x y (by simp [he,d])⟩
  | value v =>
    let c := OwnerSupportStabilizers.index v
    let : Infinite c.Point := v.1.property
    let e : Hom c.action (W) := ⟨fun x => Point.value ⟨v.1,x⟩,fun _ _ => rfl⟩
    have ei : Function.Injective e := by
      intro x y h
      exact eq_of_heq (Sigma.mk.inj_iff.mp (Point.value.inj h)).2
    have fixed : Hom.Fixed T c.action s v.2 := by
      intro a ha
      have he := B.fixed s a ha
      rw [hB] at he
      exact ei he
    let p : Hom T c.action := Hom.ofFixed htrans s v.2 fixed
    have hp : p s = v.2 := Hom.ofFixed_apply htrans s v.2 fixed
    have ep : e.comp p = B := Hom.ext_at htrans s (by rw [Hom.comp_apply,hp,hB])
    have onto : Function.Surjective p := p.surjective (c.transitive ht) s
    have pker (x y : Z) (h : p x = p y) : K.r x y := by
      apply ker x y
      rw [← ep,Hom.comp_apply,Hom.comp_apply,h]
    let L := descendSetoid K p onto
    have inv : Invariant c.action L := descend_invariant T K hK c.action p onto pker
    let F : Setoid (X c.sort) := ⟨fun x y => L.r (Quotient.mk c.cut x) (Quotient.mk c.cut y),
      ⟨fun _ => L.iseqv.refl _,L.iseqv.symm,L.iseqv.trans⟩⟩
    have hF : ColourInvariant (A.colour c.sort c.sort) F := by
      intro x y z w hc
      obtain ⟨a,_,ha⟩ := ht c.sort c.sort (x,y) (z,w) hc
      have hx : c.action.act a (Quotient.mk c.cut x) = Quotient.mk c.cut z :=
        congrArg (Quotient.mk c.cut) (congrArg Prod.fst ha)
      have hy : c.action.act a (Quotient.mk c.cut y) = Quotient.mk c.cut w :=
        congrArg (Quotient.mk c.cut) (congrArg Prod.snd ha)
      change L.r (Quotient.mk c.cut x) (Quotient.mk c.cut y) ↔ L.r (Quotient.mk c.cut z) (Quotient.mk c.cut w)
      constructor
      · intro h
        rw [← hx,← hy]
        exact inv a _ _ h
      · intro h
        rw [← hx,← hy] at h
        simpa only [c.action.inv_act] using inv a⁻¹ _ _ h
    have hEF : Refines c.cut F := by
      intro x y h
      change L.r (Quotient.mk c.cut x) (Quotient.mk c.cut y)
      rw [Quotient.sound h]
    obtain ⟨r,_,hker⟩ := cut_readout ht hf c F hF hEF
    have compare (q q' : c.Point) : L.r q q' ↔
        TopCuts.project c.invariant hF hEF q = TopCuts.project c.invariant hF hEF q' := by
      obtain ⟨a,rfl⟩ := Quotient.mk_surjective q
      obtain ⟨b,rfl⟩ := Quotient.mk_surjective q'
      change F.r a b ↔ Quotient.mk F a = Quotient.mk F b
      exact ⟨Quotient.sound,Quotient.exact⟩
    refine ⟨r.comp p,?_⟩
    intro x y
    exact (descend_iff K p onto pker x y).symm.trans
      ((compare (p x) (p y)).trans (hker (p x) (p y)).symm)
end
end NspFormalization.OwnerKernelStructure

namespace NspFormalization.OwnerKernelStructure
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction
open OwnerSiteCoarsening SiteCoarseningWitness
universe v u
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
variable [∀ s t, Finite (A.Colour s t)]
local notation "P" => Point A ht hf
local notation "W" => OwnerSiteCoarsening.action ht hf
variable {Z : Type u} (T : Action (Relabelling A) Z)
variable (htrans : Hom.Transitive T) (D : Geometry T (OwnerSiteCoarsening.action ht hf))
variable (K : Setoid Z) (hK : Invariant T K) (s : Z)
variable {c : Point A ht hf} {B : Fin 2 → Hom T (OwnerSiteCoarsening.action ht hf)}

include htrans in
theorem support_injective (h : Bounds ht hf T D K hK s c B)
    (hn : ∀ i, B i s ≠ c) (x : Z) : Function.Injective (fun i => B i x) := by
  obtain ⟨a,rfl⟩ := htrans s x
  intro i j he
  by_contra hij
  change B i (T.act a s) = B j (T.act a s) at he
  rw [(B i).equivariant,(B j).equivariant] at he
  exact bounds_incomparable ht hf T D K hK s h hn i j hij (le_of_eq ((W).act_injective a he))

include htrans in
theorem support_nonroot (h : Bounds ht hf T D K hK s c B)
    (hn : ∀ i, B i s ≠ c) (x : Z) (i : Fin 2) : B i x ≠ Point.root := by
  obtain ⟨a,rfl⟩ := htrans s x
  intro he
  have er : B i s = Point.root := by
    rw [(B i).equivariant] at he
    apply (W).act_injective a
    exact he
  have hc : c = Point.root := by
    have hb := (h.below i).2
    rw [er] at hb
    exact le_antisymm (show c ≤ Point.root from trivial) hb
  exact hn i (er.trans hc.symm)

include htrans hK in
/-- After the two actual coarsenings, either one cut suffices or the
    two distinct support entries are determined as an unordered set. -/
theorem structural_dichotomy
    (first : SliceClassification ht hf T K (D.slot 1) (D.slot 0))
    (second : ∀ B : Hom T (W), (∀ x, D.slot 0 x ≤ B x) →
      (∀ x y, B x = B y → D.slot 1 x = D.slot 1 y → K.r x y) →
      SliceClassification ht hf T K B (D.slot 1)) :
    (∃ d : Hom T (W), ∀ x y, K.r x y ↔ d x = d y) ∨
    (∃ c : P, ∃ B : Fin 2 → Hom T (W), Bounds ht hf T D K hK s c B ∧
      (∀ i, B i s ≠ c) ∧ (∀ x, Function.Injective (fun i => B i x)) ∧
      (∀ x i, B i x ≠ Point.root) ∧
      (∀ x y, K.r x y → Set.range (fun i => B i x) = Set.range (fun i => B i y))) := by
  obtain ⟨c,B,hcommon,hleast,hb,hker⟩ := two_coarsenings ht hf T htrans K hK D s first second
  have h : Bounds ht hf T D K hK s c B :=
    ⟨hcommon,hleast,fun i => ⟨(hb i).1,(hb i).2.1⟩,fun i => (hb i).2.2.1,
      fun i x hx ha => (hb i).2.2.2 x hx ha,hker⟩
  by_cases hn : ∀ i, B i s ≠ c
  · exact Or.inr ⟨c,B,h,hn,support_injective ht hf T htrans D K hK s h hn,
      support_nonroot ht hf T htrans D K hK s h hn,
      fun x y hxy => related_support ht hf T htrans D K hK s h hn hxy⟩
  · push Not at hn
    obtain ⟨i,hi⟩ := hn
    let j : Fin 2 := if i = 0 then 1 else 0
    have hij : i ≠ j := by
      by_cases he : i = 0
      · simp [j,he]
      · simp [j,he]
    exact Or.inl (single_kernel ht hf T htrans K hK s (B j)
      (redundant ht hf T htrans D K hK s h i j hij hi))
end
end NspFormalization.OwnerKernelStructure
