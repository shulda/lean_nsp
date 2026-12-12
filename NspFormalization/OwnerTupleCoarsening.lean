import NspFormalization.OwnerKernelStructure

namespace NspFormalization.OwnerTupleCoarsening
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction
open OwnerSiteCoarsening SiteCoarseningWitness Cslib.Complexity
universe v u
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
variable [Finite S] [∀ s t, Finite (A.Colour s t)]
local notation "P" => Point A ht hf
local notation "W" => OwnerSiteCoarsening.action ht hf

/-- The immediate parent in the finite actual ancestor chain. -/
theorem parent_exists (x : P) (h : x ≠ Point.root) :
    ∃ p, x < p ∧ ∀ q, x < q → p ≤ q := by
  let : Finite {q : P // x ≤ q} := finite_upper ht hf x
  have fin : Finite {q : P // x < q} :=
    Finite.of_injective (fun q => (⟨q.val,q.property.le⟩ : {q : P // x ≤ q}))
      (fun a b e => Subtype.ext (congrArg (fun z : {q : P // x ≤ q} => z.val) e))
  exact finite_least (x < ·) fin ⟨Point.root,lt_of_le_of_ne (by cases x <;> trivial) h⟩
    (fun _ _ hp hq => upper_chain ht hf hp.le hq.le)

def height (x : P) : Nat := Nat.card {q : P // x ≤ q}

theorem height_lt {x y : P} (h : x < y) : height ht hf y < height ht hf x := by
  classical
  let : Finite {q : P // x ≤ q} := finite_upper ht hf x
  let : Finite {q : P // y ≤ q} := finite_upper ht hf y
  let : Fintype {q : P // x ≤ q} := Fintype.ofFinite _
  let : Fintype {q : P // y ≤ q} := Fintype.ofFinite _
  let f (z : {q : P // y ≤ q}) : {q : P // x ≤ q} := ⟨z.val,h.le.trans z.property⟩
  have hi : Function.Injective f := fun a b he => Subtype.ext (congrArg (fun z : {q : P // x ≤ q} => z.val) he)
  have hn : ¬ Function.Surjective f := by
    intro hs
    obtain ⟨a,ha⟩ := hs ⟨x,le_rfl⟩
    have eq : a.val = x := congrArg (fun z : {q : P // x ≤ q} => z.val) ha
    exact h.not_ge (by simpa only [eq] using a.property)
  simpa only [height,Nat.card_eq_fintype_card] using Fintype.card_lt_of_injective_not_surjective f hi hn

variable {Z : Type u} (T : Action (Relabelling A) Z)
variable (htrans : Hom.Transitive T) (K : Setoid Z) (hK : SiteCoarseningWitness.Invariant T K) (s : Z)
variable {k : Nat} (slot : Fin k → Hom T (OwnerSiteCoarsening.action ht hf))
local notation "H" => classStab T K hK s
local notation "Al" => Alg (W) H
local notation "Readouts" => Fin k → Hom T (W)

/-- A family whose simultaneous equality refines the given equivalence. -/
def RefinesKernel (B : Readouts) : Prop := ∀ x y, (∀ i, B i x = B i y) → K.r x y

/-- The varying readout has a cut classification over the remaining fixed readouts. -/
def SliceCuts (B : Readouts) (i : Fin k) : Prop :=
  ∀ t : Z, ∃ d : Hom T (W), B i t ≤ d t ∧
    ∀ x y, (∀ j, j ≠ i → B j x = B j t) → (∀ j, j ≠ i → B j y = B j t) →
      (K.r x y ↔ d x = d y)

/-- Algebraicity of one forest value over a finite list of forest values is unary. -/
def Unary : Prop := ∀ (L : List P), L ≠ [] → ∀ y : P,
  Finite ((W).Orbit ((W).fixing (· ∈ L)) y) → ∃ x ∈ L, x ≤ y

theorem unary_native [DecidableEq S] [∀ t, Countable (X t)]
    (hn : ∀ F : S → Type v, TriangleNormal A F) (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)) :
    Unary ht hf :=
  unary ht hf hn hh hno

omit [Finite S] [∀ s t, Finite (A.Colour s t)] in
theorem root_alg : Al Point.root := by
  let O := (W).Orbit H (Point.root : P)
  have : Subsingleton O := ⟨fun x y => Subtype.ext (by
    obtain ⟨g,_,hg⟩ := x.property
    obtain ⟨a,_,ha⟩ := y.property
    exact hg.symm.trans ha)⟩
  exact (show Finite O from Finite.of_subsingleton)

omit [Finite S] [∀ s t, Finite (A.Colour s t)] in
theorem fixed_by_original (joint : ∀ x y, (∀ i, slot i x = slot i y) → x = y)
    (g : Relabelling A) (h : ∀ i, (W).act g (slot i s) = slot i s) :
    T.act g s = s :=
  joint _ _ (fun i => ((slot i).equivariant g s).trans (h i))

omit [Finite S] in
theorem alg_from_slots (hu : Unary ht hf) (joint : ∀ x y, (∀ i, slot i x = slot i y) → x = y)
    (y : P) (hy : Al y) :
    y = Point.root ∨ ∃ i, slot i s ≤ y := by
  let L : List P := Point.root :: List.ofFn (fun i => slot i s)
  let F := (W).fixing (· ∈ L)
  have hs (g : Relabelling A) (hg : F.mem g) : (H).mem g := by
    have h := fixed_by_original ht hf T s slot joint g (fun i => hg _ (by simp [L]))
    exact pointStab_le T K hK s g h
  let f (z : (W).Orbit F y) : (W).Orbit H y := ⟨z.val,by
    obtain ⟨g,hg,hz⟩ := z.property
    exact ⟨g,hs g hg,hz⟩⟩
  have fin := @Finite.of_injective _ _ hy f (fun a b he => Subtype.ext (congrArg (fun z : (W).Orbit H y => z.val) he))
  obtain ⟨x,hx,hxy⟩ := hu L (by simp [L]) y fin
  rcases List.mem_cons.mp hx with rfl | hx
  · left
    cases y with
    | root => rfl
    | value y => exact False.elim hxy
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact Or.inr ⟨i,hxy⟩

theorem upper_finite : Finite {y : P // ∃ i, slot i s ≤ y} := by
  let : ∀ i : Fin k, Finite {y : P // slot i s ≤ y} := fun i => finite_upper ht hf (slot i s)
  let f (z : Sigma fun i : Fin k => {y : P // slot i s ≤ y}) : {y : P // ∃ i, slot i s ≤ y} :=
    ⟨z.2.val,z.1,z.2.property⟩
  apply Finite.of_surjective f
  intro x
  obtain ⟨i,hi⟩ := x.property
  exact ⟨⟨i,x.val,hi⟩,Subtype.ext rfl⟩

private theorem fresh (v : P) (h : ¬ Al v) :
    ∃ a : Relabelling A, (H).mem a ∧ ∀ i, ¬ slot i s ≤ (W).act a v := by
  by_contra! hbad
  let : Finite {y : P // ∃ i, slot i s ≤ y} := upper_finite ht hf T s slot
  let f (z : (W).Orbit H v) : {y : P // ∃ i, slot i s ≤ y} :=
    ⟨z.val,by obtain ⟨a,ha,hz⟩ := z.property; simpa only [hz] using hbad a ha⟩
  exact h (Finite.of_injective f (fun a b he => Subtype.ext (congrArg (fun z : {y : P // ∃ i, slot i s ≤ y} => z.val) he)))

omit [Finite S] in
include htrans in
private theorem replace_kernel (B : Readouts) (i : Fin k) (p : P) (parent : B i s ≤ p)
    (ker : RefinesKernel ht hf T K B) (same : ∃ j, j ≠ i ∧ B j s = B i s) :
    let d := Hom.ofFixed htrans s p (fun g hg => fixed_of_le ht hf parent g ((B i).fixed s g hg))
    RefinesKernel ht hf T K (Function.update B i d) := by
  dsimp only
  intro x y he
  obtain ⟨j,hji,hj⟩ := same
  have hb : B j = B i := Hom.ext_at htrans s hj
  apply ker
  intro l
  by_cases h : l = i
  · subst l
    rw [← hb]
    simpa only [Function.update_of_ne hji] using he j
  · simpa only [Function.update_of_ne h] using he l

include htrans in
private theorem coarsen_kernel (hu : Unary ht hf) (joint : ∀ x y, (∀ i, slot i x = slot i y) → x = y)
    (B : Readouts) (i : Fin k) (p : P) (lt : B i s < p)
    (parent : ∀ q, B i s < q → p ≤ q) (hni : ¬ Al (B i s))
    (noLower : ∀ j, j ≠ i → ¬ B j s ≤ B i s)
    (slice : SliceCuts ht hf T K B i) :
    let d := Hom.ofFixed htrans s p (fun g hg => fixed_of_le ht hf lt.le g ((B i).fixed s g hg))
    RefinesKernel ht hf T K (Function.update B i d) := by
  dsimp only
  classical
  let D := Hom.ofFixed htrans s p (fun g hg => fixed_of_le ht hf lt.le g ((B i).fixed s g hg))
  have hD : D s = p := Hom.ofFixed_apply htrans _ _ _
  obtain ⟨a,ha,hnot⟩ := fresh ht hf T K hK s slot (B i s) hni
  let t := T.act a s
  let v := B i t
  have hv : v = (W).act a (B i s) := (B i).equivariant a s
  let p' := (W).act a p
  let others := (Finset.univ.erase i).toList.map (fun j => B j t)
  let base := List.ofFn (fun j => slot j s)
  let L := p' :: (others ++ base)
  have hnone (x : P) (hx : x ∈ L) : ¬ x ≤ v := by
    rw [hv]
    rcases List.mem_cons.mp hx with rfl | hx
    · intro he
      exact lt.not_ge ((order_move ht hf a _ _).mp he)
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
        have hji := (Finset.mem_erase.mp (Finset.mem_toList.mp hj)).1
        rw [show B j t = (W).act a (B j s) from (B j).equivariant a s]
        exact fun h => noLower j hji ((order_move ht hf a _ _).mp h)
      · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
        exact hnot j
  let F := (W).fixing (· ∈ L)
  have move : ∃ g : Relabelling A, F.mem g ∧ (W).act g v ≠ v := by
    by_contra! h
    let O := (W).Orbit F v
    have : Subsingleton O := ⟨fun x y => Subtype.ext (by
      obtain ⟨g,hg,hx⟩ := x.property
      obtain ⟨b,hb,hy⟩ := y.property
      exact hx.symm.trans ((h g hg).trans ((h b hb).symm.trans hy)))⟩
    obtain ⟨x,hx,hv⟩ := hu L (by simp [L]) v (show Finite O from Finite.of_subsingleton)
    exact hnone x hx hv
  obtain ⟨g,hg,hm⟩ := move
  have hgs : T.act g s = s :=
    fixed_by_original ht hf T s slot joint g (fun j => hg _ (by simp [L,base]))
  have hfixed (j : Fin k) (hj : j ≠ i) : B j (T.act g t) = B j t := by
    rw [(B j).equivariant]
    exact hg _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨j,Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩),rfl⟩)))
  have ht_rel : K.r t s := ha
  have hrel : K.r t (T.act g t) := by
    have he := hK g t s ht_rel
    rw [hgs] at he
    exact K.iseqv.trans ht_rel (K.iseqv.symm he)
  obtain ⟨d,hd,hcut⟩ := slice t
  have he : d t = d (T.act g t) := (hcut t _ (fun _ _ => rfl) hfixed).mp hrel
  have hne : B i t ≠ d t := by
    intro eq
    apply hm
    rw [show v = d t from eq,← d.equivariant]
    exact he.symm
  have hlt : B i s < d s := by
    have hh := lt_of_le_of_ne hd hne
    rw [show B i t = (W).act a (B i s) from (B i).equivariant a s,
      show d t = (W).act a (d s) from d.equivariant a s] at hh
    exact lt_of_le_of_ne ((order_move ht hf _ _ _).mp hh.le)
      (fun h => hh.ne (congrArg ((W).act a) h))
  have hbd : p ≤ d s := parent _ hlt
  have hkernel (x y : Z) (hn : ∀ j, j ≠ i → B j x = B j y) (hdxy : D x = D y) : K.r x y := by
    obtain ⟨b,hb⟩ := htrans x t
    have hx (j : Fin k) (_ : j ≠ i) : B j (T.act b x) = B j t := congrArg (B j) hb
    have hy (j : Fin k) (hj : j ≠ i) : B j (T.act b y) = B j t := by
      rw [(B j).equivariant,← hn j hj,← (B j).equivariant,hb]
    have hnew : D (T.act b x) = D (T.act b y) := by rw [D.equivariant,D.equivariant,hdxy]
    have hold := kernel_mono ht hf T htrans s D d (by rwa [hD]) _ _ hnew
    have hey := (hcut _ _ hx hy).mpr hold
    simpa only [T.inv_act] using hK b⁻¹ _ _ hey
  intro x y he
  exact hkernel x y (fun j hj => by simpa only [Function.update_of_ne hj] using he j)
    (by simpa only [Function.update_self] using he i)

include htrans in
/-- Coarsen finitely many readouts until every remaining value is algebraic
    over the class stabilizer. The original equivalence is used throughout. -/
theorem algebraic_readouts (hu : Unary ht hf) (joint : ∀ x y, (∀ i, slot i x = slot i y) → x = y)
    (classify : ∀ B : Readouts, (∀ i, slot i s ≤ B i s) → RefinesKernel ht hf T K B →
      ∀ i, SliceCuts ht hf T K B i) :
    ∃ B : Readouts, (∀ i, slot i s ≤ B i s ∧ Al (B i s)) ∧ RefinesKernel ht hf T K B := by
  classical
  let measure (B : Readouts) := ∑ i, height ht hf (B i s)
  let Good (B : Readouts) := (∀ i, slot i s ≤ B i s) ∧ RefinesKernel ht hf T K B
  have start : Good slot := by
    refine ⟨fun _ => le_rfl,?_⟩
    intro x y he
    rw [joint x y he]
  let Q (n : Nat) := ∃ B, Good B ∧ measure B = n
  have hQ : ∃ n, Q n := ⟨measure slot,slot,start,rfl⟩
  obtain ⟨B,hB,hmeasure⟩ := Nat.find_spec hQ
  refine ⟨B,fun i => ⟨hB.1 i,?_⟩,hB.2⟩
  by_contra hsome
  let N := Finset.univ.filter (fun j : Fin k => ¬ Al (B j s))
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image N (fun j => height ht hf (B j s)) ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hsome⟩⟩
  have hnj := (Finset.mem_filter.mp hj).2
  obtain ⟨p,hp,hparent⟩ := parent_exists ht hf (B j s)
    (fun h => hnj (by rw [h]; exact root_alg ht hf T K hK s))
  let D := Hom.ofFixed htrans s p (fun a ha => fixed_of_le ht hf hp.le a ((B j).fixed s a ha))
  have hDs : D s = p := Hom.ofFixed_apply htrans _ _ _
  let C := Function.update B j D
  have hCj : C j s = p := by simp [C,hDs]
  have hCorig (i : Fin k) (he : i ≠ j) : C i = B i := Function.update_of_ne he _ _
  have ker : RefinesKernel ht hf T K C := by
    by_cases duplicate : ∃ i, i ≠ j ∧ B i s = B j s
    · exact replace_kernel ht hf T htrans K s B j p hp.le hB.2 duplicate
    · have hnot (i : Fin k) (he : i ≠ j) : ¬ B i s ≤ B j s := by
        intro hle
        have hne : B i s ≠ B j s := fun h => duplicate ⟨i,he,h⟩
        have hni : ¬ Al (B i s) := fun h => hnj (OwnerKernelStructure.alg_ancestor ht hf _ hle h)
        have hi : i ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hni⟩
        exact (not_lt_of_ge (hmax _ hi)) (height_lt ht hf (lt_of_le_of_ne hle hne))
      exact coarsen_kernel ht hf T htrans K hK s slot hu joint B j p hp hparent hnj hnot
        (classify B hB.1 hB.2 j)
  have base (i : Fin k) : slot i s ≤ C i s := by
    by_cases he : i = j
    · subst i
      rw [hCj]
      exact (hB.1 _).trans hp.le
    · rw [hCorig i he]
      exact hB.1 i
  have less : measure C < measure B := by
    apply Finset.sum_lt_sum
    · intro i _
      by_cases he : i = j
      · subst i
        rw [hCj]
        exact (height_lt ht hf hp).le
      · rw [hCorig i he]
    · refine ⟨j,Finset.mem_univ _,?_⟩
      rw [hCj]
      exact height_lt ht hf hp
  exact (not_lt_of_ge (Nat.find_min' hQ (show Q (measure C) from ⟨C,⟨base,ker⟩,rfl⟩)))
    (hmeasure ▸ less)

end
end NspFormalization.OwnerTupleCoarsening
