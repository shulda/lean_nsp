import NspFormalization.OwnerOrderedKernel

namespace NspFormalization.OwnerBoundedCoarsening
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction
open OwnerSupportStabilizers CanonicalCutOperations OwnerSiteCoarsening SiteCoarseningWitness
open OwnerKernelStructure OwnerOrderedCancellation
universe v u
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
variable [∀ s t, Finite (A.Colour s t)]
local notation "P" => Point A ht hf
local notation "W" => OwnerSiteCoarsening.action ht hf
variable {Z : Type u} (T : Action (Relabelling A) Z)
variable (htrans : Hom.Transitive T) (D : Geometry T (OwnerSiteCoarsening.action ht hf))
variable (K : Setoid Z) (hK : Invariant T K) (s : Z)

/-- The extra slice is only needed over a nontrivial coarsening strictly
    below the given parent. The two original slices are separate. -/
def LowerSlices (p : P) : Prop :=
  SliceClassification ht hf T K (D.slot 1) (D.slot 0) ∧
  SliceClassification ht hf T K (D.slot 0) (D.slot 1) ∧
  ∀ B : Hom T (W), D.slot 0 s < B s → B s < p →
    (∀ x y, B x = B y → D.slot 1 x = D.slot 1 y → K.r x y) →
    SliceClassification ht hf T K B (D.slot 1)

include htrans in
/-- Stop after a single coarsening whenever one bound is the common
    ancestor. Otherwise the remaining parameter is strictly below the
    parent. Unchanged slots require no additional rooted classification. -/
theorem bounded_bounds (p : P) (hp : ∀ i, D.slot i s ≤ p)
    (slices : LowerSlices ht hf T D K s p) :
    (∃ i : Fin 2, ∃ d : Hom T (W),
      (∀ x y, D.slot i x = D.slot i y → K.r x y) ∧
      ∀ x y, K.r x y ↔ d x = d y) ∨
    (∃ c : P, ∃ B : Fin 2 → Hom T (W),
      Bounds ht hf T D K hK s c B ∧ (∀ i, B i s ≠ c) ∧
      ∀ i, B i s < p) := by
  obtain ⟨c,hc0,hc1,hc⟩ := common_ancestor ht hf T D s 0 1
  have hcp : c ≤ p := hc p (hp 0) (hp 1)
  have hci (i : Fin 2) : D.slot i s ≤ c := by
    rcases fin2_cases i with rfl | rfl
    · exact hc0
    · exact hc1
  let b (i : Fin 2) : P := Classical.choose (choose_bound T (W) D K hK s i c (hci i))
  have hb (i : Fin 2) := Classical.choose_spec (choose_bound T (W) D K hK s i c (hci i))
  let B (i : Fin 2) := readout ht hf T htrans D s i (b i) (hb i).1
  have base (i : Fin 2) : B i s = b i := readout_base ht hf T htrans D s i _ _
  have unchanged (i : Fin 2) (he : b i = D.slot i s) : B i = D.slot i :=
    Hom.ext_at htrans s ((base i).trans he)
  have ker0 : ∀ x y, B 0 x = B 0 y → D.slot 1 x = D.slot 1 y → K.r x y := by
    intro x y hB hslot
    by_cases he : b 0 = D.slot 0 s
    · rw [unchanged 0 he] at hB
      have e : x = y := D.jointly_injective x y (fun i => by
        rcases fin2_cases i with rfl | rfl
        · exact hB
        · exact hslot)
      subst y
      exact K.iseqv.refl x
    · exact coarsen ht hf T htrans D K hK s 0 1 c (b 0) hc1 (hb 0).1 (hb 0).2.1
        hc (hb 0).2.2.1 (fun z hz ha => (hb 0).2.2.2 z hz (Or.inl ha))
        (D.slot 1) le_rfl slices.1 x y hslot hB
  by_cases h0 : b 0 = c
  · have hle : D.slot 1 s ≤ B 0 s := by rw [base,h0]; exact hc1
    have ker : ∀ x y, D.slot 1 x = D.slot 1 y → K.r x y := fun x y he =>
      ker0 x y (kernel_mono ht hf T htrans s (D.slot 1) (B 0) hle x y he) he
    obtain ⟨d,hd⟩ := single_kernel ht hf T htrans K hK s (D.slot 1) ker
    exact Or.inl ⟨1,d,ker,hd⟩
  by_cases h1 : b 1 = c
  · have ker1 : ∀ x y, D.slot 0 x = D.slot 0 y → B 1 x = B 1 y → K.r x y :=
      coarsen ht hf T htrans D K hK s 1 0 c (b 1) hc0 (hb 1).1 (hb 1).2.1
        (fun z h1 h0 => hc z h0 h1) (hb 1).2.2.1
        (fun z hz ha => (hb 1).2.2.2 z hz (Or.inl ha)) (D.slot 0) le_rfl slices.2.1
    have hle : D.slot 0 s ≤ B 1 s := by rw [base,h1]; exact hc0
    have ker : ∀ x y, D.slot 0 x = D.slot 0 y → K.r x y := fun x y he =>
      ker1 x y he (kernel_mono ht hf T htrans s (D.slot 0) (B 1) hle x y he)
    obtain ⟨d,hd⟩ := single_kernel ht hf T htrans K hK s (D.slot 0) ker
    exact Or.inl ⟨0,d,ker,hd⟩
  have hn (i : Fin 2) : b i ≠ c := by
    rcases fin2_cases i with rfl | rfl
    · exact h0
    · exact h1
  have below (i : Fin 2) : B i s < p := by
    rw [base]
    exact lt_of_lt_of_le (lt_of_le_of_ne (hb i).2.1 (hn i)) hcp
  have hB (x : Z) : D.slot 0 x ≤ B 0 x := readout_ancestor ht hf T htrans D s 0 _ _ x
  have ker1 : ∀ x y, B 0 x = B 0 y → B 1 x = B 1 y → K.r x y := by
    by_cases he : b 1 = D.slot 1 s
    · rw [unchanged 1 he]
      exact ker0
    · have hslice : SliceClassification ht hf T K (B 0) (D.slot 1) := by
        by_cases hsame : b 0 = D.slot 0 s
        · rw [unchanged 0 hsame]
          exact slices.2.1
        · exact slices.2.2 (B 0) (lt_of_le_of_ne (hB s) (fun h => hsame ((base 0).symm.trans h.symm))) (below 0) ker0
      exact coarsen ht hf T htrans D K hK s 1 0 c (b 1) hc0 (hb 1).1 (hb 1).2.1
        (fun z h1 h0 => hc z h0 h1) (hb 1).2.2.1
        (fun z hz ha => (hb 1).2.2.2 z hz (Or.inl ha)) (B 0) (hB s) hslice
  refine Or.inr ⟨c,B,⟨hci,hc,?_,?_,?_,ker1⟩,fun i he => hn i ((base i).symm.trans he),below⟩
  · intro i
    rw [base]
    exact ⟨(hb i).1,(hb i).2.1⟩
  · intro i
    rw [base]
    exact (hb i).2.2.1
  · intro i x hx ha
    rw [base]
    exact (hb i).2.2.2 x hx (Or.inl ha)

variable {f : Operation X 2}
variable (combine : Z → Z → Z)
variable (hslots : ∀ i x y, Combines f (D.slot i x) (D.slot i y) (D.slot i (combine x y)))
variable (hpres : ∀ a b x y, K.r a b → K.r x y → K.r (combine a x) (combine b y))

include htrans hslots hpres hK in
/-- Actual ordered support classification with strict height bounds on
    both retained slots in the irredundant case. -/
theorem bounded_ordered (p : P) (hp : ∀ i, D.slot i s ≤ p)
    (hh : ListPreserving A f)
    (hi : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f))
    (slices : LowerSlices ht hf T D K s p) :
    (∃ i : Fin 2, ∃ d : Hom T (W),
      (∀ x y, D.slot i x = D.slot i y → K.r x y) ∧
      ∀ x y, K.r x y ↔ d x = d y) ∨
    (∃ B : Fin 2 → Hom T (W), (∀ i, D.slot i s ≤ B i s ∧ B i s < p) ∧
      (∀ x, Function.Injective (fun i => B i x)) ∧
      (∀ x i, B i x ≠ Point.root) ∧
      (∀ x y, K.r x y ↔ ∀ i, B i x = B i y)) := by
  rcases bounded_bounds ht hf T htrans D K hK s p hp slices with
    single | ⟨c,B,h,hn,hbelow⟩
  · exact Or.inl single
  · have hinj := support_injective ht hf T htrans D K hK s h hn
    have hnroot := support_nonroot ht hf T htrans D K hK s h hn
    refine Or.inr ⟨B,fun i => ⟨(h.below i).1,hbelow i⟩,hinj,hnroot,?_⟩
    intro x y
    constructor
    · intro hxy i
      have rel := hpres s s x y (K.iseqv.refl s) hxy
      have hs := related_support ht hf T htrans D K hK s h hn rel
      have hm : B i (combine s x) ∈ Set.range (fun j => B j (combine s y)) := by
        rw [← hs]
        exact ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := hm
      have hx := coarsening_combines htrans (D.slot i) (B i) s hh (h.below i).1 s x (combine s x) (hslots i s x)
      have hy := coarsening_combines htrans (D.slot j) (B j) s hh (h.below j).1 s y (combine s y) (hslots j s y)
      have he := cancel_value hi (hnroot (combine s x) i) hx hy hj.symm
      have hij := hinj s he.1
      exact he.2.trans (congrArg (fun j => B j y) hij.symm)
    · intro he
      exact h.ker x y (he 0) (he 1)

include D in
/-- Containment of equality kernels forces an ancestor map by actual
    unary algebraicity. No assumed support inclusion is needed. -/
theorem ancestor_of_kernel (U B : Hom T (W))
    (ker : ∀ x y, U x = U y → B x = B y) : U s ≤ B s := by
  let L : List P := [U s]
  let O := (W).Orbit ((W).fixing (· ∈ L)) (B s)
  have all (x : O) : x.val = B s := by
    obtain ⟨g,hg,hx⟩ := x.property
    have hU : U (T.act g s) = U s := by
      rw [U.equivariant]
      exact hg (U s) (by simp [L])
    exact hx.symm.trans ((B.equivariant g s).symm.trans (ker _ _ hU))
  have fin : Finite O := Finite.of_injective (fun _ : O => ()) (by
    intro x y _
    exact Subtype.ext ((all x).trans (all y).symm))
  obtain ⟨x,hx,hxy⟩ := D.unary L (by simp [L]) (B s) fin
  have he : x = U s := by simpa [L] using hx
  exact he ▸ hxy

/-- For a kernel already respecting the parent, the remaining support
    consists of zero, one, or two entries strictly below that parent.
    Equality of the parent itself is the empty-support case. -/
def ParentOrdered (parent : Hom T (W)) : Prop :=
  (∀ x y, K.r x y ↔ parent x = parent y) ∨
  (∃ i : Fin 2, ∃ d : Hom T (W), D.slot i s ≤ d s ∧ d s < parent s ∧
    ∀ x y, K.r x y ↔ d x = d y) ∨
  (∃ B : Fin 2 → Hom T (W), (∀ i, D.slot i s ≤ B i s ∧ B i s < parent s) ∧
    (∀ x, Function.Injective (fun i => B i x)) ∧
    (∀ x i, B i x ≠ Point.root) ∧
    (∀ x y, K.r x y ↔ ∀ i, B i x = B i y))

include htrans hslots hpres hK in
theorem parent_ordered (parent : Hom T (W)) (hp : ∀ i, D.slot i s ≤ parent s)
    (hparent : ∀ x y, K.r x y → parent x = parent y)
    (hh : ListPreserving A f)
    (hi : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f))
    (slices : LowerSlices ht hf T D K s (parent s)) :
    ParentOrdered ht hf T D K s parent := by
  rcases bounded_ordered ht hf T htrans D K hK s combine hslots hpres (parent s) hp hh hi slices with
    ⟨i,d,ker,hd⟩ | pair
  · have lower : D.slot i s ≤ d s := ancestor_of_kernel ht hf T D s (D.slot i) d
      (fun x y he => (hd x y).mp (ker x y he))
    have upper : d s ≤ parent s := ancestor_of_kernel ht hf T D s d parent
      (fun x y he => hparent x y ((hd x y).mpr he))
    by_cases he : d s = parent s
    · have eq : d = parent := Hom.ext_at htrans s he
      exact Or.inl (eq ▸ hd)
    · exact Or.inr (Or.inl ⟨i,d,lower,lt_of_le_of_ne upper he,hd⟩)
  · exact Or.inr (Or.inr pair)

end
end NspFormalization.OwnerBoundedCoarsening

namespace NspFormalization.OwnerBoundedCoarsening
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction
open OwnerSupportStabilizers CanonicalCutOperations OwnerSiteCoarsening SiteCoarseningWitness
open OwnerOrderedCancellation
open OwnerSiteOrbit FinitaryOwnerTransport FinitaryImplications FinitarySiteTransport RelativeOperations TransportQuotient
open Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
section Functional
variable {ht : (full A).EdgeTransitive} {hf : CutChain.ObstructionFree A}
local notation "P" => Point A ht hf
local notation "W" => OwnerSiteCoarsening.action ht hf

theorem combines_unique {f : Operation X 2} {a b c d : P}
    (h : Combines f a b c) (h' : Combines f a b d) : c = d := by
  cases h with
  | root => cases h'; rfl
  | value k a b => exact ((combines_value_iff k a b _).mp h').symm

end Functional

variable [∀ s t, Finite (A.Colour s t)]
variable {p : Word A} (Q : Projection p) (D : Cuts Q)
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
variable {b : Bool} (o : StateFibre Q b)
local notation "P" => Point A ht hf
local notation "W" => OwnerSiteCoarsening.action ht hf
local notation "Z" => NativeSite Q D ht hf o
local notation "T" => siteAction ht hf (OwnerSiteOrbit.readPair Q D ht hf o.val)
local notation "K" => nativeKernel Q D ht hf o
local notation "slot" => siteSlot ht hf (OwnerSiteOrbit.readPair Q D ht hf o.val)
variable (parent : Hom (siteAction ht hf (OwnerSiteOrbit.readPair Q D ht hf o.val))
  (OwnerSiteCoarsening.action ht hf))

/-- The actual native kernel refined by equality of the selected parent.
    No new congruence-preservation premise is needed. -/
def parentKernel : Setoid Z where
  r x y := (K).r x y ∧ parent x = parent y
  iseqv := ⟨fun _ => ⟨(K).iseqv.refl _,rfl⟩,
    fun h => ⟨(K).iseqv.symm h.1,h.2.symm⟩,
    fun h k => ⟨(K).iseqv.trans h.1 k.1,h.2.trans k.2⟩⟩

theorem parentKernel_invariant : Invariant T (parentKernel Q D ht hf o parent) := by
  intro g x y h
  exact ⟨nativeKernel_invariant Q D ht hf o g x y h.1,by
    rw [parent.equivariant,parent.equivariant,h.2]⟩

/-- The native operation on the fixed-state orbit preserves the refined
    parent kernel by actual naturality of the ancestor readout. -/
theorem parentKernel_preserved (s : Z) (hp : slot 0 s ≤ parent s)
    (f : Operation X 2) (h : ListPreserving A f) (a b x y : Z)
    (hab : (parentKernel Q D ht hf o parent).r a b)
    (hxy : (parentKernel Q D ht hf o parent).r x y) :
    (parentKernel Q D ht hf o parent).r
      (OwnerOrderedKernel.combine Q D ht hf o f h a x) (OwnerOrderedKernel.combine Q D ht hf o f h b y) := by
  refine ⟨OwnerOrderedKernel.combine_preserves Q D ht hf o f h a b x y hab.1 hxy.1,?_⟩
  have ha := coarsening_combines (site_transitive ht hf _) (slot 0) parent s h hp a x _
    (OwnerOrderedKernel.combine_slots Q D ht hf o f h a x 0)
  have hb := coarsening_combines (site_transitive ht hf _) (slot 0) parent s h hp b y _
    (OwnerOrderedKernel.combine_slots Q D ht hf o f h b y 0)
  rw [hab.2,hxy.2] at ha
  exact combines_unique ha hb

variable [Finite S] [DecidableEq S] [∀ s, Countable (X s)]
variable (hn : ∀ L : S → Type v, TriangleNormal A L)
variable (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
local notation "Dg" => siteGeometry ht hf hn hh hno (OwnerSiteOrbit.readPair Q D ht hf o.val)
local notation "R" => parentKernel Q D ht hf o parent

/-- The bounded classification applies directly to the real induced
    native site operation and the parent-refined largest kernel. -/
theorem native_parent_ordered (s : Z) (hp : ∀ i, slot i s ≤ parent s)
    (f : Operation X 2) (h : ListPreserving A f)
    (hi : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f))
    (slices : LowerSlices ht hf T (Dg) (R) s (parent s)) :
    ParentOrdered ht hf T (Dg) (R) s parent := by
  exact parent_ordered ht hf T (site_transitive ht hf _) (Dg) (R)
    (parentKernel_invariant Q D ht hf o parent) s
    (OwnerOrderedKernel.combine Q D ht hf o f h)
    (fun i x y => OwnerOrderedKernel.combine_slots Q D ht hf o f h x y i)
    (parentKernel_preserved Q D ht hf o parent s (hp 0) f h)
    parent hp (fun _ _ h => h.2) h hi slices

end
end NspFormalization.OwnerBoundedCoarsening
