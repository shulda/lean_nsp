import NspFormalization.OwnerKernelStructure
import NspFormalization.CanonicalCutOperations

namespace NspFormalization.OwnerOrderedCancellation
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance CutGeometry BinaryExtraction
open OwnerSupportStabilizers CanonicalCutOperations OwnerSiteCoarsening SiteCoarseningWitness
universe v u
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {ht : (full A).EdgeTransitive} {hf : CutChain.ObstructionFree A}
local notation "P" => Point A ht hf
local notation "W" => OwnerSiteCoarsening.action ht hf

/-- The actual binary operation is defined only for two entries of the
    same canonical kind. The constant root is a separate case. -/
inductive Combines (f : Operation X 2) : P → P → P → Prop
  | root : Combines f Point.root Point.root Point.root
  | value (k : InfiniteKind A) (a b : Carrier k) :
      Combines f (Point.value ⟨k,a⟩) (Point.value ⟨k,b⟩)
        (Point.value ⟨k,binary f k (a,b)⟩)

variable {f : Operation X 2}

theorem combines_value_iff (k : InfiniteKind A) (a b : Carrier k) (z : P) :
    Combines f (Point.value ⟨k,a⟩) (Point.value ⟨k,b⟩) z ↔
      z = Point.value ⟨k,binary f k (a,b)⟩ := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact Combines.value k a b

/-- Equality of encoded outputs cancels both inputs for nonroot kinds. -/
theorem cancel_value (hi : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f))
    {a b d e z z' : P} (hn : z ≠ Point.root) (h : Combines f a b z) (h' : Combines f d e z')
    (he : z = z') : a = d ∧ b = e := by
  cases h with
  | root => exact (hn rfl).elim
  | value k a b =>
    cases h' with
    | root => contradiction
    | value l d e =>
      have hs := Point.value.inj he
      have hk : k = l := congrArg Sigma.fst hs
      subst l
      have hv : binary f k (a,b) = binary f k (d,e) := eq_of_heq (Sigma.mk.inj hs).2
      have hp := binary_injective f k (hi k) hv
      exact ⟨congrArg (fun q : Carrier k => (Point.value ⟨k,q⟩ : P)) (congrArg Prod.fst hp),
        congrArg (fun q : Carrier k => (Point.value ⟨k,q⟩ : P)) (congrArg Prod.snd hp)⟩

/-- Naturality of the genuine induced operation on each actual cut map. -/
theorem binary_map (htrans : (full A).EdgeTransitive) (hh : ListPreserving A f) (c d : CutIndex A) (m : CutIndex.Map c d)
    (a b : c.Point) :
    m (induced c f (two a b)) = induced d f (two (m a) (m b)) := by
  have h : (fun i => m (two a b i)) = two (m a) (m b) := by
    funext i
    rcases fin2_cases i with rfl | rfl <;> rfl
  exact (map_commutes c htrans m hh (two a b)).trans (congrArg (induced d f) h)

variable [∀ s t, Finite (A.Colour s t)]

theorem encode_combines (hh : ListPreserving A f) (c : CutIndex A) [Infinite c.Point]
    (a b : c.Point) : Combines f (encode ht hf c a) (encode ht hf c b)
      (encode ht hf c (induced c f (two a b))) := by
  change Combines f
    (Point.value ⟨canonicalKind ht hf c,(canonicalEquiv ht hf c).equiv a⟩)
    (Point.value ⟨canonicalKind ht hf c,(canonicalEquiv ht hf c).equiv b⟩)
    (Point.value ⟨canonicalKind ht hf c,(canonicalEquiv ht hf c).equiv (induced c f (two a b))⟩)
  apply (combines_value_iff _ _ _ _).mpr
  apply congrArg (fun q : Carrier (canonicalKind ht hf c) => (Point.value ⟨canonicalKind ht hf c,q⟩ : P))
  exact binary_map ht hh c _ (canonicalEquiv ht hf c).hom a b

/-- Real representatives and the actual ambient operation give the same
    combined point, independently of the chosen representatives. -/
theorem encode_real_combines (hh : ListPreserving A f) (c : CutIndex A) [Infinite c.Point]
    (a b : X c.sort) : Combines f
      (encode ht hf c (Quotient.mk c.cut a)) (encode ht hf c (Quotient.mk c.cut b))
      (encode ht hf c (Quotient.mk c.cut (f c.sort (two a b)))) := by
  have h : (fun i => Quotient.mk c.cut (two a b i)) = two (Quotient.mk c.cut a) (Quotient.mk c.cut b) := by
    funext i
    rcases fin2_cases i with rfl | rfl <;> rfl
  have he := encode_combines (ht := ht) (hf := hf) hh c (Quotient.mk c.cut a) (Quotient.mk c.cut b)
  rw [← h,induced_eq c hh] at he
  exact he

variable {Z : Type u} {T : Action (Relabelling A) Z} (htrans : Hom.Transitive T)
variable (U B : Hom T (OwnerSiteCoarsening.action ht hf)) (s : Z)

include htrans ht in
/-- An equivariant coarsening of a slot is determined by one actual
    ancestor map at the base site. It therefore commutes with the common
    operation whenever the original slot does. -/
theorem coarsening_combines (hh : ListPreserving A f) (hUB : U s ≤ B s)
    (x y z : Z) (h : Combines f (U x) (U y) (U z)) :
    Combines f (B x) (B y) (B z) := by
  have natural (c d : CutIndex A) (m : CutIndex.Map c d) (a b : c.Point) :
      m (induced c f (two a b)) = induced d f (two (m a) (m b)) := binary_map ht hh c d m a b
  cases hB : B s with
  | root =>
    have all (x : Z) : B x = Point.root := by
      obtain ⟨g,rfl⟩ := htrans s x
      rw [B.equivariant,hB,act_root]
    rw [all x,all y,all z]
    exact Combines.root
  | value b =>
    cases hU : U s with
    | root =>
      rw [hU,hB] at hUB
      exact False.elim hUB
    | value a =>
      rw [hU,hB] at hUB
      obtain ⟨m,hm⟩ := hUB
      have reads (x : Z) : ∃ q : Carrier a.1,
          U x = Point.value ⟨a.1,q⟩ ∧ B x = Point.value ⟨b.1,m q⟩ := by
        obtain ⟨g,rfl⟩ := htrans s x
        refine ⟨(index a).action.act g a.2,?_,?_⟩
        · rw [U.equivariant,hU]
          rfl
        · rw [B.equivariant,hB]
          change Point.value ⟨b.1,(index b).action.act g b.2⟩ =
            Point.value ⟨b.1,m ((index a).action.act g a.2)⟩
          rw [m.equivariant,hm]
      obtain ⟨a₁,ha₁,hb₁⟩ := reads x
      obtain ⟨a₂,ha₂,hb₂⟩ := reads y
      obtain ⟨a₃,ha₃,hb₃⟩ := reads z
      rw [ha₁,ha₂,ha₃] at h
      have he := (combines_value_iff a.1 a₁ a₂ _).mp h
      have he' : a₃ = binary f a.1 (a₁,a₂) := eq_of_heq (Sigma.mk.inj (Point.value.inj he)).2
      rw [hb₁,hb₂,hb₃]
      have hmap : m a₃ = binary f b.1 (m a₁,m a₂) := by
        rw [he']
        exact natural (index a) (index b) m a₁ a₂
      exact (combines_value_iff b.1 _ _ _).mpr (by rw [hmap])


section Kernel
variable (D : Geometry T (OwnerSiteCoarsening.action ht hf)) (K : Setoid Z) (hK : Invariant T K)
variable (combine : Z → Z → Z)
variable (hslots : ∀ i x y, Combines f (D.slot i x) (D.slot i y) (D.slot i (combine x y)))
variable (hpres : ∀ a b x y, K.r a b → K.r x y → K.r (combine a x) (combine b y))

include htrans hslots hpres hK in
/-- The same fixed first site distinguishes the two support positions,
    even when both generators lie in the same canonical kind. -/
theorem ordered_dichotomy (hh : ListPreserving A f)
    (hi : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f))
    (first : SliceClassification ht hf T K (D.slot 1) (D.slot 0))
    (second : ∀ B : Hom T (W), (∀ x, D.slot 0 x ≤ B x) →
      (∀ x y, B x = B y → D.slot 1 x = D.slot 1 y → K.r x y) →
      SliceClassification ht hf T K B (D.slot 1)) :
    (∃ d : Hom T (W), ∀ x y, K.r x y ↔ d x = d y) ∨
    (∃ B : Fin 2 → Hom T (W), (∀ i, D.slot i s ≤ B i s) ∧
      (∀ x, Function.Injective (fun i => B i x)) ∧
      (∀ x i, B i x ≠ Point.root) ∧
      (∀ x y, K.r x y ↔ ∀ i, B i x = B i y)) := by
  rcases OwnerKernelStructure.structural_dichotomy ht hf T htrans D K hK s first second with
    single | ⟨c,B,h,hn,hinj,hnroot,hsupport⟩
  · exact Or.inl single
  · refine Or.inr ⟨B,fun i => (h.below i).1,hinj,hnroot,?_⟩
    intro x y
    constructor
    · intro hxy i
      have rel := hpres s s x y (K.iseqv.refl s) hxy
      have hs := hsupport (combine s x) (combine s y) rel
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

end Kernel

end
end NspFormalization.OwnerOrderedCancellation
