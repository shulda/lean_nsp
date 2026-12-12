import NspFormalization.FineTableObstructionClassification
import NspFormalization.FiniteCSPPackedFinal

namespace NspFormalization.FineTableEffective

open Cslib.Complexity Cslib.Logic.PL
open FineTableObstructionClassification (HasObstruction HasWNU)
open StandardLeafTable (WNU3 indexed)

universe v w j

section FiniteCertificate

variable {D : Type w} {R : Type j}
variable [Fintype D] [DecidableEq D] [Fintype R]

/-- Exhaustive finite verification of conservation, the ternary WNU identities,
    and preservation on every ternary family of rows of each relation. -/
def verifies (arity : R → Nat) (sem : R → List D → Bool) (f : D → D → D → D) : Bool :=
  decide (∀ a b c, f a b c = a ∨ f a b c = b ∨ f a b c = c) &&
  decide (∀ a b, f a a a = a ∧ f a a b = f a b a ∧ f a b a = f b a a) &&
  decide (∀ (r : R) (a : Fin 3 → Fin (arity r) → D),
    (∀ i, sem r (List.ofFn (a i)) = true) →
      sem r (List.ofFn (fun k => indexed f (fun i => a i k))) = true)

theorem verifies_iff (arity : R → Nat) (sem : R → List D → Bool) (f : D → D → D → D) :
    verifies arity sem f = true ↔
      (∀ a b c, f a b c = a ∨ f a b c = b ∨ f a b c = c) ∧
      WNU3 f ∧ CSP.HasPolymorphism arity sem (indexed f) := by
  simp only [verifies, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  rfl

/-- All assignments on the list of keys, with a default outside that list. -/
def assignments {K : Type} [DecidableEq K] (values : List D) (fallback : D) :
    List K → List (K → D)
  | [] => [fun _ => fallback]
  | k :: ks => values.flatMap fun d =>
    (assignments values fallback ks).map fun f k' => if k' = k then d else f k'

omit [Fintype D] [DecidableEq D] [Fintype R] in
private theorem assignments_cover {K : Type} [DecidableEq K]
    (values : List D) (fallback : D) (f : K → D) (covers : ∀ d, d ∈ values) (ks : List K) :
    ∃ g ∈ assignments values fallback ks, ∀ k ∈ ks, g k = f k := by
  induction ks with
  | nil => exact ⟨fun _ => fallback,by simp [assignments],by simp⟩
  | cons k ks ih =>
    obtain ⟨g,hg,hagree⟩ := ih
    refine ⟨fun k' => if k' = k then f k else g k',?_ ,?_⟩
    · exact List.mem_flatMap.mpr ⟨f k,covers _,List.mem_map.mpr ⟨g,hg,rfl⟩⟩
    · intro k' hk'
      by_cases h : k' = k
      · subst k'
        simp
      · simp only [h, ite_false, hagree k' ((List.mem_cons.mp hk').resolve_left h)]

/-- The operation is returned as data when the exhaustive test succeeds. -/
def operations {D : Type} [DecidableEq D] (values : List D) (fallback : D) :
    List (D → D → D → D) :=
  (assignments values fallback (values.product (values.product values))).map
    fun table a b c => table (a,b,c)

theorem operations_cover {D : Type} [DecidableEq D] (values : List D) (fallback : D)
    (covers : ∀ d, d ∈ values) (f : D → D → D → D) : f ∈ operations values fallback := by
  obtain ⟨g,hg,h⟩ := assignments_cover values fallback (fun k : D × D × D => f k.1 k.2.1 k.2.2)
    covers (values.product (values.product values))
  refine List.mem_map.mpr ⟨g,hg,?_⟩
  funext a b c
  exact h (a,b,c) (List.mem_product.mpr ⟨covers a,List.mem_product.mpr ⟨covers b,covers c⟩⟩)

end FiniteCertificate

section FiniteSearch

variable {D : Type} {R : Type j} [Fintype D] [DecidableEq D] [Fintype R]

def wnuSearch (arity : R → Nat) (sem : R → List D → Bool) (values : List D) (fallback : D) :
    Option (D → D → D → D) :=
  (operations values fallback).find? (verifies arity sem)

theorem wnuSearch_some (arity : R → Nat) (sem : R → List D → Bool) (values : List D) (fallback : D)
    {f : D → D → D → D} (h : wnuSearch arity sem values fallback = some f) :
    (∀ a b c, f a b c = a ∨ f a b c = b ∨ f a b c = c) ∧
      WNU3 f ∧ CSP.HasPolymorphism arity sem (indexed f) :=
  (verifies_iff arity sem f).mp (List.find?_some h)

theorem wnuSearch_isSome (arity : R → Nat) (sem : R → List D → Bool) (values : List D) (fallback : D)
    (covers : ∀ d, d ∈ values) : (wnuSearch arity sem values fallback).isSome ↔
      ∃ f : D → D → D → D, (∀ a b c, f a b c = a ∨ f a b c = b ∨ f a b c = c) ∧
      WNU3 f ∧ CSP.HasPolymorphism arity sem (indexed f) := by
  simp only [wnuSearch, List.find?_isSome, operations_cover values fallback covers, true_and, verifies_iff]

end FiniteSearch

section Table

variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X}

/-- The Boolean lookup table is the only access to realized triangles. -/
abbrev Triangles (A : Palette.{0, v, 0} S X) :=
  ∀ s t u, A.Colour s t → A.Colour t u → A.Colour s u → Bool

def Exact (T : Triangles A) : Prop :=
  ∀ s t u p q r, T s t u p q r = true ↔ Triangle A s t u p q r

variable (T : Triangles A)

def obstruction [Fintype S] [∀ s, Fintype (A.Colour s s)] : Bool :=
  decide (∃ (s : S) (r : A.Colour s s),
    T s s s r r r = true ∧ T s s s r r (A.converse s s r) ≠ true)

theorem obstruction_iff [Fintype S] [∀ s, Fintype (A.Colour s s)] (hT : Exact T) :
    obstruction T = true ↔ HasObstruction A := by
  simp only [obstruction, decide_eq_true_eq, HasObstruction, FineCycleTriangle.NoDirectedTriangle]
  constructor
  · rintro ⟨s,r,h₁,h₂⟩
    exact ⟨s,r,(hT s s s r r r).mp h₁,fun h => h₂ ((hT s s s r r _).mpr h)⟩
  · rintro ⟨s,r,h₁,h₂⟩
    exact ⟨s,r,(hT s s s r r r).mpr h₁,fun h => h₂ ((hT s s s r r _).mp h)⟩

/-- A colour is realized precisely when it occurs on both parallel edges in
    a triangle whose remaining edge is the identity. -/
def realized : StandardCertificate.Domain A → Bool
  | none => true
  | some ⟨s,t,r⟩ => T s t t r (A.identity t) r

theorem realized_iff (hT : Exact T) (x : StandardCertificate.Domain A) :
    realized T x = true ↔ FineCertificateRestriction.Realized A x := by
  cases x with
  | none => simp [realized, FineCertificateRestriction.Realized]
  | some x =>
    obtain ⟨s,t,r⟩ := x
    change T s t t r (A.identity t) r = true ↔ ∃ x : X s, ∃ y : X t, A.colour s t x y = r
    rw [hT]
    constructor
    · rintro ⟨x,y,z,hxy,_,_⟩
      exact ⟨x,y,hxy⟩
    · rintro ⟨x,y,hxy⟩
      exact ⟨x,y,y,hxy,(A.identity_iff t y y).mpr rfl,hxy⟩

/-- Explicit enumeration of all raw certificate colours and the dummy. -/
def fullDomain (sorts : List S) (C : PaletteEnumeration A) : List (StandardCertificate.Domain A) :=
  none :: (sorts.flatMap fun s => sorts.flatMap fun t =>
    (C.colours s t).map fun r => some ⟨s,t,r⟩)

theorem fullDomain_covers (sorts : List S) (C : PaletteEnumeration A)
    (hs : ∀ s, s ∈ sorts) (a : StandardCertificate.Domain A) : a ∈ fullDomain sorts C := by
  cases a with
  | none => exact List.mem_cons_self
  | some a =>
    obtain ⟨s,t,r⟩ := a
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨s,hs _,List.mem_flatMap.mpr
      ⟨t,hs _,List.mem_map.mpr ⟨r,C.covers _ _ _,rfl⟩⟩⟩)

def domain (hT : Exact T) (sorts : List S) (C : PaletteEnumeration A) :
    List (FineCertificateRestriction.Domain A) :=
  (fullDomain sorts C).filterMap fun a =>
    if hr : realized T a = true then some ⟨a,(realized_iff T hT a).mp hr⟩ else none

theorem domain_covers (hT : Exact T) (sorts : List S) (C : PaletteEnumeration A)
    (hs : ∀ s, s ∈ sorts) (a : FineCertificateRestriction.Domain A) : a ∈ domain T hT sorts C := by
  obtain ⟨a,ha⟩ := a
  exact List.mem_filterMap.mpr ⟨a,fullDomain_covers sorts C hs a,
    by simp [(realized_iff T hT a).mpr ha]⟩

variable [DecidableEq S] [∀ s t, Fintype (A.Colour s t)]
variable [∀ s t, DecidableEq (A.Colour s t)]

/-- The realized-domain presentation of the certificate target is effective. -/
@[instance_reducible]
def domainFintype [Fintype S] (hT : Exact T) : Fintype (FineCertificateRestriction.Domain A) := by
  letI (x : StandardCertificate.Domain A) : Decidable (FineCertificateRestriction.Realized A x) :=
    decidable_of_iff (realized T x = true) (realized_iff T hT x)
  infer_instance

/-- Evaluate the existing certificate relations by finite enumeration and lookup. -/
def sem : StandardCertificate.Rel A → List (StandardCertificate.Domain A) → Bool
  | .inl ⟨s,t,L⟩, [x] => decide (∃ c, x = StandardCertificate.tag A s t c ∧ L c = true)
  | .inr (.inl s), [x] => decide (x = StandardCertificate.tag A s s (A.identity s))
  | .inr (.inr (.inl (s,t))), [x,y] => decide (∃ c, x = StandardCertificate.tag A s t c ∧
      y = StandardCertificate.tag A t s (A.converse s t c))
  | .inr (.inr (.inr (.inl (s,t,u)))), [x,y,z] => decide (∃ p q r,
      x = StandardCertificate.tag A s t p ∧ y = StandardCertificate.tag A t u q ∧
      z = StandardCertificate.tag A s u r ∧ T s t u p q r = true)
  | _, _ => false

theorem sem_iff (hT : Exact T) (r : StandardCertificate.Rel A)
    (xs : List (StandardCertificate.Domain A)) :
    sem T r xs = true ↔ StandardCertificate.Holds A r xs := by
  rcases r with ⟨s,t,L⟩ | (s | (⟨s,t⟩ | (⟨s,t,u⟩ | r))) <;>
    rcases xs with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,ws⟩⟩⟩⟩ <;>
    simp only [sem, StandardCertificate.Holds, decide_eq_true_eq, Bool.false_eq_true, iff_self]
  constructor
  · rintro ⟨p,q,r,hp,hq,hr,ht⟩
    obtain ⟨a,b,c,ha,hb,hc⟩ := (hT s t u p q r).mp ht
    exact ⟨a,b,c,hp.trans (congrArg _ ha.symm),hq.trans (congrArg _ hb.symm),
      hr.trans (congrArg _ hc.symm)⟩
  · rintro ⟨a,b,c,ha,hb,hc⟩
    exact ⟨_,_,_,ha,hb,hc,(hT _ _ _ _ _ _).mpr ⟨a,b,c,rfl,rfl,rfl⟩⟩

theorem sem_eq (hT : Exact T) : sem T = StandardCertificate.sem A := by
  funext r xs
  exact Bool.eq_iff_iff.mpr ((sem_iff T hT _ _).trans (StandardCertificate.sem_iff _ _ _).symm)

/-- Boolean semantics of the realized-domain certificate target. -/
def restrictedSem (r : StandardCertificate.Rel A)
    (xs : List (FineCertificateRestriction.Domain A)) : Bool :=
  sem T r (xs.map Subtype.val)

theorem restrictedSem_eq (hT : Exact T) : restrictedSem T = FineCertificateRestriction.sem A := by
  funext r xs
  exact congrFun (congrFun (sem_eq T hT) r) (xs.map Subtype.val)

/-- Test the realized-domain certificate, using only the finite lookup data. -/
def certificateSearch [Fintype S] (hT : Exact T) (sorts : List S) (C : PaletteEnumeration A) : Option (FineCertificateRestriction.Domain A →
    FineCertificateRestriction.Domain A → FineCertificateRestriction.Domain A →
    FineCertificateRestriction.Domain A) := by
  letI := domainFintype T hT
  exact wnuSearch (StandardCertificate.arity A) (restrictedSem T) (domain T hT sorts C)
    (FineCertificateRestriction.dummy A)

theorem certificateSearch_isSome [Fintype S] (hT : Exact T) (sorts : List S) (C : PaletteEnumeration A)
    (hs : ∀ s, s ∈ sorts) : (certificateSearch T hT sorts C).isSome ↔ HasWNU A := by
  let : Fintype (FineCertificateRestriction.Domain A) := domainFintype T hT
  change (wnuSearch (StandardCertificate.arity A) (restrictedSem T) (domain T hT sorts C)
    (FineCertificateRestriction.dummy A)).isSome ↔ HasWNU A
  rw [wnuSearch_isSome _ _ _ _ (domain_covers T hT sorts C hs), restrictedSem_eq T hT] <;> rfl

end Table

section Native

variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X}
variable [Fintype S] [DecidableEq S] [∀ s t, Fintype (A.Colour s t)]
variable [∀ s t, DecidableEq (A.Colour s t)] [∀ s, Countable (X s)]
variable (T : Triangles A) (hT : Exact T)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)

include hom normal in
/-- With a negative triangle test the certificate search decides which
    complexity conclusion to use. The CSP tractability proof is internal. -/
theorem negative_obstruction (sorts : List S) (C : PaletteEnumeration A) (hs : ∀ s, s ∈ sorts)
    (ht : obstruction T = false) :
    if (certificateSearch T hT sorts C).isSome then
      StandardNetwork.problem A ∈ P (StandardNetwork.encoding A)
    else NPComplete (StandardNetwork.encoding A) (StandardNetwork.problem A) := by
  split
  · rename_i h
    exact FineTableObstructionClassification.mem_P_of_wnu normal
      FiniteCSPPackedSolver.finiteWNUTractability ((certificateSearch_isSome T hT sorts C hs).mp h)
  · rename_i h
    exact FineTableObstructionClassification.np_complete_of_no_obstruction_no_wnu hom normal
      (fun h => Bool.false_ne_true (ht.symm.trans ((obstruction_iff T hT).mpr h)))
      (fun hw => h ((certificateSearch_isSome T hT sorts C hs).mpr hw))

end Native

end NspFormalization.FineTableEffective
