import NspFormalization.HierarchicalIndexReindex
import NspFormalization.StandardIndexedCertificate
import NspFormalization.FineWNUCertificate

namespace NspFormalization.StandardHierarchicalIndex

open HierarchicalProjectionReadout HierarchicalCopiedAge SafeBandProjectedAge HierarchicalProjectionMatch
open BinaryExtraction Cslib.Complexity PairTerms AgeExtensionSchedule
open Cslib.Logic.PL
open HierarchicalIndexTable (IndexLaws RawIndexOp CopyLaws RawCopyOp)
open HierarchicalIndexReindex (Colour Tagged mask)

noncomputable section
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) {d : Nat} (e : Fin d ≃ H.Rank)

abbrev Domain := StandardIndexedCertificate.Domain (mask H e)

/-- The extra realization test in the native domain is redundant for the
    hierarchy mask, but is retained in the native compiler. -/
def tag (s t : S) (p : Fin d → Ordering) (c : Colour H e (s,t,p)) : Domain H e :=
  ⟨StandardIndexedCertificate.tag s t p c.val, ⟨c.property,HierarchicalIndexReindex.mask_realized H e c.property⟩⟩

@[simp] theorem tag_val (s t : S) (p : Fin d → Ordering) (c : Colour H e (s,t,p)) :
    (tag H e s t p c).val = StandardIndexedCertificate.tag s t p c.val := rfl

def toDomain : Tagged H e → Domain H e
  | ⟨none,_⟩ => StandardIndexedCertificate.dummy (mask H e)
  | ⟨some (s,t,p),c⟩ => tag H e s t p c

def fromDomain (a : Domain H e) : Tagged H e := by
  rcases a with ⟨a,h⟩
  cases a with
  | none => exact ⟨none,()⟩
  | some a =>
    rcases a with ⟨s,t,p,c⟩
    exact ⟨some (s,t,p),⟨c,h.1⟩⟩

@[simp] theorem to_from (a : Domain H e) : toDomain H e (fromDomain H e a) = a := by
  rcases a with ⟨a,h⟩
  cases a with
  | none => rfl
  | some a => rcases a with ⟨s,t,p,c⟩; rfl

@[simp] theorem from_to (a : Tagged H e) : fromDomain H e (toDomain H e a) = a := by
  rcases a with ⟨p,c⟩
  cases p with
  | none => cases c; rfl
  | some p => rcases p with ⟨s,t,p⟩; rfl

@[simp] theorem from_tag (s t : S) (p : Fin d → Ordering) (c : Colour H e (s,t,p)) :
    fromDomain H e (tag H e s t p c) = HierarchicalIndexReindex.tag H e (s,t,p) c := rfl

def domainEquiv : Tagged H e ≃ Domain H e :=
  ⟨toDomain H e,fromDomain H e,from_to H e,to_from H e⟩

theorem tag_read {s t : S} {p : Fin d → Ordering} {c : A.Colour s t} (a : Domain H e)
    (h : a.val = StandardIndexedCertificate.tag s t p c) :
    ∃ b : Colour H e (s,t,p), b.val = c ∧ a = tag H e s t p b := by
  have ha := a.property
  rw [h] at ha
  let b : Colour H e (s,t,p) := ⟨c,ha.1⟩
  exact ⟨b,rfl,Subtype.ext h⟩

/-- The list implementation of comparisons and the geometric vectors have
    exactly the same coherent triples, including zero index coordinates. -/
theorem compareIndices_eq (a b : List Nat) : StandardIndexEncoding.compareIndices d a b =
    HierarchicalIndexReindex.compare (fun k : Fin d => a.getD k.val 0) (fun k => b.getD k.val 0) := rfl

theorem compare_ofFn (a b : Fin d → Nat) : StandardIndexEncoding.compareIndices d (List.ofFn a) (List.ofFn b) =
    HierarchicalIndexReindex.compare a b := by
  funext k
  simp [StandardIndexEncoding.compareIndices,HierarchicalIndexReindex.compare,StandardIndexEncoding.cmp,
    HierarchicalIndexTable.cmp,List.getD_eq_getElem?_getD,k.isLt]

theorem coherent_iff (p q r : Fin d → Ordering) : StandardIndexedCertificate.Coherent (p,q,r) ↔
    ∃ a b c : Fin d → Nat, HierarchicalIndexReindex.compare a b = p ∧
      HierarchicalIndexReindex.compare b c = q ∧ HierarchicalIndexReindex.compare a c = r := by
  constructor
  · rintro ⟨a,b,c,h⟩
    exact ⟨fun k => a.getD k.val 0,fun k => b.getD k.val 0,fun k => c.getD k.val 0,
      congrArg Prod.fst h,congrArg (fun x => x.2.1) h,congrArg (fun x => x.2.2) h⟩
  · rintro ⟨a,b,c,hp,hq,hr⟩
    exact ⟨List.ofFn a,List.ofFn b,List.ofFn c,by
      simp only [StandardIndexedCertificate.tripleDecor,compare_ofFn,hp,hq,hr]⟩

def op {f : RawIndexOp H} (hf : IndexLaws H f) (a b c : Domain H e) : Domain H e :=
  toDomain H e (HierarchicalIndexReindex.taggedOp H e hf (fromDomain H e a) (fromDomain H e b) (fromDomain H e c))

@[simp] theorem op_tag {f : RawIndexOp H} (hf : IndexLaws H f) (s t : S) (p : Fin d → Ordering)
    (a b c : Colour H e (s,t,p)) :
    op H e hf (tag H e s t p a) (tag H e s t p b) (tag H e s t p c) =
      tag H e s t p (HierarchicalIndexReindex.op H e hf (s,t,p) a b c) := by
  simp only [op,from_tag,HierarchicalIndexReindex.taggedOp_tag]
  rfl

theorem op_conservative {f : RawIndexOp H} (hf : IndexLaws H f) (a b c : Domain H e) :
    op H e hf a b c = a ∨ op H e hf a b c = b ∨ op H e hf a b c = c := by
  rcases HierarchicalIndexReindex.taggedOp_conservative H e hf (fromDomain H e a) (fromDomain H e b)
    (fromDomain H e c) with h | h | h
  · exact Or.inl (by simp [op,h])
  · exact Or.inr (Or.inl (by simp [op,h]))
  · exact Or.inr (Or.inr (by simp [op,h]))

theorem op_wnu {f : RawIndexOp H} (hf : IndexLaws H f) : StandardLeafTable.WNU3 (op H e hf) := by
  intro a b
  obtain ⟨h0,h1,h2⟩ := HierarchicalIndexReindex.taggedOp_wnu H e hf (fromDomain H e a) (fromDomain H e b)
  exact ⟨by simpa only [op,to_from] using congrArg (toDomain H e) h0,
    congrArg (toDomain H e) h1,congrArg (toDomain H e) h2⟩

theorem relation_iff (r : StandardIndexedCertificate.Rel A d)
    (x : Fin (StandardIndexedCertificate.arity r) → Domain H e) :
    x ∈ CSP.relation StandardIndexedCertificate.arity (StandardIndexedCertificate.sem (mask H e)) r ↔
      StandardIndexedCertificate.Holds (mask H e) r (List.ofFn x) := by
  exact StandardIndexedCertificate.sem_iff _ _ _

theorem unary_preserves {f : RawIndexOp H} (hf : IndexLaws H f)
    (r : StandardIndexedCertificate.Rel A d) (hr : StandardIndexedCertificate.arity r = 1)
    (a : Fin 3 → Fin (StandardIndexedCertificate.arity r) → Domain H e)
    (ha : ∀ i, a i ∈ CSP.relation StandardIndexedCertificate.arity (StandardIndexedCertificate.sem (mask H e)) r) :
    (fun k => StandardLeafTable.indexed (op H e hf) (fun i => a i k)) ∈
      CSP.relation StandardIndexedCertificate.arity (StandardIndexedCertificate.sem (mask H e)) r := by
  let k₀ : Fin (StandardIndexedCertificate.arity r) := ⟨0,by omega⟩
  have he (k : Fin (StandardIndexedCertificate.arity r)) : k = k₀ := by
    apply Fin.ext
    have := k.isLt
    dsimp [k₀]
    omega
  rcases op_conservative H e hf (a 0 k₀) (a 1 k₀) (a 2 k₀) with h | h | h
  · have eq : (fun k => StandardLeafTable.indexed (op H e hf) (fun i => a i k)) = a 0 := by
      funext k; rw [he k]; exact h
    rw [eq]; exact ha 0
  · have eq : (fun k => StandardLeafTable.indexed (op H e hf) (fun i => a i k)) = a 1 := by
      funext k; rw [he k]; exact h
    rw [eq]; exact ha 1
  · have eq : (fun k => StandardLeafTable.indexed (op H e hf) (fun i => a i k)) = a 2 := by
      funext k; rw [he k]; exact h
    rw [eq]; exact ha 2

/-- Read the native converse constraint as precisely the typed relation. -/
theorem conv_iff (s t : S) (p : StandardIndexedCertificate.Decor d) (x : Fin 2 → Domain H e) :
    x ∈ CSP.relation StandardIndexedCertificate.arity (StandardIndexedCertificate.sem (mask H e))
      (StandardCertificate.converse A s t,p) ↔
    HierarchicalIndexReindex.Reverse H e s t p.1 (fromDomain H e (x 0)) (fromDomain H e (x 1)) := by
  refine (relation_iff H e (StandardCertificate.converse A s t,p) x).trans ?_
  change (∃ c, (x 0).val = StandardIndexedCertificate.tag s t p.1 c ∧
      (x 1).val = StandardIndexedCertificate.tag t s (fun k => (p.1 k).swap) (A.converse s t c)) ↔ _
  constructor
  · rintro ⟨c,hc,hd⟩
    obtain ⟨a,ha,ha'⟩ := tag_read H e (x 0) hc
    obtain ⟨b,hb,hb'⟩ := tag_read H e (x 1) hd
    exact ⟨a,b,by rw [ha',from_tag],by rw [hb',from_tag],hb.trans (congrArg (A.converse s t) ha.symm)⟩
  · rintro ⟨a,b,ha,hb,h⟩
    have ha' := congrArg (toDomain H e) ha
    have hb' := congrArg (toDomain H e) hb
    simp only [to_from] at ha' hb'
    exact ⟨a.val,congrArg Subtype.val ha',(congrArg Subtype.val hb').trans
      (congrArg (StandardIndexedCertificate.tag t s (fun k => (p.1 k).swap)) h)⟩

/-- Coherent native triangle symbols correspond to actual jointly witnessed
    typed triangles. Incoherent symbols have no satisfying tuple. -/
theorem tri_iff (s t u : S) (p : StandardIndexedCertificate.Decor d) (x : Fin 3 → Domain H e) :
    x ∈ CSP.relation StandardIndexedCertificate.arity (StandardIndexedCertificate.sem (mask H e))
      (StandardCertificate.triangle A s t u,p) ↔
    HierarchicalIndexReindex.Tri H e s t u p.1 p.2.1 p.2.2
      (fromDomain H e (x 0)) (fromDomain H e (x 1)) (fromDomain H e (x 2)) := by
  rcases p with ⟨p,q,r⟩
  refine (relation_iff H e (StandardCertificate.triangle A s t u,(p,q,r)) x).trans ?_
  change (StandardIndexedCertificate.Coherent (p,q,r) ∧ ∃ (l : X s) (m : X t) (n : X u),
    (x 0).val = StandardIndexedCertificate.tag s t p (A.colour s t l m) ∧
    (x 1).val = StandardIndexedCertificate.tag t u q (A.colour t u m n) ∧
    (x 2).val = StandardIndexedCertificate.tag s u r (A.colour s u l n)) ↔ _
  constructor
  · rintro ⟨hc,l,m,n,hp,hq,hr⟩
    obtain ⟨a,ha,ha'⟩ := tag_read H e (x 0) hp
    obtain ⟨b,hb,hb'⟩ := tag_read H e (x 1) hq
    obtain ⟨c,hc',hc''⟩ := tag_read H e (x 2) hr
    exact ⟨(coherent_iff p q r).mp hc,a,b,c,by rw [ha',from_tag],by rw [hb',from_tag],
      by rw [hc'',from_tag],l,m,n,ha.symm,hb.symm,hc'.symm⟩
  · rintro ⟨hc,a,b,c,ha,hb,hd,l,m,n,hp,hq,hr⟩
    have ha' := congrArg (toDomain H e) ha
    have hb' := congrArg (toDomain H e) hb
    have hd' := congrArg (toDomain H e) hd
    simp only [to_from] at ha' hb' hd'
    exact ⟨(coherent_iff p q r).mpr hc,l,m,n,
      (congrArg Subtype.val ha').trans (congrArg (StandardIndexedCertificate.tag s t p) hp.symm),
      (congrArg Subtype.val hb').trans (congrArg (StandardIndexedCertificate.tag t u q) hq.symm),
      (congrArg Subtype.val hd').trans (congrArg (StandardIndexedCertificate.tag s u r) hr.symm)⟩

theorem conv_preserves {f : RawIndexOp H} (hf : IndexLaws H f) (s t : S)
    (p : StandardIndexedCertificate.Decor d) (x : Fin 3 → Fin 2 → Domain H e)
    (hx : ∀ i, x i ∈ CSP.relation StandardIndexedCertificate.arity (StandardIndexedCertificate.sem (mask H e))
      (StandardCertificate.converse A s t,p)) :
    (fun k => StandardLeafTable.indexed (op H e hf) (fun i => x i k)) ∈
      CSP.relation StandardIndexedCertificate.arity (StandardIndexedCertificate.sem (mask H e))
        (StandardCertificate.converse A s t,p) := by
  apply (conv_iff H e s t p _).mpr
  simpa only [StandardLeafTable.indexed,op,from_to] using
    HierarchicalIndexReindex.taggedOp_reverse H e hf s t p.1
      (fun i => fromDomain H e (x i 0)) (fun i => fromDomain H e (x i 1))
      (fun i => (conv_iff H e s t p (x i)).mp (hx i))

theorem tri_preserves {f : RawIndexOp H} (hf : IndexLaws H f) (s t u : S)
    (p : StandardIndexedCertificate.Decor d) (x : Fin 3 → Fin 3 → Domain H e)
    (hx : ∀ i, x i ∈ CSP.relation StandardIndexedCertificate.arity (StandardIndexedCertificate.sem (mask H e))
      (StandardCertificate.triangle A s t u,p)) :
    (fun k => StandardLeafTable.indexed (op H e hf) (fun i => x i k)) ∈
      CSP.relation StandardIndexedCertificate.arity (StandardIndexedCertificate.sem (mask H e))
        (StandardCertificate.triangle A s t u,p) := by
  apply (tri_iff H e s t u p _).mpr
  simpa only [StandardLeafTable.indexed,op,from_to] using
    HierarchicalIndexReindex.taggedOp_triangle H e hf s t u p.1 p.2.1 p.2.2
      (fun i => fromDomain H e (x i 0)) (fun i => fromDomain H e (x i 1)) (fun i => fromDomain H e (x i 2))
      (fun i => (tri_iff H e s t u p (x i)).mp (hx i))

theorem op_preserves {f : RawIndexOp H} (hf : IndexLaws H f) :
    CSP.HasPolymorphism StandardIndexedCertificate.arity (StandardIndexedCertificate.sem (mask H e))
      (StandardLeafTable.indexed (op H e hf)) := by
  intro r a ha
  rcases r with ⟨r,p⟩
  rcases r with r | (s | (⟨s,t⟩ | (⟨s,t,u⟩ | r)))
  · exact unary_preserves H e hf _ rfl a ha
  · exact unary_preserves H e hf _ rfl a ha
  · exact conv_preserves H e hf s t p a ha
  · exact tri_preserves H e hf s t u p a ha
  · have h := (relation_iff H e (.inr (.inr (.inr (.inr r))),p) (a 0)).mp (ha 0)
    simp [StandardIndexedCertificate.Holds] at h

theorem native_wnu [Finite H.Rank]
    (available : ∀ n : H.Rank → Nat, (∀ k, 3 ≤ n k) →
      ∃ N : Model.{0,v,0} (copyLanguage (nativeScheme H n) A),
        ExactAge H (nativeScheme H n) N ∧
          ∃ f : RawCopyOp (A := A) H (nativeScheme H n), CopyLaws H N f) :
    ∃ g : Domain H e → Domain H e → Domain H e → Domain H e,
      (∀ a b c, g a b c = a ∨ g a b c = b ∨ g a b c = c) ∧
      StandardLeafTable.WNU3 g ∧ CSP.HasPolymorphism StandardIndexedCertificate.arity
        (StandardIndexedCertificate.sem (mask H e)) (StandardLeafTable.indexed g) := by
  obtain ⟨f,hf⟩ := HierarchicalIndexReindex.native_indexLaws H available
  exact ⟨op H e hf,op_conservative H e hf,op_wnu H e hf,op_preserves H e hf⟩

/-- Actual prescribed-index semantics in the original hierarchy. -/
theorem fineSat_iff (F : StandardIndexEncoding.Input A) :
    StandardIndexedCertificate.FineSat (mask H e) F ↔
      ∃ g : Assignment (StandardIndexedCertificate.Var F) X,
        (∀ s t (x : StandardIndexedCertificate.Var F s) (y : StandardIndexedCertificate.Var F t),
          HierarchicalIndexTable.Fits H (HierarchicalIndexReindex.liftPattern H e
            (StandardIndexEncoding.compareIndices d x.down.val.2 y.down.val.2)) (g s x) (g t y)) ∧
        ∀ s t L a b (h : (⟨.inr ⟨s,t,L⟩,[a,b]⟩ : StandardIndexEncoding.InConstraint A) ∈ F),
          L (A.colour s t (g s (StandardIndexedCertificate.varOf F s a (StandardIndexedCertificate.left_mem h)))
            (g t (StandardIndexedCertificate.varOf F t b (StandardIndexedCertificate.right_mem h)))) = true := by
  constructor <;> rintro ⟨g,hg,hl⟩
  · exact ⟨g,fun s t x y => (HierarchicalIndexReindex.mask_iff H e (g s x) (g t y)).mp (hg s t x y),hl⟩
  · exact ⟨g,fun s t x y => (HierarchicalIndexReindex.mask_iff H e (g s x) (g t y)).mpr (hg s t x y),hl⟩

theorem native_reduction [Finite H.Rank]
    (available : ∀ n : H.Rank → Nat, (∀ k, 3 ≤ n k) →
      ∃ N : Model.{0,v,0} (copyLanguage (nativeScheme H n) A),
        ExactAge H (nativeScheme H n) N ∧
          ∃ f : RawCopyOp (A := A) H (nativeScheme H n), CopyLaws H N f) :
    PolyTimeReducible (StandardIndexEncoding.encInput A) (StandardIndexedCertificate.encoding A d)
      (StandardIndexedCertificate.problem (mask H e)) (StandardIndexedCertificate.target (mask H e)) ∧
    (∃ g : Domain H e → Domain H e → Domain H e → Domain H e,
      (∀ a b c, g a b c = a ∨ g a b c = b ∨ g a b c = c) ∧ StandardLeafTable.WNU3 g ∧
      CSP.HasPolymorphism StandardIndexedCertificate.arity (StandardIndexedCertificate.sem (mask H e))
        (StandardLeafTable.indexed g)) :=
  ⟨StandardIndexedCertificate.polyTimeReducible (mask H e) normal,native_wnu H e available⟩

theorem native_mem_P [Finite H.Rank] (hfinite : FineWNUCertificate.FiniteWNUTractability)
    (available : ∀ n : H.Rank → Nat, (∀ k, 3 ≤ n k) →
      ∃ N : Model.{0,v,0} (copyLanguage (nativeScheme H n) A),
        ExactAge H (nativeScheme H n) N ∧
          ∃ f : RawCopyOp (A := A) H (nativeScheme H n), CopyLaws H N f) :
    StandardIndexedCertificate.problem (mask H e) ∈ P (StandardIndexEncoding.encInput A) := by
  obtain ⟨hr,hw⟩ := native_reduction H e available
  exact hr.mem_P (hfinite (Domain H e) (StandardIndexedCertificate.Rel A d)
    StandardIndexedCertificate.arity (StandardIndexedCertificate.sem (mask H e))
    (StandardIndexedCertificate.encRel A d) hw)

end
end NspFormalization.StandardHierarchicalIndex
