import NspFormalization.FineCertificateRestriction
import NspFormalization.FineTableWNUBridge

namespace NspFormalization.FineWNUCertificate
noncomputable section
open Cslib.Logic.PL Cslib.Complexity PairTerms
open FineCertificateRestriction (Domain)
open FineTableWNUBridge (Colour)
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

/-- Treat the unused value as a separate one-point sort. -/
abbrev Fibre (A : Palette S X) : Option (S × S) → Type
  | none => Unit
  | some p => Colour A p

def tag (s t : S) (c : Colour A (s,t)) : Domain A :=
  ⟨StandardCertificate.tag A s t c.val, by
    obtain ⟨⟨x,y⟩,h⟩ := c.property
    exact ⟨x,y,h⟩⟩

@[simp] theorem tag_val (s t : S) (c : Colour A (s,t)) :
    (tag s t c).val = StandardCertificate.tag A s t c.val := rfl

def toDomain : (Sigma (Fibre A)) → Domain A
  | ⟨none,_⟩ => FineCertificateRestriction.dummy A
  | ⟨some (s,t),c⟩ => tag s t c

def fromDomain (d : Domain A) : Sigma (Fibre A) := by
  rcases d with ⟨d,h⟩
  cases d with
  | none => exact ⟨none,()⟩
  | some d =>
    rcases d with ⟨s,t,c⟩
    exact ⟨some (s,t),⟨c,by
      obtain ⟨x,y,hxy⟩ := h
      exact ⟨(x,y),hxy⟩⟩⟩

@[simp] theorem to_from (d : Domain A) : toDomain (fromDomain d) = d := by
  rcases d with ⟨d,h⟩
  cases d with
  | none => rfl
  | some d => rcases d with ⟨s,t,c⟩; rfl

@[simp] theorem from_to (a : Sigma (Fibre A)) : fromDomain (toDomain a) = a := by
  rcases a with ⟨a,c⟩
  cases a with
  | none => cases c; rfl
  | some p => rcases p with ⟨s,t⟩; rfl

@[simp] theorem from_tag (s t : S) (c : Colour A (s,t)) :
    fromDomain (tag s t c) = ⟨some (s,t),c⟩ := rfl

def withDummy (f : Op3 (Colour A)) : Op3 (Fibre A)
  | none => fun _ _ _ => ()
  | some p => f p

theorem withDummy_conservative {f : Op3 (Colour A)} (hf : Conservative f) :
    Conservative (withDummy f) := by
  intro p a b c
  cases p with
  | none => cases a; exact Or.inl rfl
  | some p => exact hf p a b c

theorem withDummy_wnu {f : Op3 (Colour A)} (hf : WNU f) : WNU (withDummy f) := by
  intro p a b
  cases p with
  | none => cases a; cases b; exact ⟨rfl,rfl,rfl⟩
  | some p => exact hf p a b

def op (f : Op3 (Colour A)) (a b c : Domain A) : Domain A :=
  toDomain (StandardLeafTable.extend (withDummy f) (fromDomain a) (fromDomain b) (fromDomain c))

@[simp] theorem op_tag (f : Op3 (Colour A)) (s t : S) (a b c : Colour A (s,t)) :
    op f (tag s t a) (tag s t b) (tag s t c) = tag s t (f (s,t) a b c) := by
  simp [op,withDummy,toDomain]

theorem op_conservative {f : Op3 (Colour A)} (hf : Conservative f) (a b c : Domain A) :
    op f a b c = a ∨ op f a b c = b ∨ op f a b c = c := by
  rcases StandardLeafTable.extend_conservative (withDummy_conservative hf)
    (fromDomain a) (fromDomain b) (fromDomain c) with h | h | h
  · exact Or.inl (by simp [op,h])
  · exact Or.inr (Or.inl (by simp [op,h]))
  · exact Or.inr (Or.inr (by simp [op,h]))

theorem op_wnu {f : Op3 (Colour A)} (hf : WNU f) : StandardLeafTable.WNU3 (op f) := by
  intro a b
  obtain ⟨h0,h1,h2⟩ := StandardLeafTable.extend_wnu (withDummy_wnu hf) (fromDomain a) (fromDomain b)
  exact ⟨by simpa only [op,to_from] using congrArg toDomain h0,
    congrArg toDomain h1,congrArg toDomain h2⟩

/-- Every recognized tag can be read as an actual colour, even in an empty sort. -/
theorem tag_read {s t : S} {c : A.Colour s t} (d : Domain A)
    (h : d.val = StandardCertificate.tag A s t c) :
    ∃ a : Colour A (s,t), a.val = c ∧ d = tag s t a := by
  have hr := d.property
  rw [h] at hr
  obtain ⟨x,y,hxy⟩ := hr
  let a : Colour A (s,t) := ⟨c,⟨(x,y),hxy⟩⟩
  exact ⟨a,rfl,Subtype.ext h⟩

theorem relation_iff (r : StandardCertificate.Rel A)
    (x : Fin (StandardCertificate.arity A r) → Domain A) :
    x ∈ CSP.relation (StandardCertificate.arity A) (FineCertificateRestriction.sem A) r ↔
    StandardCertificate.Holds A r (List.ofFn (fun i => (x i).val)) := by
  change StandardCertificate.sem A r ((List.ofFn x).map Subtype.val) = true ↔ _
  rw [StandardCertificate.sem_iff,List.map_ofFn]
  rfl

/-- The conservative operation preserves every unary relation regardless of its mask. -/
theorem unary_preserves {f : Op3 (Colour A)} (hf : Conservative f)
    (r : StandardCertificate.Rel A) (hr : StandardCertificate.arity A r = 1)
    (a : Fin 3 → Fin (StandardCertificate.arity A r) → Domain A)
    (ha : ∀ i, a i ∈ CSP.relation (StandardCertificate.arity A) (FineCertificateRestriction.sem A) r) :
    (fun k => StandardLeafTable.indexed (op f) (fun i => a i k)) ∈
      CSP.relation (StandardCertificate.arity A) (FineCertificateRestriction.sem A) r := by
  let k₀ : Fin (StandardCertificate.arity A r) := ⟨0,by omega⟩
  have he (k : Fin (StandardCertificate.arity A r)) : k = k₀ := by
    apply Fin.ext
    have := k.isLt
    dsimp [k₀]
    omega
  rcases op_conservative hf (a 0 k₀) (a 1 k₀) (a 2 k₀) with h | h | h
  · have eq : (fun k => StandardLeafTable.indexed (op f) (fun i => a i k)) = a 0 := by
      funext k; rw [he k]; exact h
    rw [eq]; exact ha 0
  · have eq : (fun k => StandardLeafTable.indexed (op f) (fun i => a i k)) = a 1 := by
      funext k; rw [he k]; exact h
    rw [eq]; exact ha 1
  · have eq : (fun k => StandardLeafTable.indexed (op f) (fun i => a i k)) = a 2 := by
      funext k; rw [he k]; exact h
    rw [eq]; exact ha 2

/-- Read the native converse constraint as a typed actual-colour tuple. -/
theorem conv_read (s t : S) (x : Fin 2 → Domain A)
    (h : x ∈ CSP.relation (StandardCertificate.arity A) (FineCertificateRestriction.sem A)
      (StandardCertificate.converse A s t)) :
    ∃ (a : Colour A (s,t)) (b : Colour A (t,s)),
      x 0 = tag s t a ∧ x 1 = tag t s b ∧ b.val = A.converse s t a.val := by
  have hh := (relation_iff (StandardCertificate.converse A s t) x).mp h
  simp only [StandardCertificate.converse,StandardCertificate.Holds] at hh
  obtain ⟨c,hc,hd⟩ := hh
  obtain ⟨a,ha,ha'⟩ := tag_read (x 0) hc
  obtain ⟨b,hb,hb'⟩ := tag_read (x 1) hd
  exact ⟨a,b,ha',hb',hb.trans (congrArg (A.converse s t) ha.symm)⟩

theorem conv_write (s t : S) (x : Fin 2 → Domain A)
    (a : Colour A (s,t)) (b : Colour A (t,s))
    (ha : x 0 = tag s t a) (hb : x 1 = tag t s b)
    (h : b.val = A.converse s t a.val) :
    x ∈ CSP.relation (StandardCertificate.arity A) (FineCertificateRestriction.sem A)
      (StandardCertificate.converse A s t) := by
  apply (relation_iff (StandardCertificate.converse A s t) x).mpr
  simp only [StandardCertificate.converse,StandardCertificate.Holds]
  exact ⟨a.val,congrArg Subtype.val ha,(congrArg Subtype.val hb).trans (congrArg (StandardCertificate.tag A t s) h)⟩

theorem conv_preserves (f : Poly (FineTableWNUBridge.table A)) (s t : S)
    (x : Fin 3 → Fin 2 → Domain A)
    (hx : ∀ i, x i ∈ CSP.relation (StandardCertificate.arity A) (FineCertificateRestriction.sem A)
      (StandardCertificate.converse A s t)) :
    (fun k => StandardLeafTable.indexed (op f.op) (fun i => x i k)) ∈
      CSP.relation (StandardCertificate.arity A) (FineCertificateRestriction.sem A)
      (StandardCertificate.converse A s t) := by
  classical
  choose a b ha hb he using fun i => conv_read s t (x i) (hx i)
  let row (i : Fin 3) : (j : Fin 2) → Colour A (FineTableWNUBridge.sort (A := A) (.conv s t) j) :=
    Fin.cases (motive := fun j => Colour A (FineTableWNUBridge.sort (A := A) (.conv s t) j))
      (a i) (fun _ => b i)
  have hrow (i : Fin 3) : (FineTableWNUBridge.table A).holds (.conv s t) (row i) := he i
  have h := f.preserves (.conv s t) (row 0) (row 1) (row 2) (hrow 0) (hrow 1) (hrow 2)
  apply conv_write s t _ (f.op (s,t) (a 0) (a 1) (a 2)) (f.op (t,s) (b 0) (b 1) (b 2))
  · simp only [StandardLeafTable.indexed,ha,op_tag]
  · simp only [StandardLeafTable.indexed,hb,op_tag]
  · exact h

/-- Read the native triangle constraint into the same actual joint triangle relation. -/
theorem tri_read (s t u : S) (x : Fin 3 → Domain A)
    (h : x ∈ CSP.relation (StandardCertificate.arity A) (FineCertificateRestriction.sem A)
      (StandardCertificate.triangle A s t u)) :
    ∃ (a : Colour A (s,t)) (b : Colour A (t,u)) (c : Colour A (s,u)),
      x 0 = tag s t a ∧ x 1 = tag t u b ∧ x 2 = tag s u c ∧
      Triangle A s t u a.val b.val c.val := by
  have hh := (relation_iff (StandardCertificate.triangle A s t u) x).mp h
  simp only [StandardCertificate.triangle,StandardCertificate.Holds] at hh
  obtain ⟨p,q,r,hpq,hqr,hpr⟩ := hh
  refine ⟨FineTableWNUBridge.actual A (p,q),FineTableWNUBridge.actual A (q,r),
    FineTableWNUBridge.actual A (p,r),Subtype.ext hpq,Subtype.ext hqr,Subtype.ext hpr,?_⟩
  exact ⟨p,q,r,rfl,rfl,rfl⟩

theorem tri_write (s t u : S) (x : Fin 3 → Domain A)
    (a : Colour A (s,t)) (b : Colour A (t,u)) (c : Colour A (s,u))
    (ha : x 0 = tag s t a) (hb : x 1 = tag t u b) (hc : x 2 = tag s u c)
    (h : Triangle A s t u a.val b.val c.val) :
    x ∈ CSP.relation (StandardCertificate.arity A) (FineCertificateRestriction.sem A)
      (StandardCertificate.triangle A s t u) := by
  apply (relation_iff (StandardCertificate.triangle A s t u) x).mpr
  simp only [StandardCertificate.triangle,StandardCertificate.Holds]
  obtain ⟨p,q,r,hpq,hqr,hpr⟩ := h
  exact ⟨p,q,r,(congrArg Subtype.val ha).trans (congrArg (StandardCertificate.tag A s t) hpq.symm),
    (congrArg Subtype.val hb).trans (congrArg (StandardCertificate.tag A t u) hqr.symm),
    (congrArg Subtype.val hc).trans (congrArg (StandardCertificate.tag A s u) hpr.symm)⟩

theorem tri_preserves (f : Poly (FineTableWNUBridge.table A)) (s t u : S)
    (x : Fin 3 → Fin 3 → Domain A)
    (hx : ∀ i, x i ∈ CSP.relation (StandardCertificate.arity A) (FineCertificateRestriction.sem A)
      (StandardCertificate.triangle A s t u)) :
    (fun k => StandardLeafTable.indexed (op f.op) (fun i => x i k)) ∈
      CSP.relation (StandardCertificate.arity A) (FineCertificateRestriction.sem A)
      (StandardCertificate.triangle A s t u) := by
  classical
  choose a b c ha hb hc he using fun i => tri_read s t u (x i) (hx i)
  let row (i : Fin 3) : (j : Fin 3) → Colour A (FineTableWNUBridge.sort (A := A) (.tri s t u) j) :=
    Fin.cases (motive := fun j => Colour A (FineTableWNUBridge.sort (A := A) (.tri s t u) j))
      (a i) (Fin.cases (b i) (fun _ => c i))
  have hrow (i : Fin 3) : (FineTableWNUBridge.table A).holds (.tri s t u) (row i) := he i
  have h := f.preserves (.tri s t u) (row 0) (row 1) (row 2) (hrow 0) (hrow 1) (hrow 2)
  apply tri_write s t u _ (f.op (s,t) (a 0) (a 1) (a 2)) (f.op (t,u) (b 0) (b 1) (b 2))
    (f.op (s,u) (c 0) (c 1) (c 2))
  · simp only [StandardLeafTable.indexed,ha,op_tag]
  · simp only [StandardLeafTable.indexed,hb,op_tag]
  · simp only [StandardLeafTable.indexed,hc,op_tag]
  · exact h

/-- Every symbol of the existing native compiler is covered, including the
    false nullary relation. -/
theorem op_preserves (f : Poly (FineTableWNUBridge.table A)) :
    CSP.HasPolymorphism (StandardCertificate.arity A) (FineCertificateRestriction.sem A)
      (StandardLeafTable.indexed (op f.op)) := by
  intro r a ha
  rcases r with r | (s | (⟨s,t⟩ | (⟨s,t,u⟩ | r)))
  · exact unary_preserves f.conservative _ rfl a ha
  · exact unary_preserves f.conservative _ rfl a ha
  · exact conv_preserves f s t a ha
  · exact tri_preserves f s t u a ha
  · have h := (relation_iff (.inr (.inr (.inr (.inr r)))) (a 0)).mp (ha 0)
    simp [StandardCertificate.Holds] at h

/-- Native finite-domain WNU on precisely the certificate target. -/
theorem standard_wnu (h : ∃ f : Poly (FineTableWNUBridge.table A), WNU f.op) :
    ∃ g : Domain A → Domain A → Domain A → Domain A,
      (∀ a b c, g a b c = a ∨ g a b c = b ∨ g a b c = c) ∧
      StandardLeafTable.WNU3 g ∧
      CSP.HasPolymorphism (StandardCertificate.arity A) (FineCertificateRestriction.sem A)
        (StandardLeafTable.indexed g) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨op f.op,op_conservative f.conservative,op_wnu hf,op_preserves f⟩

/-- The remaining finite algebraic tractability input, expressed using the
    standard exact-arity CSP and native complexity classes. -/
def FiniteWNUTractability : Prop :=
  ∀ (D R : Type) [Finite D] [Nonempty D] [Finite R]
    (arity : R → Nat) (sem : R → List D → Bool) (enc : R ↪ List Bool),
    (∃ g : D → D → D → D,
      (∀ a b c, g a b c = a ∨ g a b c = b ∨ g a b c = c) ∧
      StandardLeafTable.WNU3 g ∧ CSP.HasPolymorphism arity sem (StandardLeafTable.indexed g)) →
    ExactCSPSAT D arity sem ∈ P (encCSP enc Cslib.Encoding.encNat)

section Native
open NativeSiteRecurrence
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hre : RecurrentRanks A)
include hn hh hre

theorem native_wnu (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)) :
    ∃ g : Domain A → Domain A → Domain A → Domain A,
      (∀ a b c, g a b c = a ∨ g a b c = b ∨ g a b c = c) ∧
      StandardLeafTable.WNU3 g ∧
      CSP.HasPolymorphism (StandardCertificate.arity A) (FineCertificateRestriction.sem A)
        (StandardLeafTable.indexed g) :=
  standard_wnu (FineTableWNUBridge.native_common_wnu hn hh hno hre)

/-- The actual recurrent template reduces to a finite conservative WNU CSP. -/
theorem native_reduction (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)) :
    PolyTimeReducible (StandardNetwork.encoding A) (StandardCertificate.encoding A)
        (StandardNetwork.problem A) (FineCertificateRestriction.problem A) ∧
    (∃ g : Domain A → Domain A → Domain A → Domain A,
      (∀ a b c, g a b c = a ∨ g a b c = b ∨ g a b c = c) ∧
      StandardLeafTable.WNU3 g ∧
      CSP.HasPolymorphism (StandardCertificate.arity A) (FineCertificateRestriction.sem A)
        (StandardLeafTable.indexed g)) :=
  ⟨FineCertificateRestriction.polyTimeReducible hn,native_wnu hn hh hre hno⟩

/-- Conditional only on the stated finite algebraic theorem and the recurrent
    structural hypotheses, with the actual polynomial compiler. -/
theorem native_mem_P (hfinite : FiniteWNUTractability)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)) :
    StandardNetwork.problem A ∈ P (StandardNetwork.encoding A) := by
  obtain ⟨hred,hw⟩ := native_reduction hn hh hre hno
  exact hred.mem_P (hfinite (Domain A) (StandardCertificate.Rel A)
    (StandardCertificate.arity A) (FineCertificateRestriction.sem A) (StandardCertificate.encRel A) hw)

theorem native_dichotomy (hfinite : FiniteWNUTractability) :
    StandardNetwork.problem A ∈ P (StandardNetwork.encoding A) ∨
    NPComplete (StandardNetwork.encoding A) (StandardNetwork.problem A) := by
  classical
  by_cases h : NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)
  · exact Or.inr ⟨StandardCertificateTime.mem_NP A hn,h⟩
  · exact Or.inl (native_mem_P hn hh hre hfinite h)

end Native
end
end NspFormalization.FineWNUCertificate
