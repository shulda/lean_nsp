import NspFormalization.FinitePower

namespace NspFormalization

universe u v w i j
variable {S : Type u} {X : S → Type v} {A : Palette S X}
variable {J : S → Type j} {V : S → Type i}

/-- The Boolean code is represented by real sorted tuples. Its bit is only
    required to have its intended meaning on the domain. -/
structure BooleanCode (X : S → Type v) (V : S → Type i) where
  domain : Assignment V X → Prop
  bit : Assignment V X → Bool
  onto : ∀ b : Bool, ∃ t, domain t ∧ bit t = b

namespace BooleanCode

variable (C : BooleanCode X V)

def Invariant (A : Palette S X) (g : Assignment J X) : Prop :=
  ∀ a : Relabelling A, (∀ s x, a.forward s (g s x) = g s x) →
    ∀ t, C.domain t →
      C.domain (fun s x => a.forward s (t s x)) ∧ C.bit (fun s x => a.forward s (t s x)) = C.bit t

/-- The projection coordinate must be uniform over all tuples of codewords. -/
def ProjectionAction {n : Nat} (f : Operation X n) : Prop :=
  ∃ r : Fin n, ∀ ts : Fin n → Assignment V X, (∀ k, C.domain (ts k)) →
    C.domain (evaluate (columns ts) f) ∧ C.bit (evaluate (columns ts) f) = C.bit (ts r)

abbrev Copies (V : S → Type i) (n : Nat) := fun s : S => Fin n × V s

theorem copies_finite (hV : FiniteFamily V) (n : Nat) : FiniteFamily (Copies V n) := by
  obtain ⟨xs,hxs⟩ := hV
  refine ⟨xs.flatMap (fun x => (List.finRange n).map fun r => ⟨x.1,r,x.2⟩), ?_⟩
  rintro ⟨s,r,x⟩
  exact List.mem_flatMap.mpr ⟨⟨s,x⟩, hxs _, List.mem_map.mpr ⟨r,List.mem_finRange r,rfl⟩⟩

def component {n : Nat} (t : Assignment (Copies V n) X) (r : Fin n) : Assignment V X :=
  fun s x => t s (r,x)

def NotAllEqual (b : Fin 3 → Bool) : Prop := ∃ r k, b r ≠ b k

def NAERelation (t : Assignment (Copies V 3) X) : Prop :=
  (∀ r, C.domain (component t r)) ∧ NotAllEqual (fun r => C.bit (component t r))

theorem nae_nonempty : ∃ t, C.NAERelation t := by
  obtain ⟨a,ha,hab⟩ := C.onto false
  obtain ⟨b,hb,hbb⟩ := C.onto true
  let t : Assignment (Copies V 3) X := fun s p => if p.1 = 0 then a s p.2 else b s p.2
  have atZero : component t 0 = a := by funext s x; simp [component,t]
  have atOther (r : Fin 3) (hr : r ≠ 0) : component t r = b := by funext s x; simp [component,t,hr]
  refine ⟨t, ?_, ?_⟩
  · intro r
    by_cases h : r = 0
    · rw [h,atZero]; exact ha
    · rw [atOther r h]; exact hb
  · refine ⟨0,1,?_⟩
    change C.bit (component t 0) ≠ C.bit (component t 1)
    rw [atZero,atOther 1 (by decide),hab,hbb]
    decide

theorem nae_invariant (g : Assignment J X) (hC : C.Invariant A g) : FrameInvariant A g C.NAERelation := by
  intro a ha t ht
  have h (r : Fin 3) := hC a ha (component t r) (ht.1 r)
  refine ⟨fun r => (h r).1, ?_⟩
  obtain ⟨r,k,hrk⟩ := ht.2
  refine ⟨r,k,?_⟩
  change C.bit (fun s x => a.forward s (component t r s x)) ≠ C.bit (fun s x => a.forward s (component t k s x))
  rw [(h r).2,(h k).2]
  exact hrk

theorem nae_preserved {n : Nat} {f : Operation X n} (hf : C.ProjectionAction f) : PreservesRelation f C.NAERelation := by
  obtain ⟨p,hp⟩ := hf
  intro ts hts
  have h (r : Fin 3) := hp (fun k => component (ts k) r) (fun k => (hts k).1 r)
  refine ⟨fun r => (h r).1, ?_⟩
  obtain ⟨r,k,hrk⟩ := (hts p).2
  refine ⟨r,k,?_⟩
  change C.bit (evaluate (columns (fun q => component (ts q) r)) f) ≠
    C.bit (evaluate (columns (fun q => component (ts q) k)) f)
  rw [(h r).2,(h k).2]
  exact hrk

/-- A projection-only action on an invariant two-valued code yields a finite
    pp definition of Boolean NAE on three copies of that real code. -/
theorem nae_pp [Countable S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (g : Assignment J X) (hJ : FiniteFamily J) (hV : FiniteFamily V)
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
    (hhF : Relocates A (FrameAnd J (Copies V 3))) (hC : C.Invariant A g)
    (hproj : ∀ n : Nat, 0 < n → ∀ f : Operation X n, Pins g f → ListPreserving A f → C.ProjectionAction f) :
    Nonempty (PPDefinition A g C.NAERelation) := by
  apply finite_power_definition g hJ (copies_finite hV 3) hh hhF C.NAERelation
    (C.nae_invariant g hC) C.nae_nonempty
  intro n hn f hp hf
  exact C.nae_preserved (hproj n hn f hp hf)

/-- Semantic reduction of NAE instances to the real code relation. Repeated
    variables are allowed; each variable has one common real tuple. -/
theorem nae_instance_iff {B : Type j} (clauses : List (Fin 3 → B)) :
    (∃ bits : B → Bool, ∀ c ∈ clauses, NotAllEqual (fun r => bits (c r))) ↔
    (∃ real : B → Assignment V X, ∀ c ∈ clauses, C.NAERelation (fun s p => real (c p.1) s p.2)) := by
  classical
  constructor
  · rintro ⟨bits,hbits⟩
    let rep (b : Bool) : Assignment V X := Classical.choose (C.onto b)
    have hrep (b : Bool) := Classical.choose_spec (C.onto b)
    refine ⟨fun b => rep (bits b), ?_⟩
    intro c hc
    refine ⟨fun r => (hrep (bits (c r))).1, ?_⟩
    obtain ⟨r,k,hrk⟩ := hbits c hc
    refine ⟨r,k,?_⟩
    change C.bit (rep (bits (c r))) ≠ C.bit (rep (bits (c k)))
    rwa [(hrep _).2,(hrep _).2]
  · rintro ⟨real,hreal⟩
    refine ⟨fun b => C.bit (real b), ?_⟩
    intro c hc
    exact (hreal c hc).2

end BooleanCode
end NspFormalization
