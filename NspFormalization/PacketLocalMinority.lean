import NspFormalization.PacketSwaps
import NspFormalization.BooleanTerms
import NspFormalization.PPGadgets

namespace NspFormalization.PacketLocalMinority
open BooleanTerms

universe u v w
variable {I : Type u}

/-- The nonmonotone self-dual Boolean case generates parity. -/
theorem generated_minority_of_disjoint {f : Op I} (hi : Idempotent f)
    (hd : SelfDual f) {x y : I → Bool} (hxy : BooleanTerms.Disjoint x y)
    (hx : f x = true) (hy : f y = true) : Generated f (Fin 3) minority := by
  let m : I → Fin 3 := fun i => if x i then 0 else if y i then 1 else 2
  let g := minor f m
  have h0 : g (triple true false false) = true := by
    change f (fun i => triple true false false (m i)) = true
    have he : (fun i => triple true false false (m i)) = x := by
      funext i
      cases hxi : x i <;> cases hyi : y i <;> simp [m,hxi,hyi]
    rw [he,hx]
  have h1 : g (triple false true false) = true := by
    change f (fun i => triple false true false (m i)) = true
    have he : (fun i => triple false true false (m i)) = y := by
      funext i
      have h := hxy i
      cases hxi : x i <;> cases hyi : y i <;> simp_all [m]
    rw [he,hy]
  have hgi : Idempotent g := minor_idempotent hi m
  have hgd : SelfDual g := minor_selfDual hd m
  have hg : Generated f (Fin 3) g := generated_minor f m
  cases h2 : g (triple false false true)
  · have hm := hg.majority_of_two_winners hgi hgd h0 h1 h2
    let gs : Fin 3 → Op (Fin 3) := Fin.cases g (Fin.cases (minor g rot) (fun _ => minor g rotBack))
    have hgs (i : Fin 3) : Generated f (Fin 3) (gs i) := by
      rcases fin3_cases i with h | h | h <;> subst i
      · exact hg
      · exact hg.minor rot
      · exact hg.minor rotBack
    have ht := hm.subst gs hgs
    have he : (fun a => majority (fun i => gs i a)) = minority := by
      apply ternary_ext
      · exact ht.idempotent hi
      · exact minority_idempotent
      · intro a
        have hs (i : Fin 3) : gs i (neg a) = !(gs i a) := by
          rcases fin3_cases i with h | h | h <;> subst i
          · exact hgd a
          · exact (minor_selfDual hgd rot) a
          · exact (minor_selfDual hgd rotBack) a
        change majority (fun i => gs i (neg a)) = !(majority (fun i => gs i a))
        rw [show (fun i => gs i (neg a)) = neg (fun i => gs i a) from funext hs]
        exact majority_selfDual _
      · exact minority_selfDual
      · change majority (fun i => gs i (triple true false false)) = true
        change (g (triple true false false) && minor g rot (triple true false false) ||
          minor g rot (triple true false false) && minor g rotBack (triple true false false) ||
          minor g rotBack (triple true false false) && g (triple true false false)) = true
        rw [minor_rot,minor_rotBack,h0,h1,h2]
        rfl
      · change (g (triple false true false) && minor g rot (triple false true false) ||
          minor g rot (triple false true false) && minor g rotBack (triple false true false) ||
          minor g rotBack (triple false true false) && g (triple false true false)) = true
        rw [minor_rot,minor_rotBack,h0,h1,h2]
        rfl
      · change (g (triple false false true) && minor g rot (triple false false true) ||
          minor g rot (triple false false true) && minor g rotBack (triple false false true) ||
          minor g rotBack (triple false false true) && g (triple false false true)) = true
        rw [minor_rot,minor_rotBack,h0,h1,h2]
        rfl
    exact he ▸ ht
  · have he := ternary_ext hgi minority_idempotent hgd minority_selfDual h0 h1 h2
    exact he ▸ hg

open PacketSwaps BinaryExtraction OrderPlacement CoordinateCharts.Coordinate
variable {S : Type u} {X : S → Type v} {A : Palette S X} {s : S}
variable (P : Packet A s) (o : X s)

/-- Real representative of a phase, with the packet origin as false. -/
def rep (b : Bool) : X s := if b then P.mate o else o

theorem rep_domain (b : Bool) : P.Domain o (rep P o b) := by
  cases b <;> simp [rep,Packet.Domain]

theorem rep_mate (b : Bool) : P.mate (rep P o b) = rep P o (!b) := by
  cases b
  · rfl
  · exact P.involutive o

theorem rep_injective : Function.Injective (rep P o) := by
  intro a b h
  cases a <;> cases b <;> simp_all [rep,P.fixed_free,Ne.symm (P.fixed_free o)]

noncomputable def phase (x : X s) : Bool := by classical exact decide (x ≠ o)

theorem phase_rep (b : Bool) : phase o (rep P o b) = b := by
  classical
  cases b <;> simp [phase,rep,P.fixed_free]

theorem rep_phase {x : X s} (hx : P.Domain o x) : rep P o (phase o x) = x := by
  classical
  rcases hx with rfl | rfl <;> simp [phase,rep,P.fixed_free]

variable {n : Nat}

/-- The phase operation of an actual pinned list polymorphism. -/
noncomputable def rule (f : Operation X n) : Op (Fin n) :=
  fun b => phase o (f s (fun i => rep P o (b i)))

theorem packet_closed {f : Operation X n} (hf : ListPreserving A f)
    (hp : f s (diagonal o) = o) (x : Power X n s)
    (hx : ∀ i, P.Domain o (x i)) : P.Domain o (f s x) := by
  apply (P.domain_iff o _).mpr
  have h := (listPreserving_iff f).mp hf s s
    (fun c => c = A.identity s ∨ c = P.m) (diagonal o) x
    (fun r => (P.domain_iff o _).mp (hx r))
  rwa [hp] at h

theorem rule_reads {f : Operation X n} (hf : ListPreserving A f)
    (hp : f s (diagonal o) = o) (b : Fin n → Bool) :
    f s (fun i => rep P o (b i)) = rep P o (rule P o f b) :=
  (rep_phase P o (packet_closed P o hf hp _ (fun i => rep_domain P o (b i)))).symm

theorem rule_selfDual {f : Operation X n} (hf : ListPreserving A f)
    (hp : f s (diagonal o) = o) : SelfDual (rule P o f) := by
  intro b
  apply rep_injective P o
  rw [← rule_reads P o hf hp, ← rep_mate P o, ← rule_reads P o hf hp]
  have hm := (listPreserving_iff f).mp hf s s (fun c => c = P.m)
    (fun i => rep P o (b i)) (fun i => rep P o (neg b i)) (by
      intro i
      apply (P.reads _ _).mpr
      exact (rep_mate P o (b i)).symm)
  exact (P.reads _ _).mp hm

theorem rule_idempotent {f : Operation X n} (hf : ListPreserving A f)
    (hp : f s (diagonal o) = o) : Idempotent (rule P o f) := by
  intro b
  cases b
  · change phase o (f s (diagonal o)) = false
    rw [hp]
    exact phase_rep P o false
  · have h := rule_selfDual P o hf hp (fun _ => false)
    change rule P o f (fun _ => true) = !(phase o (f s (diagonal o))) at h
    rw [hp,show phase o o = false from phase_rep P o false] at h
    exact h

theorem rule_induces {f : Operation X n} (hf : ListPreserving A f)
    (hp : f s (diagonal o) = o) : Induces (P.code o) f (rule P o f) := by
  intro ts ht
  have hdom (i : Fin n) : P.Domain o (entry (ts i)) := ht i
  have hrep (i : Fin n) : rep P o (phase o (entry (ts i))) = entry (ts i) := rep_phase P o (hdom i)
  refine ⟨packet_closed P o hf hp _ hdom,?_⟩
  change phase o (f s (fun i => entry (ts i))) = phase o (f s (fun i => rep P o (phase o (entry (ts i)))))
  simp only [hrep]

/-- The Boolean minority term lifts without changing any frame pins. -/
theorem pinned_minority_of_disjoint {J : S → Type v} (g : Assignment J X)
    {f : Operation X n} (hf : ListPreserving A f) (hg : Pins g f)
    (hp : f s (diagonal o) = o) {x y : Fin n → Bool} (hxy : BooleanTerms.Disjoint x y)
    (hx : rule P o f x = true) (hy : rule P o f y = true) :
    ∃ F : Operation X 3, Pins g F ∧ ListPreserving A F ∧ Induces (P.code o) F minority := by
  exact (generated_minority_of_disjoint (rule_idempotent P o hf hp)
    (rule_selfDual P o hf hp) hxy hx hy).lift_code g (P.code o) hg hf (rule_induces P o hf hp)

section Obstruction

abbrev Slots (s : S) (k : Nat) := BooleanCode.Copies (RefSlot.{u,v} s) k

def point {k : Nat} (a : Assignment (Slots s k) X) (i : Fin k) : X s :=
  entry (BooleanCode.component a i)

def points {k : Nat} (x : Fin k → X s) : Assignment (Slots s k) X :=
  fun r i => unaryAssignment (x i.1) r i.2

@[simp] theorem point_points {k : Nat} (x : Fin k → X s) (i : Fin k) :
    point (points x) i = x i := rfl

/-- The three allowed pairs in one actual packet. -/
def Nand (a : Assignment (Slots s 2) X) : Prop :=
  (∀ i, P.Domain o (point a i)) ∧ (point a 0 = o ∨ point a 1 = o)

variable {J : S → Type v} (g : Assignment J X)

abbrev Frame := FrameAnd J (RefSlot.{u,v} s)

def frame : Assignment (Frame (J := J) (s := s)) X := withFrame g (unaryAssignment o)

theorem origin_pin {f : Operation X n} (hp : Pins (frame o g) f) :
    f s (diagonal o) = o := hp s (.inr ⟨⟨rfl⟩⟩)

theorem nand_invariant : FrameInvariant A (frame o g) (Nand P o) := by
  intro a ha t ht
  have ho : a.forward s o = o := ha s (.inr ⟨⟨rfl⟩⟩)
  have he (i : Fin 2) : point (fun r j => a.forward r (t r j)) i = a.forward s (point t i) := rfl
  refine ⟨?_,?_⟩
  · intro i
    rw [he,← ho]
    rcases ht.1 i with h | h
    · exact Or.inl (congrArg (a.forward s) h)
    · exact Or.inr ((congrArg (a.forward s) h).trans (P.mate_relabel a o))
  · rw [he,he,← ho]
    exact ht.2.imp (congrArg (a.forward s)) (congrArg (a.forward s))

theorem nand_nonempty : ∃ t, Nand P o t := by
  exact ⟨points (fun _ => o),fun _ => Or.inl rfl,Or.inl rfl⟩

/-- Absence of a pinned minority forces every pinned operation to
    preserve the actual three-pair relation. -/
theorem nand_preserved_of_no_minority
    (hno : ¬ ∃ F : Operation X 3, Pins (frame o g) F ∧ ListPreserving A F ∧
      Induces (P.code o) F minority)
    {f : Operation X n} (hp : Pins (frame o g) f) (hf : ListPreserving A f) :
    PreservesRelation f (Nand P o) := by
  classical
  intro ts ht
  have ho := origin_pin o g hp
  have hdom (i : Fin 2) (r : Fin n) : P.Domain o (point (ts r) i) := (ht r).1 i
  have hpoint (i : Fin 2) : point (evaluate (columns ts) f) i = f s (fun r => point (ts r) i) := rfl
  refine ⟨fun i => (hpoint i).symm ▸ packet_closed P o hf ho _ (hdom i),?_⟩
  let x (r : Fin n) := phase o (point (ts r) 0)
  let y (r : Fin n) := phase o (point (ts r) 1)
  have hxy : BooleanTerms.Disjoint x y := by
    intro r h
    rcases (ht r).2 with e | e
    · have h' : x r = false := by change phase o (point (ts r) 0) = false; rw [e]; exact phase_rep P o false
      rw [h'] at h
      exact Bool.noConfusion h.1
    · have h' : y r = false := by change phase o (point (ts r) 1) = false; rw [e]; exact phase_rep P o false
      rw [h'] at h
      exact Bool.noConfusion h.2
  by_contra hn
  push Not at hn
  have hread (i : Fin 2) : rule P o f (fun r => phase o (point (ts r) i)) =
      phase o (point (evaluate (columns ts) f) i) := by
    unfold rule
    rw [hpoint]
    apply congrArg (phase o)
    apply congrArg (f s)
    funext r
    exact rep_phase P o (hdom i r)
  have hx : rule P o f x = true := by
    rw [hread]
    exact decide_eq_true hn.1
  have hy : rule P o f y = true := by
    rw [hread]
    exact decide_eq_true hn.2
  exact hno (pinned_minority_of_disjoint P o (frame o g) hf hp ho hxy hx hy)

theorem nand_pp [Countable S] [∀ r, Countable (X r)] [∀ r t, Finite (A.Colour r t)]
    (hJ : FiniteFamily J) (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
    (hno : ¬ ∃ F : Operation X 3, Pins (frame o g) F ∧ ListPreserving A F ∧
      Induces (P.code o) F minority) :
    Nonempty (PPDefinition A (frame o g) (Nand P o)) := by
  apply finite_power_definition (frame o g) (hJ.sum (refSlot_finite s))
    (BooleanCode.copies_finite (refSlot_finite s) 2) hh (relocates_of_homogeneous hh)
    (Nand P o) (nand_invariant P o g) (nand_nonempty P o)
  intro n _ f hp hf
  exact nand_preserved_of_no_minority P o g hno hp hf

section NAE

variable {P o g}
variable (Q : PPDefinition A (frame o g) (Nand P o))

abbrev NAEVar := FrameAnd (RefSlot.{u,v} s) (FrameAnd (Slots s 3) Q.Var)

def anchor : NAEVar Q s := .inl ⟨⟨rfl⟩⟩
def terminal (i : Fin 3) : NAEVar Q s := .inr (.inl (i,⟨⟨rfl⟩⟩))
def privateVar (r : S) (x : Q.Var r) : NAEVar Q r := .inr (.inr x)
def originVar : NAEVar Q s := privateVar Q s (Q.frameVar s (.inr ⟨⟨rfl⟩⟩))
def nandVar (i : Fin 2) : NAEVar Q s := privateVar Q s (Q.terminalVar s (i,⟨⟨rfl⟩⟩))

def localAssignment (F : Assignment (NAEVar Q) X) : Assignment Q.Var X :=
  fun r j => F r (privateVar Q r j)

def frameConstraint (x y : Sigma (Frame (J := J) (s := s))) : BinaryConstraint A (NAEVar Q) where
  s := x.1
  t := y.1
  left := privateVar Q x.1 (Q.frameVar x.1 x.2)
  right := privateVar Q y.1 (Q.frameVar y.1 y.2)
  allowed c := c = A.colour x.1 y.1 (frame o g x.1 x.2) (frame o g y.1 y.2)

def guard (i : Fin 3) : BinaryConstraint A (NAEVar Q) :=
  ⟨s,s,anchor Q,terminal Q i,fun c => c = A.identity s ∨ c = P.m⟩

def links : List (BinaryConstraint A (NAEVar Q)) :=
  [BinaryConstraint.equality A s (originVar Q) (terminal Q 1),
    ⟨s,s,terminal Q 0,nandVar Q 0,fun c => c = P.m⟩,
    ⟨s,s,terminal Q 2,nandVar Q 1,fun c => c = P.m⟩]

def constraints (fs : List (Sigma (Frame (J := J) (s := s)))) : List (BinaryConstraint A (NAEVar Q)) :=
  (List.finRange 3).map (guard Q) ++ links Q ++
    fs.flatMap (fun x => fs.map (frameConstraint Q x)) ++
    Q.constraints.map (fun c => c.reindex (privateVar Q))

theorem constraints_iff (fs : List (Sigma (Frame (J := J) (s := s))))
    (hfs : ∀ x, x ∈ fs) (F : Assignment (NAEVar Q) X) :
    (∀ c ∈ constraints Q fs, c.Holds F) ↔
    (∀ i, P.Domain (F s (anchor Q)) (F s (terminal Q i))) ∧
    F s (originVar Q) = F s (terminal Q 1) ∧
    F s (nandVar Q 0) = P.mate (F s (terminal Q 0)) ∧
    F s (nandVar Q 1) = P.mate (F s (terminal Q 2)) ∧
    (∀ r t x y, A.colour r t (localAssignment Q F r (Q.frameVar r x))
      (localAssignment Q F t (Q.frameVar t y)) = A.colour r t (frame o g r x) (frame o g t y)) ∧
    (∀ c ∈ Q.constraints, c.Holds (localAssignment Q F)) := by
  simp only [constraints,List.forall_mem_append,List.forall_mem_map,List.mem_finRange,true_implies,
    List.forall_mem_flatMap]
  have hguard (i : Fin 3) : (guard Q i).Holds F ↔
      P.Domain (F s (anchor Q)) (F s (terminal Q i)) := (P.domain_iff _ _).symm
  have hlinks : (∀ c ∈ links Q, c.Holds F) ↔
      F s (originVar Q) = F s (terminal Q 1) ∧
      F s (nandVar Q 0) = P.mate (F s (terminal Q 0)) ∧
      F s (nandVar Q 1) = P.mate (F s (terminal Q 2)) := by
    simp only [links,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
      BinaryConstraint.equality_iff]
    simp only [BinaryConstraint.Holds]
    rw [P.reads,P.reads]
  constructor
  · rintro ⟨⟨⟨hd,hl⟩,hfr⟩,hc⟩
    obtain ⟨h1,h2,h3⟩ := hlinks.mp hl
    exact ⟨fun i => (hguard i).mp (hd i),h1,h2,h3,
      fun r t x y => hfr ⟨r,x⟩ (hfs _) ⟨t,y⟩ (hfs _),hc⟩
  · rintro ⟨hd,h1,h2,h3,hfr,hc⟩
    exact ⟨⟨⟨fun i => (hguard i).mpr (hd i),hlinks.mpr ⟨h1,h2,h3⟩⟩,
      fun x _ y _ => hfr x.1 y.1 x.2 y.2⟩,hc⟩

theorem domain_relabel (a : Relabelling A) {x y : X s} (h : P.Domain x y) :
    P.Domain (a.forward s x) (a.forward s y) := by
  rcases h with h | h
  · exact Or.inl (congrArg (a.forward s) h)
  · exact Or.inr ((congrArg (a.forward s) h).trans (P.mate_relabel a x))

theorem backward_preserves (a : Relabelling A) (r t : S) (x : X r) (y : X t) :
    A.colour r t (a.backward r x) (a.backward t y) = A.colour r t x y := by
  rw [← a.preserves r t (a.backward r x) (a.backward t y),a.forward_backward,a.forward_backward]

include Q in
/-- The parameter frame of the NAND definition is existential and may
    move with the middle argument. Only the common packet is pinned. -/
theorem nae_of_nand (hJ : FiniteFamily J)
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) :
    Nonempty (PPDefinition A (unaryAssignment.{u,v} o) (P.code o).NAERelation) := by
  classical
  obtain ⟨fs,hfs⟩ := hJ.sum (refSlot_finite s)
  refine ⟨{
    Var := NAEVar Q
    finite := (refSlot_finite s).sum ((BooleanCode.copies_finite (refSlot_finite s) 3).sum Q.finite)
    frameVar := fun _ j => .inl j
    terminalVar := fun _ j => .inr (.inl j)
    constraints := constraints Q fs
    correct := ?_ }⟩
  intro t
  rw [P.nae_iff o t]
  let x (i : Fin 3) := point t i
  constructor
  · rintro ⟨hd,hn⟩
    change x 0 ≠ x 1 ∨ x 2 ≠ x 1 at hn
    have hd' (i : Fin 3) : P.Domain o (x i) := hd i
    let z := x 1
    have hrel : (full A).EdgeTransitive := BinaryExtraction.full_edge_transitive hh
    obtain ⟨a,_,ha⟩ := hrel s s (z,z) (o,o)
      (((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm))
    have hz : a.forward s z = o := congrArg Prod.fst ha
    let v (i : Fin 2) := a.forward s (P.mate (x (if i = 0 then 0 else 2)))
    have hN : Nand P o (points v) := by
      refine ⟨?_,?_⟩
      · intro i
        rw [point_points,← hz]
        apply domain_relabel (P := P) a
        apply P.mate_domain
        exact P.two_points (hd' _) (hd' 1)
      · rcases hn with h | h
        · left
          have he : P.mate (x 0) = z := (P.mate_eq_iff_ne (hd' 0) (hd' 1)).mpr h
          change a.forward s (P.mate (x 0)) = o
          rw [he,hz]
        · right
          have he : P.mate (x 2) = z := (P.mate_eq_iff_ne (hd' 2) (hd' 1)).mpr h
          change a.forward s (P.mate (x 2)) = o
          rw [he,hz]
    obtain ⟨f,hf,ht,hc⟩ := (Q.correct (points v)).mp hN
    let F : Assignment (NAEVar Q) X := withFrame (unaryAssignment o)
      (withFrame t (fun r j => a.backward r (f r j)))
    refine ⟨F,fun _ _ => rfl,fun _ _ => rfl,?_⟩
    apply (constraints_iff Q fs hfs F).mpr
    have hO : F s (originVar Q) = z := by
      change a.backward s (f s (Q.frameVar s (.inr ⟨⟨rfl⟩⟩))) = z
      rw [hf,show frame o g s (.inr ⟨⟨rfl⟩⟩) = o from rfl,← hz,a.backward_forward]
    have hN' (i : Fin 2) : F s (nandVar Q i) = P.mate (x (if i = 0 then 0 else 2)) := by
      change a.backward s (f s (Q.terminalVar s (i,⟨⟨rfl⟩⟩))) = _
      rw [ht]
      change a.backward s (v i) = _
      exact a.backward_forward _ _
    refine ⟨hd',hO, hN' 0,hN' 1,?_,?_⟩
    · intro r t i j
      change A.colour r t (a.backward r (f r (Q.frameVar r i)))
        (a.backward t (f t (Q.frameVar t j))) = _
      rw [backward_preserves a,hf,hf]
    · intro c hm
      change c.allowed (A.colour c.s c.t (a.backward c.s (f c.s c.left))
        (a.backward c.t (f c.t c.right)))
      rw [backward_preserves a]
      exact hc c hm
  · rintro ⟨F,hF,ht,hc⟩
    obtain ⟨hd,h1,h2,h3,hframe,hconstraints⟩ := (constraints_iff Q fs hfs F).mp hc
    have ho : F s (anchor Q) = o := hF s ⟨⟨rfl⟩⟩
    have hx (i : Fin 3) : F s (terminal Q i) = x i := ht s (i,⟨⟨rfl⟩⟩)
    have hd' (i : Fin 3) : P.Domain o (x i) := by rw [← ho,← hx]; exact hd i
    obtain ⟨a,ha⟩ := (relocates_of_homogeneous hh) ⟨fs,hfs⟩
      (fun r i => localAssignment Q F r (Q.frameVar r i)) (frame o g) hframe
    let f : Assignment Q.Var X := fun r j => a.forward r (localAssignment Q F r j)
    let t' : Assignment (Slots s 2) X := fun r j => f r (Q.terminalVar r j)
    have hN : Nand P o t' := (Q.correct t').mpr
      ⟨f,ha,fun _ _ => rfl,fun c hc => c.relabel_holds (localAssignment Q F) a (hconstraints c hc)⟩
    have hz : a.forward s (x 1) = o := by
      have hh' := ha s (.inr ⟨⟨rfl⟩⟩)
      change a.forward s (F s (originVar Q)) = o at hh'
      rwa [h1,hx] at hh'
    have h0 : point t' 0 = a.forward s (P.mate (x 0)) := by
      change a.forward s (F s (nandVar Q 0)) = _
      rw [h2,hx]
    have h2' : point t' 1 = a.forward s (P.mate (x 2)) := by
      change a.forward s (F s (nandVar Q 1)) = _
      rw [h3,hx]
    refine ⟨hd',?_⟩
    rcases hN.2 with he | he
    · left
      rw [h0,← hz] at he
      have he' : P.mate (x 0) = x 1 := by
        simpa only [a.backward_forward] using congrArg (a.backward s) he
      exact (P.mate_eq_iff_ne (hd' 0) (hd' 1)).mp he'
    · right
      rw [h2',← hz] at he
      have he' : P.mate (x 2) = x 1 := by
        simpa only [a.backward_forward] using congrArg (a.backward s) he
      exact (P.mate_eq_iff_ne (hd' 2) (hd' 1)).mp he'

end NAE

/-- The local phase operation is an actual pinned list polymorphism,
    obtained solely from absence of a finite real NAE obstruction. -/
theorem pinned_minority [Countable S] [∀ r, Countable (X r)] [∀ r t, Finite (A.Colour r t)]
    (hJ : FiniteFamily J) (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
    (hno : ¬ HasNAEObstruction A) :
    ∃ F : Operation X 3, Pins (frame o g) F ∧ ListPreserving A F ∧
      Induces (P.code o) F minority := by
  by_contra hn
  obtain ⟨Q⟩ := nand_pp P o g hJ hh hn
  exact hno ⟨_,_,unaryAssignment o,refSlot_finite s,refSlot_finite s,
    P.code o,nae_of_nand Q hJ hh⟩

end Obstruction

end NspFormalization.PacketLocalMinority
