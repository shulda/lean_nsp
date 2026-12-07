import NspFormalization.SupportBooleanCode
import NspFormalization.UnpinnedCompactness

namespace NspFormalization.SimultaneousBooleanTerms
open BooleanTerms RelativeOperations
universe u v w i j

/-- The four possible cyclic idempotent ternary tables on two elements. -/
inductive Kind where
  | meet | join | maj | min
  deriving DecidableEq

def Kind.op : Kind → Op (Fin 3)
  | .meet => meet3
  | .join => join3
  | .maj => majority
  | .min => minority

theorem Kind.idempotent (k : Kind) : Idempotent k.op := by
  intro b
  cases k <;> cases b <;> rfl

theorem Kind.cyclic (k : Kind) : Cyclic k.op := by
  cases k
  · exact meet3_cyclic
  · exact join3_cyclic
  · exact majority_cyclic
  · exact minority_cyclic

/-- No self-duality assumption: a cyclic table is determined by its values
    at Hamming weights one and two. -/
theorem cyclic_kind (f : Op (Fin 3)) (hi : Idempotent f) (hc : Cyclic f) :
    ∃ k : Kind, f = k.op := by
  have h000 : f (triple false false false) = false := by rw [triple_same,hi]
  have h111 : f (triple true true true) = true := by rw [triple_same,hi]
  have h010 : f (triple false true false) = f (triple true false false) := hc _ _ _
  have h001 : f (triple false false true) = f (triple true false false) :=
    (hc false false true).trans h010
  have h101 : f (triple true false true) = f (triple true true false) :=
    (hc true false true).trans (hc false true true)
  have h011 : f (triple false true true) = f (triple true true false) := hc _ _ _
  cases h1 : f (triple true false false) <;> cases h2 : f (triple true true false)
  · refine ⟨.meet,?_⟩
    funext x
    rw [← triple_eta x]
    generalize x 0 = a, x 1 = b, x 2 = c
    cases a <;> cases b <;> cases c <;> simp only [h000,h111,h010,h001,h101,h011,h1,h2] <;> rfl
  · refine ⟨.maj,?_⟩
    funext x
    rw [← triple_eta x]
    generalize x 0 = a, x 1 = b, x 2 = c
    cases a <;> cases b <;> cases c <;> simp only [h000,h111,h010,h001,h101,h011,h1,h2] <;> rfl
  · refine ⟨.min,?_⟩
    funext x
    rw [← triple_eta x]
    generalize x 0 = a, x 1 = b, x 2 = c
    cases a <;> cases b <;> cases c <;> simp only [h000,h111,h010,h001,h101,h011,h1,h2] <;> rfl
  · refine ⟨.join,?_⟩
    funext x
    rw [← triple_eta x]
    generalize x 0 = a, x 1 = b, x 2 = c
    cases a <;> cases b <;> cases c <;> simp only [h000,h111,h010,h001,h101,h011,h1,h2] <;> rfl

/-- The same finite term is evaluated in two operations in opposite orders. -/
inductive Term where
  | var (i : Fin 3)
  | app (s : Bool) (x y z : Term)

def Term.eval (f g : Op (Fin 3)) : Term → Op (Fin 3)
  | .var i => fun x => x i
  | .app s a b c => fun x => (if s then g else f)
      (triple (a.eval f g x) (b.eval f g x) (c.eval f g x))

private def x : Term := .var 0
private def y : Term := .var 1
private def z : Term := .var 2
private def minor2 (s : Bool) (last : Bool) (a b : Term) : Term :=
  if last then .app s a b b else .app s a a b

private def dualMeetJoin (s : Bool) : Term :=
  let H := minor2 s false
  let K := minor2 (!s) false
  K (K (H x y) (H y z)) (H z x)

private def semiOther (s last : Bool) : Term :=
  let H := minor2 s last
  let K := minor2 (!s) last
  let B (a b : Term) := H (K a b) (K b a)
  B (B x y) z

private def majMin (s : Bool) : Term :=
  let B (a b c : Term) := .app s a b (.app (!s) a b c)
  B x y (B x y z)

/-- A concrete term equalizing all pairs of cyclic tables. Its first
    operation symbol has table k at one fibre and l at the other. -/
def equalizer : Kind → Kind → Term
  | .meet, .meet => .app false x y z
  | .join, .join => .app false x y z
  | .maj, .maj => .app false x y z
  | .min, .min => .app false x y z
  | .meet, .join => dualMeetJoin false
  | .join, .meet => dualMeetJoin true
  | .meet, .maj => semiOther false false
  | .maj, .meet => semiOther true false
  | .meet, .min => semiOther false true
  | .min, .meet => semiOther true true
  | .join, .maj => semiOther false false
  | .maj, .join => semiOther true false
  | .join, .min => semiOther false true
  | .min, .join => semiOther true true
  | .maj, .min => majMin false
  | .min, .maj => majMin true

def target : Kind → Kind → Kind
  | .meet, .meet | .meet, .maj | .maj, .meet | .meet, .min | .min, .meet => .meet
  | .join, .join | .join, .maj | .maj, .join | .join, .min | .min, .join => .join
  | .min, .min => .min
  | _, _ => .maj

/-- All sixteen ordered pairs of tables, on all eight Boolean triples,
    have the displayed identical evaluation. This checks the actual terms. -/
theorem equalizer_correct (k l : Kind) :
    (equalizer k l).eval k.op l.op = (target k l).op ∧
    (equalizer k l).eval l.op k.op = (target k l).op := by
  constructor <;> funext input <;> rw [← triple_eta input] <;>
    generalize input 0 = a, input 1 = b, input 2 = c <;>
    cases k <;> cases l <;> cases a <;> cases b <;> cases c <;> rfl

section Joint
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {V : S → Type i} {W : S → Type j}
variable (K : AmbientClone A) (C : BooleanCode X V) (D : BooleanCode X W)

/-- Both evaluations are witnessed by ONE actual operation of the selected
    clone. In particular there is no product of unrelated witnesses. -/
def Joint {n : Nat} (f g : Op (Fin n)) : Prop :=
  ∃ F : Operation X n, K.allowed n F ∧ Induces C F f ∧ Induces D F g

theorem induces_compose {B : BooleanCode X V} {n m : Nat}
    {F : Operation X n} {Gs : Fin n → Operation X m}
    {f : Op (Fin n)} {gs : Fin n → Op (Fin m)}
    (hF : Induces B F f) (hG : ∀ i, Induces B (Gs i) (gs i)) :
    Induces B (NspFormalization.compose F Gs) (fun x => f (fun i => gs i x)) := by
  intro ts ht
  let us : Fin n → Assignment V X := fun i => evaluate (columns ts) (Gs i)
  have hu (i : Fin n) : B.domain (us i) ∧ B.bit (us i) = gs i (fun r => B.bit (ts r)) := hG i ts ht
  have hb := hF us (fun i => (hu i).1)
  refine ⟨hb.1,?_⟩
  change B.bit (evaluate (columns us) F) = f (fun i => gs i (fun r => B.bit (ts r)))
  rw [hb.2]
  exact congrArg f (funext fun i => (hu i).2)

theorem joint_proj {n : Nat} (r : Fin n) : Joint K C D (fun x => x r) (fun x => x r) :=
  ⟨projection r,K.projections n r,fun _ts ht => ⟨ht r,rfl⟩,fun _ts ht => ⟨ht r,rfl⟩⟩

theorem joint_comp {n m : Nat} {f g : Op (Fin n)} {fs gs : Fin n → Op (Fin m)}
    (h : Joint K C D f g) (hs : ∀ r, Joint K C D (fs r) (gs r)) :
    Joint K C D (fun x => f (fun r => fs r x)) (fun x => g (fun r => gs r x)) := by
  classical
  obtain ⟨F,hF,hC,hD⟩ := h
  choose G hG hCG hDG using hs
  exact ⟨NspFormalization.compose F G,K.compose n m F G hF hG,
    induces_compose hC hCG,induces_compose hD hDG⟩

/-- Ordinary term generation at the first code automatically gives an
    evaluation at the second, by exactly the same substitutions. -/
theorem joint_generated {n m : Nat} {f g : Op (Fin n)} (h : Joint K C D f g)
    (hi : Idempotent g) {r : Op (Fin m)} (hr : Generated f (Fin m) r) :
    ∃ s : Op (Fin m), Joint K C D r s ∧ Idempotent s := by
  classical
  induction hr with
  | proj i => exact ⟨fun x => x i,joint_proj K C D i,fun _ => rfl⟩
  | comp fs _ ih =>
    choose gs hg hgi using ih
    refine ⟨fun x => g (fun i => gs i x),joint_comp K C D h hg,?_⟩
    intro b
    have he : (fun i => gs i (fun _ => b)) = fun _ => b := funext (fun i => hgi i b)
    change g (fun i => gs i (fun _ => b)) = b
    rw [he,hi]

def comp3 (f a b c : Op (Fin 3)) : Op (Fin 3) := fun x => f (triple (a x) (b x) (c x))

theorem joint_comp3 {f g a a' b b' c c' : Op (Fin 3)}
    (h : Joint K C D f g) (ha : Joint K C D a a') (hb : Joint K C D b b') (hc : Joint K C D c c') :
    Joint K C D (comp3 f a b c) (comp3 g a' b' c') := by
  let fs : Fin 3 → Op (Fin 3) := Fin.cases a (Fin.cases b (fun _ => c))
  let gs : Fin 3 → Op (Fin 3) := Fin.cases a' (Fin.cases b' (fun _ => c'))
  have hs (r : Fin 3) : Joint K C D (fs r) (gs r) := by
    rcases fin3_cases r with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hh := joint_comp K C D (f := f) (g := g) (fs := fs) (gs := gs) h hs
  have e1 (x : Fin 3 → Bool) : (fun r => fs r x) = triple (a x) (b x) (c x) := by
    funext r; rcases fin3_cases r with rfl | rfl | rfl <;> rfl
  have e2 (x : Fin 3 → Bool) : (fun r => gs r x) = triple (a' x) (b' x) (c' x) := by
    funext r; rcases fin3_cases r with rfl | rfl | rfl <;> rfl
  have h1 : (fun x => f (fun r => fs r x)) = comp3 f a b c := by
    funext x; rw [e1]; rfl
  have h2 : (fun x => g (fun r => gs r x)) = comp3 g a' b' c' := by
    funext x; rw [e2]; rfl
  rwa [h1,h2] at hh

theorem term_joint {f g : Op (Fin 3)} (h : Joint K C D f g) (hs : Joint K C D g f) (t : Term) :
    Joint K C D (t.eval f g) (t.eval g f) := by
  induction t with
  | var i => exact joint_proj K C D i
  | app s a b c ha hb hc =>
    cases s
    · exact joint_comp3 K C D h ha hb hc
    · exact joint_comp3 K C D hs ha hb hc

def cycleComp (f g : Op (Fin 3)) : Op (Fin 3) :=
  comp3 f g (minor g rot) (minor g rotBack)

theorem cycleComp_idempotent {f g : Op (Fin 3)} (hf : Idempotent f) (hg : Idempotent g) :
    Idempotent (cycleComp f g) := by
  intro b
  change f (triple (g (fun _ => b)) (g (fun _ => b)) (g (fun _ => b))) = b
  rw [hg,triple_same,hf]

theorem cycleComp_left {f g : Op (Fin 3)} (hf : Cyclic f) : Cyclic (cycleComp f g) := by
  intro a b c
  unfold cycleComp comp3
  rw [minor_rot,minor_rotBack,minor_rot,minor_rotBack]
  exact hf _ _ _

theorem cycleComp_right {f g : Op (Fin 3)} (hg : Cyclic g) : Cyclic (cycleComp f g) := by
  intro a b c
  unfold cycleComp comp3
  rw [minor_rot,minor_rotBack,minor_rot,minor_rotBack]
  rw [← hg a b c,← hg b c a,← hg a b c]

theorem joint_minor {n m : Nat} {f g : Op (Fin n)} (h : Joint K C D f g) (a : Fin n → Fin m) :
    Joint K C D (minor f a) (minor g a) :=
  joint_comp K C D (f := f) (g := g)
    (fs := fun i x => x (a i)) (gs := fun i x => x (a i)) h
    (fun i => joint_proj K C D (a i))

theorem joint_cycleComp {f g a b : Op (Fin 3)} (h : Joint K C D f g) (h' : Joint K C D a b) :
    Joint K C D (cycleComp f a) (cycleComp g b) :=
  joint_comp3 K C D h h' (joint_minor K C D h' rot) (joint_minor K C D h' rotBack)

/-- Starting with a nonprojection at one code, use conjugate realizability
    and common substitutions to obtain one actual ternary operation with
    an identical cyclic idempotent evaluation at both codes. -/
theorem common_cyclic {n : Nat} {f g : Op (Fin n)} (h : Joint K C D f g)
    (hi : Idempotent f) (hj : Idempotent g) (hn : ¬ Projection f)
    (swap : ∀ (k : Nat) (a b : Op (Fin k)), Joint K C D a b → Joint K C D b a) :
    ∃ q : Op (Fin 3), Joint K C D q q ∧ Idempotent q ∧ Cyclic q := by
  obtain ⟨r,hr,hri,hrc⟩ := exists_generated_cyclic hi hn
  obtain ⟨s,hrs,hsi⟩ := joint_generated K C D h hj hr
  have hsr := swap 3 r s hrs
  let a := cycleComp r s
  let b := cycleComp s r
  have hab : Joint K C D a b := joint_cycleComp K C D hrs hsr
  have hai : Idempotent a := cycleComp_idempotent hri hsi
  have hbi : Idempotent b := cycleComp_idempotent hsi hri
  have hac : Cyclic a := cycleComp_left hrc
  have hbc : Cyclic b := cycleComp_right hrc
  obtain ⟨k,hk⟩ := cyclic_kind a hai hac
  obtain ⟨l,hl⟩ := cyclic_kind b hbi hbc
  rw [hk,hl] at hab
  have hterm := term_joint K C D hab (swap 3 _ _ hab) (equalizer k l)
  rw [(equalizer_correct k l).1,(equalizer_correct k l).2] at hterm
  exact ⟨(target k l).op,hterm,(target k l).idempotent,(target k l).cyclic⟩

end Joint
end NspFormalization.SimultaneousBooleanTerms

namespace NspFormalization.SimultaneousBooleanTerms
open BooleanTerms RelativeOperations
universe u v w i
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {V : S → Type i}

def moveTuple (a : Relabelling A) (t : Assignment V X) : Assignment V X :=
  fun s x => a.forward s (t s x)

def pullTuple (a : Relabelling A) (t : Assignment V X) : Assignment V X :=
  fun s x => a.backward s (t s x)

theorem move_pull (a : Relabelling A) (t : Assignment V X) : moveTuple a (pullTuple a t) = t := by
  funext s x
  exact a.forward_backward s (t s x)

/-- The actual code domains are transported exactly, without changing
    either fine bit. The automorphism need not be an involution. -/
structure CodeTransport (a : Relabelling A) (C D : BooleanCode X V) : Prop where
  domain : ∀ t, C.domain t ↔ D.domain (moveTuple a t)
  bit : ∀ t, C.domain t → D.bit (moveTuple a t) = C.bit t

def conjugate {n : Nat} (a : Relabelling A) (F : Operation X n) : Operation X n :=
  fun s x => a.forward s (F s (fun r => a.backward s (x r)))

theorem conjugate_induces (a : Relabelling A) {C D : BooleanCode X V}
    (h : CodeTransport a C D) {n : Nat} {F : Operation X n} {f : Op (Fin n)}
    (hF : Induces C F f) : Induces D (conjugate a F) f := by
  intro ts ht
  let us : Fin n → Assignment V X := fun r => pullTuple a (ts r)
  have he (r : Fin n) : moveTuple a (us r) = ts r := move_pull a _
  have hu (r : Fin n) : C.domain (us r) := (h.domain _).mpr (by rw [he]; exact ht r)
  have hb (r : Fin n) : C.bit (us r) = D.bit (ts r) := by
    have e := h.bit _ (hu r)
    rw [he] at e
    exact e.symm
  have ho := hF us hu
  change D.domain (moveTuple a (evaluate (columns us) F)) ∧
    D.bit (moveTuple a (evaluate (columns us) F)) = f (fun r => D.bit (ts r))
  refine ⟨(h.domain _).mp ho.1,?_⟩
  rw [h.bit _ ho.1,ho.2]
  exact congrArg f (funext hb)

variable (K : AmbientClone A) (C D : BooleanCode X V)

theorem joint_swap_of_transport (a : Relabelling A) (hCD : CodeTransport a C D)
    (hDC : CodeTransport a D C)
    (closed : ∀ n (F : Operation X n), K.allowed n F → K.allowed n (conjugate a F))
    {n : Nat} {f g : Op (Fin n)} (h : Joint K C D f g) : Joint K C D g f := by
  obtain ⟨F,hF,hC,hD⟩ := h
  exact ⟨conjugate a F,closed n F hF,conjugate_induces a hDC hD,conjugate_induces a hCD hC⟩

/-- One actual operation acts by the same cyclic Boolean rule on the two
    transported codes, provided the selected clone is closed under the
    given real conjugation. -/
theorem common_cyclic_of_transport (a : Relabelling A) (hCD : CodeTransport a C D)
    (hDC : CodeTransport a D C)
    (closed : ∀ n (F : Operation X n), K.allowed n F → K.allowed n (conjugate a F))
    {n : Nat} {F : Operation X n} (hF : K.allowed n F) {f g : Op (Fin n)}
    (hC : Induces C F f) (hD : Induces D F g) (hi : Idempotent f) (hj : Idempotent g)
    (hn : ¬ Projection f) :
    ∃ (G : Operation X 3) (q : Op (Fin 3)), K.allowed 3 G ∧
      Induces C G q ∧ Induces D G q ∧ Idempotent q ∧ Cyclic q := by
  obtain ⟨q,⟨G,hG,hGC,hGD⟩,hqi,hqc⟩ := common_cyclic K C D ⟨F,hF,hC,hD⟩ hi hj hn
    (fun _ _ _ h => joint_swap_of_transport K C D a hCD hDC closed h)
  exact ⟨G,q,hG,hGC,hGD,hqi,hqc⟩

/-- The unrestricted ambient list clone is closed under actual conjugation. -/
theorem conjugate_preserves (a : Relabelling A) {n : Nat} {F : Operation X n}
    (hF : ListPreserving A F) : ListPreserving A (conjugate a F) := by
  rintro ⟨⟨s,x⟩,⟨t,y⟩⟩
  obtain ⟨r,hr⟩ := hF (⟨s,fun i => a.backward s (x i)⟩,⟨t,fun i => a.backward t (y i)⟩)
  change A.colour s t (F s (fun i => a.backward s (x i))) (F t (fun i => a.backward t (y i))) =
    A.colour s t (a.backward s (x r)) (a.backward t (y r)) at hr
  refine ⟨r,?_⟩
  change A.colour s t (a.forward s (F s (fun i => a.backward s (x i))))
    (a.forward t (F t (fun i => a.backward t (y i)))) = A.colour s t (x r) (y r)
  rw [a.preserves,hr]
  have he := a.preserves s t (a.backward s (x r)) (a.backward t (y r))
  rw [a.forward_backward,a.forward_backward] at he
  exact he.symm

/-- Joint evaluation already ensures preservation of both real code domains.
    For the unrestricted list clone no additional diagonal-pin or conjugation
    closure hypothesis is needed. -/
theorem common_cyclic_list (C D : BooleanCode X V) (a : Relabelling A)
    (hCD : CodeTransport a C D) (hDC : CodeTransport a D C)
    {n : Nat} {F : Operation X n} (hF : ListPreserving A F) {f g : Op (Fin n)}
    (hC : Induces C F f) (hD : Induces D F g) (hi : Idempotent f) (hj : Idempotent g)
    (hn : ¬ Projection f) :
    ∃ (G : Operation X 3) (q : Op (Fin 3)), ListPreserving A G ∧
      Induces C G q ∧ Induces D G q ∧ Idempotent q ∧ Cyclic q :=
  common_cyclic_of_transport (unrestrictedClone A) C D a hCD hDC
    (fun _ _ h => conjugate_preserves a h) hF hC hD hi hj hn

end NspFormalization.SimultaneousBooleanTerms
