import NspFormalization.PrependObstruction
import NspFormalization.ObstructionReduction

namespace NspFormalization.BinarySections
open OrderPlacement (RefSlot unaryAssignment entry entry_unary refSlot_finite)
open CutGeometry
open BooleanCode (Copies NotAllEqual component copies_finite)
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X} {s : S}

/-- An anchored domain split into two nonempty classes by a colour list.
    Each class contains a second point. The equivalence need only hold on
    this domain. -/
structure Section (A : Palette S X) (s : S) where
  anchor : X s
  domainList : A.Colour s s → Prop
  sameList : A.Colour s s → Prop
  bit : X s → Bool
  onto : ∀ b : Bool, ∃ x, domainList (A.colour s s anchor x) ∧ bit x = b
  same_iff : ∀ x y, domainList (A.colour s s anchor x) → domainList (A.colour s s anchor y) →
    (sameList (A.colour s s x y) ↔ bit x = bit y)
  other : ∀ x, domainList (A.colour s s anchor x) →
    ∃ y, domainList (A.colour s s anchor y) ∧ bit y = bit x ∧ x ≠ y

namespace Section
variable (D : Section A s)

def Domain (x : X s) : Prop := D.domainList (A.colour s s D.anchor x)

def code : BooleanCode X (RefSlot.{u,v} s) where
  domain t := D.Domain (entry t)
  bit t := D.bit (entry t)
  onto b := by
    obtain ⟨x,hx,hb⟩ := D.onto b
    exact ⟨unaryAssignment x,hx,hb⟩

/-- The private representatives may coincide except on the last pair.
    The first two pairs must be equal or be from different classes. -/
def Witness (x z : Fin 3 → X s) : Prop :=
  (∀ i, D.Domain (z i)) ∧ (∀ i, D.bit (x i) = D.bit (z i)) ∧
  (z 0 = z 1 ∨ D.bit (z 0) ≠ D.bit (z 1)) ∧
  (z 1 = z 2 ∨ D.bit (z 1) ≠ D.bit (z 2)) ∧ z 2 ≠ z 0

theorem nae_of_witness {x z : Fin 3 → X s} (h : D.Witness x z) :
    NotAllEqual (fun i => D.bit (x i)) := by
  by_contra hn
  have hall (i j : Fin 3) : D.bit (x i) = D.bit (x j) := by
    by_contra hne
    exact hn ⟨i,j,hne⟩
  have he (i j : Fin 3) : D.bit (z i) = D.bit (z j) :=
    (h.2.1 i).symm.trans ((hall i j).trans (h.2.1 j))
  have h01 := h.2.2.1.resolve_right (not_not_intro (he 0 1))
  have h12 := h.2.2.2.1.resolve_right (not_not_intro (he 1 2))
  exact h.2.2.2.2 (h12.symm.trans h01.symm)

/-- Exact witness semantics on the two classes, with no homogeneity needed. -/
theorem witness_of_nae (x : Fin 3 → X s) (hx : ∀ i, D.Domain (x i))
    (h : NotAllEqual (fun i => D.bit (x i))) : ∃ z, D.Witness x z := by
  classical
  by_cases h01 : D.bit (x 0) = D.bit (x 1)
  · have h12 : D.bit (x 1) ≠ D.bit (x 2) := by
      intro he
      obtain ⟨i,j,hij⟩ := h
      have eq0 (i : Fin 3) : D.bit (x i) = D.bit (x 0) := by
        have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi with rfl | rfl | rfl
        · rfl
        · exact h01.symm
        · exact (h01.trans he).symm
      exact hij ((eq0 i).trans (eq0 j).symm)
    let z := BooleanHardness.triple (x 0) (x 0) (x 2)
    refine ⟨z,?_,?_,?_,?_,?_⟩
    · intro i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi with rfl | rfl | rfl <;> simp [z,BooleanHardness.triple,hx]
    · intro i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi with rfl | rfl | rfl <;> simp [z,BooleanHardness.triple,h01.symm]
    · exact Or.inl rfl
    · exact Or.inr (h01.trans_ne h12)
    · intro he
      exact h12 (h01.symm.trans (congrArg D.bit he).symm)
  · by_cases h12 : D.bit (x 1) = D.bit (x 2)
    · let z := BooleanHardness.triple (x 0) (x 1) (x 1)
      refine ⟨z,?_,?_,Or.inr h01,Or.inl rfl,?_⟩
      · intro i
        have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi with rfl | rfl | rfl <;> simp [z,BooleanHardness.triple,hx]
      · intro i
        have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi with rfl | rfl | rfl <;> simp [z,BooleanHardness.triple,h12.symm]
      · intro he
        exact h01 (congrArg D.bit he).symm
    · have h02 : D.bit (x 0) = D.bit (x 2) := by
        cases h0 : D.bit (x 0) <;> cases h1 : D.bit (x 1) <;> cases h2 : D.bit (x 2) <;> simp_all
      obtain ⟨y,hy,hb,hyne⟩ := D.other (x 0) (hx 0)
      let z := BooleanHardness.triple (x 0) (x 1) y
      refine ⟨z,?_,?_,Or.inr h01,Or.inr (fun he => h12 (he.trans (hb.trans h02))),Ne.symm hyne⟩
      · intro i
        have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi with rfl | rfl | rfl
        · exact hx 0
        · exact hx 1
        · exact hy
      · intro i
        have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi with rfl | rfl | rfl <;> simp [z,BooleanHardness.triple,hb,h02]

def eqOrCross (c : A.Colour s s) : Prop := c = A.identity s ∨ ¬ D.sameList c

theorem eqOrCross_iff {x y : X s} (hx : D.Domain x) (hy : D.Domain y) :
    D.eqOrCross (A.colour s s x y) ↔ x = y ∨ D.bit x ≠ D.bit y := by
  rw [eqOrCross,A.identity_iff,D.same_iff x y hx hy]

abbrev Var (s : S) := FrameAnd (RefSlot.{u,v} s)
  (FrameAnd (Copies (RefSlot.{u,v} s) 3) (Copies (RefSlot.{u,v} s) 3))

def frameVar (s : S) (t : S) (p : RefSlot.{u,v} s t) : Var s t := .inl p

def terminalVar (s : S) (t : S) (p : Copies (RefSlot.{u,v} s) 3 t) : Var s t := .inr (.inl p)

def privateVar (s : S) (t : S) (p : Copies (RefSlot.{u,v} s) 3 t) : Var s t := .inr (.inr p)

abbrev root (s : S) : Var.{u,v} s s := frameVar s s ⟨⟨rfl⟩⟩
abbrev arg (s : S) (i : Fin 3) : Var.{u,v} s s := terminalVar s s (i,⟨⟨rfl⟩⟩)
abbrev priv (s : S) (i : Fin 3) : Var.{u,v} s s := privateVar s s (i,⟨⟨rfl⟩⟩)

def edge (x y : Var.{u,v} s s) (allowed : A.Colour s s → Prop) : BinaryConstraint A (Var s) :=
  ⟨s,s,x,y,allowed⟩

def constraints : List (BinaryConstraint A (Var.{u,v} s)) :=
  (List.finRange 3).map (fun i => edge (root s) (arg s i) D.domainList) ++
  (List.finRange 3).map (fun i => edge (root s) (priv s i) D.domainList) ++
  (List.finRange 3).map (fun i => edge (arg s i) (priv s i) D.sameList) ++
  [edge (priv s 0) (priv s 1) D.eqOrCross,edge (priv s 1) (priv s 2) D.eqOrCross,
   edge (priv s 2) (priv s 0) (fun c => c ≠ A.identity s)]

theorem constraints_iff (f : Assignment (Var.{u,v} s) X) (ho : f s (root s) = D.anchor) :
    (∀ c ∈ D.constraints, c.Holds f) ↔
    (∀ i : Fin 3, D.Domain (f s (arg s i))) ∧ D.Witness (fun i => f s (arg s i)) (fun i => f s (priv s i)) := by
  simp only [constraints,List.forall_mem_append,List.forall_mem_map,List.mem_finRange,
    List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,edge,BinaryConstraint.Holds,ho]
  constructor
  · rintro ⟨⟨⟨ha,hp⟩,hs⟩,h01,h12,hne,_⟩
    refine ⟨ha,hp,fun i => (D.same_iff _ _ (ha i) (hp i)).mp (hs i),
      (D.eqOrCross_iff (hp 0) (hp 1)).mp h01,(D.eqOrCross_iff (hp 1) (hp 2)).mp h12,?_⟩
    exact fun h => hne ((A.identity_iff _ _ _).mpr h)
  · rintro ⟨ha,hp,hs,h01,h12,hne⟩
    exact ⟨⟨⟨ha,hp⟩,fun i => (D.same_iff _ _ (ha i) (hp i)).mpr (hs i)⟩,
      (D.eqOrCross_iff (hp 0) (hp 1)).mpr h01,(D.eqOrCross_iff (hp 1) (hp 2)).mpr h12,
      fun h => hne ((A.identity_iff _ _ _).mp h),fun _ => trivial⟩

def assemble (t : Assignment (Copies (RefSlot.{u,v} s) 3) X) (z : Fin 3 → X s) : Assignment (Var.{u,v} s) X :=
  fun r p => match p with
    | .inl p => unaryAssignment D.anchor r p
    | .inr (.inl p) => t r p
    | .inr (.inr (i,p)) => unaryAssignment (z i) r p

/-- An explicit finite pp-NAE definition on one real point per Boolean variable. -/
def ppDefinition : PPDefinition A (unaryAssignment D.anchor) D.code.NAERelation where
  Var := Var s
  finite := (refSlot_finite s).sum ((copies_finite (refSlot_finite s) 3).sum (copies_finite (refSlot_finite s) 3))
  frameVar := frameVar s
  terminalVar := terminalVar s
  constraints := D.constraints
  correct := by
    intro t
    let x (i : Fin 3) := entry (component t i)
    constructor
    · intro h
      have hx : ∀ i, D.Domain (x i) := h.1
      obtain ⟨z,hz⟩ := D.witness_of_nae x hx h.2
      exact ⟨D.assemble t z,fun _ _ => rfl,fun _ _ => rfl,(D.constraints_iff _ rfl).mpr ⟨hx,hz⟩⟩
    · rintro ⟨f,hf,ht,hc⟩
      have ho : f s (root s) = D.anchor := hf s ⟨⟨rfl⟩⟩
      have h := (D.constraints_iff f ho).mp hc
      have he (i : Fin 3) : f s (arg s i) = x i := ht s (i,⟨⟨rfl⟩⟩)
      refine ⟨fun i => ?_,?_⟩
      · change D.Domain (x i)
        rw [← he i]
        exact h.1 i
      · obtain ⟨i,j,hij⟩ := D.nae_of_witness h.2
        exact ⟨i,j,by change D.bit (x i) ≠ D.bit (x j); rwa [← he i,← he j]⟩

theorem obstruction (D : Section A s) : CoordinateCharts.Coordinate.HasNAEObstruction A :=
  ⟨_,_,unaryAssignment D.anchor,refSlot_finite s,refSlot_finite s,D.code,⟨D.ppDefinition⟩⟩

/-- The generic compiler eliminates the pinned anchor and supplies a finite
    binary-list network for each signed three-clause instance. -/
theorem reduction (D : Section A s) (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J) :
    ∃ a b c d e : Nat, ∀ (n : Nat) (cs : List (BooleanHardness.Clause n)),
      ∃ N : FiniteListNetwork A, (BooleanHardness.Sat cs ↔ N.Sat) ∧
        N.constraints.length = a + b * (n + 3*cs.length) ∧
        N.varEnum.length = c + d * (2*n+1+2*cs.length) + e * (n+3*cs.length) :=
  CoordinateCharts.Coordinate.obstruction_reduction hh D.obstruction

end Section

/-- Any colour-invariant setoid on a real sort is represented by its list of
    actual colours. Unused colours do not affect the equivalence. -/
def cutList (E : Setoid (X s)) (c : A.Colour s s) : Prop :=
  ∃ x y, E.r x y ∧ A.colour s s x y = c

theorem cutList_iff (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) (x y : X s) :
    cutList (A := A) E (A.colour s s x y) ↔ E.r x y := by
  constructor
  · rintro ⟨a,b,hab,hcol⟩
    exact (hE _ _ _ _ hcol).mp hab
  · exact fun h => ⟨x,y,h,rfl⟩

/-- The two-class finite section, with the two representatives and the
    exact index-two condition supplied explicitly. -/
noncomputable def ofCuts (E F : Setoid (X s))
    (hE : ColourInvariant (A.colour s s) E) (hF : ColourInvariant (A.colour s s) F)
    (href : Refines E F) (o a : X s) (hFa : F.r o a) (hnEa : ¬ E.r o a)
    (cover : ∀ x, F.r o x → E.r o x ∨ E.r a x)
    (other : ∀ x, F.r o x → ∃ y, E.r x y ∧ x ≠ y) : Section A s := by
  classical
  let bit (x : X s) : Bool := decide (¬ E.r o x)
  have false_iff (x : X s) : bit x = false ↔ E.r o x := by simp [bit]
  have true_iff (x : X s) : bit x = true ↔ ¬ E.r o x := by simp [bit]
  have same (x y : X s) (hx : F.r o x) (hy : F.r o y) : E.r x y ↔ bit x = bit y := by
    constructor
    · intro hxy
      have h : E.r o x ↔ E.r o y := ⟨fun h => E.iseqv.trans h hxy,fun h => E.iseqv.trans h (E.iseqv.symm hxy)⟩
      simp [bit,h]
    · intro hb
      by_cases ho : E.r o x
      · have hy' := (false_iff y).mp (hb.symm.trans ((false_iff x).mpr ho))
        exact E.iseqv.trans (E.iseqv.symm ho) hy'
      · have hy' := (true_iff y).mp (hb.symm.trans ((true_iff x).mpr ho))
        exact E.iseqv.trans (E.iseqv.symm ((cover x hx).resolve_left ho)) ((cover y hy).resolve_left hy')
  refine ⟨o,cutList F,cutList E,bit,?_,?_,?_⟩
  · intro b
    cases b
    · exact ⟨o,(cutList_iff F hF _ _).mpr (F.iseqv.refl _),(false_iff _).mpr (E.iseqv.refl _)⟩
    · exact ⟨a,(cutList_iff F hF _ _).mpr hFa,(true_iff _).mpr hnEa⟩
  · intro x y hx hy
    rw [cutList_iff E hE]
    exact same x y ((cutList_iff F hF _ _).mp hx) ((cutList_iff F hF _ _).mp hy)
  · intro x hx
    have hx' := (cutList_iff F hF _ _).mp hx
    obtain ⟨y,hxy,hne⟩ := other x hx'
    have hy := F.iseqv.trans hx' (href _ _ hxy)
    exact ⟨y,(cutList_iff F hF _ _).mpr hy,((same x y hx' hy).mp hxy).symm,hne⟩

/-- Transitivity transports one nontrivial pair to every real point. -/
theorem other_of_nontrivial (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (ha : PointAlign (A.colour s s)) (hn : ∃ x y, E.r x y ∧ x ≠ y) (x : X s) :
    ∃ y, E.r x y ∧ x ≠ y := by
  obtain ⟨a,b,hab,hne⟩ := hn
  obtain ⟨e,he,hcol⟩ := ha a x
  refine ⟨e b,?_,?_⟩
  · rw [← he]
    exact (hE _ _ _ _ (hcol a b)).mpr hab
  · intro h
    exact hne (e.injective (he.trans h))

theorem obstruction_of_cuts (E F : Setoid (X s))
    (hE : ColourInvariant (A.colour s s) E) (hF : ColourInvariant (A.colour s s) F)
    (href : Refines E F) (o a : X s) (hFa : F.r o a) (hnEa : ¬ E.r o a)
    (cover : ∀ x, F.r o x → E.r o x ∨ E.r a x)
    (ha : PointAlign (A.colour s s)) (hn : ∃ x y, E.r x y ∧ x ≠ y) :
    CoordinateCharts.Coordinate.HasNAEObstruction A :=
  (ofCuts E F hE hF href o a hFa hnEa cover (fun x _ => other_of_nontrivial E hE ha hn x)).obstruction

/-- Homogeneity of the real palette supplies point transitivity in each sort. -/
theorem pointAlign_of_homogeneous (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J) (s : S) :
    PointAlign (A.colour s s) := by
  intro x y
  have same : ∀ t u p q, A.colour t u (unaryAssignment x t p) (unaryAssignment x u q) =
      A.colour t u (unaryAssignment y t p) (unaryAssignment y u q) := by
    rintro t u ⟨⟨ht⟩⟩ ⟨⟨hu⟩⟩
    subst t; subst u
    exact ((A.identity_iff _ _ _).mpr rfl).trans ((A.identity_iff _ _ _).mpr rfl).symm
  obtain ⟨a,ha⟩ := relocates_of_homogeneous hh (refSlot_finite s) (unaryAssignment x) (unaryAssignment y) same
  exact ⟨⟨a.forward s,a.backward s,a.backward_forward s,a.forward_backward s⟩,
    ha s ⟨⟨rfl⟩⟩,a.preserves s s⟩

theorem obstruction_of_cuts_homogeneous (E F : Setoid (X s))
    (hE : ColourInvariant (A.colour s s) E) (hF : ColourInvariant (A.colour s s) F)
    (href : Refines E F) (o a : X s) (hFa : F.r o a) (hnEa : ¬ E.r o a)
    (cover : ∀ x, F.r o x → E.r o x ∨ E.r a x)
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (hn : ∃ x y, E.r x y ∧ x ≠ y) :
    CoordinateCharts.Coordinate.HasNAEObstruction A :=
  obstruction_of_cuts E F hE hF href o a hFa hnEa cover (pointAlign_of_homogeneous hh s) hn

end NspFormalization.BinarySections
