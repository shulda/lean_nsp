import NspFormalization.LargeSections
import NspFormalization.OrbitAvoidance
import Mathlib.Data.Fintype.Sigma

namespace NspFormalization.MixedFiniteFibres

open OrderPlacement (RefSlot unaryAssignment refSlot_finite)
open LargeSections (Colourable)
open LargeSections.GraphReduction
open BooleanCode (NotAllEqual)
open BinaryExtraction

universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X} {s t : S} {q : Nat}

/-- The anchor and the finite colour domain may lie in different real sorts. -/
structure Section (A : Palette S X) (s t : S) (q : Nat) where
  anchor : X s
  domainList : A.Colour s t → Prop
  diffList : A.Colour t t → Prop
  value : {x : X t // domainList (A.colour s t anchor x)} → Fin q
  onto : Function.Surjective value
  diff_iff : ∀ x y, diffList (A.colour t t x.val y.val) ↔ value x ≠ value y

def HasColouringObstruction (A : Palette S X) : Prop :=
  ∃ s t q, 3 ≤ q ∧ Nonempty (Section A s t q)

namespace Section
variable (D : Section A s t q) {B : Type v}

abbrev Domain (D : Section A s t q) := {x : X t // D.domainList (A.colour s t D.anchor x)}

abbrev Var (s t : S) (B : Type v) := FrameAnd (RefSlot.{u,v} s) (fun r => B × RefSlot.{u,v} t r)

abbrev root (s t : S) (B : Type v) : Var s t B s := .inl ⟨⟨rfl⟩⟩
abbrev arg (s t : S) (b : B) : Var s t B t := .inr (b,⟨⟨rfl⟩⟩)

def domainEdge (x : B) : BinaryConstraint A (Var s t B) := ⟨s,t,root s t B,arg s t x,D.domainList⟩
def diffEdge (x y : B) : BinaryConstraint A (Var s t B) := ⟨t,t,arg s t x,arg s t y,D.diffList⟩

def constraints (vs : List B) (es : List (B × B)) : List (BinaryConstraint A (Var s t B)) :=
  vs.map D.domainEdge ++ es.map (fun e => D.diffEdge e.1 e.2)

def varEnum (s t : S) (vs : List B) : List (Sigma (Var s t B)) :=
  ⟨s,root s t B⟩ :: vs.map (fun b => ⟨t,arg s t b⟩)

theorem varEnum_cover (vs : List B) (hvs : ∀ x, x ∈ vs) : ∀ x, x ∈ varEnum s t vs := by
  rintro ⟨r,⟨⟨⟨hr⟩⟩⟩ | ⟨b,⟨⟨hr⟩⟩⟩⟩ <;> subst r
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b,hvs b,rfl⟩)

def network (vs : List B) (hvs : ∀ x, x ∈ vs) (es : List (B × B)) : FiniteListNetwork A :=
  ⟨Var s t B,varEnum s t vs,varEnum_cover vs hvs,D.constraints vs es⟩

theorem network_counts (vs : List B) (hvs : ∀ x, x ∈ vs) (es : List (B × B)) :
    (D.network vs hvs es).varEnum.length = 1+vs.length ∧
    (D.network vs hvs es).constraints.length = vs.length+es.length := by
  simp [network,varEnum,constraints,Nat.add_comm]

/-- Alignment needs only point transitivity of the anchor sort. -/
theorem network_correct (hh : (full A).EdgeTransitive)
    (vs : List B) (hvs : ∀ x, x ∈ vs) (es : List (B × B)) :
    Colourable q es ↔ (D.network vs hvs es).Sat := by
  classical
  constructor
  · rintro ⟨f,hf⟩
    let p (x : B) : D.Domain := Classical.choose (D.onto (f x))
    have hp (x : B) : D.value (p x) = f x := Classical.choose_spec (D.onto (f x))
    let g : Assignment (Var s t B) X := fun r x => match x with
      | .inl x => unaryAssignment D.anchor r x
      | .inr (b,x) => unaryAssignment (p b).val r x
    refine ⟨g,?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hm | hm
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hm
      exact (p x).property
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
      exact (D.diff_iff (p e.1) (p e.2)).mpr (by rw [hp,hp]; exact hf e he)
  · rintro ⟨f,hf⟩
    obtain ⟨a,_,ha⟩ := hh s s (f s (root s t B),f s (root s t B)) (D.anchor,D.anchor)
      (((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm))
    have ho : a.forward s (f s (root s t B)) = D.anchor := congrArg Prod.fst ha
    let g : Assignment (Var s t B) X := fun r x => a.forward r (f r x)
    have hg (c : BinaryConstraint A (Var s t B)) (hc : c ∈ D.constraints vs es) : c.Holds g :=
      c.relabel_holds f a (hf c hc)
    have dom (x : B) : D.domainList (A.colour s t D.anchor (g t (arg s t x))) := by
      rw [← ho]
      exact hg (D.domainEdge x) (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨x,hvs x,rfl⟩)))
    let p (x : B) : D.Domain := ⟨g t (arg s t x),dom x⟩
    refine ⟨fun x => D.value (p x),?_⟩
    intro e he
    apply (D.diff_iff (p e.1) (p e.2)).mp
    exact hg (D.diffEdge e.1 e.2) (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨e,he,rfl⟩)))

/-- A finite three-or-more-class obstruction gives an actual list network
    for each NAE instance, with the anchor eliminated. -/
theorem nae_reduction (D : Section A s t q) (hh : (full A).EdgeTransitive) (hq : 3 ≤ q)
    (vs : List B) (hvs : ∀ x, x ∈ vs) (cs : List (Fin 3 → B)) :
    ∃ N : FiniteListNetwork A,
      ((∃ b : B → Bool, ∀ c ∈ cs, NotAllEqual (fun i => b (c i))) ↔ N.Sat) ∧
      N.varEnum.length = 1+q+vs.length+3*cs.length ∧
      N.constraints.length ≤ q+vs.length+3*cs.length + (q*q+vs.length*q+cs.length*(3*(q+4))) := by
  let gs := LargeSections.GraphReduction.vertices q vs cs.length
  let es := LargeSections.GraphReduction.edges q vs cs
  let hv := LargeSections.GraphReduction.vertices_cover q cs.length vs hvs
  let N := D.network gs hv es
  have hcount := D.network_counts gs hv es
  have hlen := LargeSections.GraphReduction.vertices_length q cs.length vs
  have hedge := LargeSections.GraphReduction.edges_bound q vs cs
  refine ⟨N,(LargeSections.GraphReduction.nae_graph_iff q hq vs hvs cs).trans (D.network_correct hh gs hv es),?_,?_⟩
  · change (D.network gs hv es).varEnum.length = _
    rw [hcount.1,show gs.length = q+vs.length+3*cs.length from hlen]
    omega
  · change (D.network gs hv es).constraints.length ≤ _
    rw [hcount.2,show gs.length = q+vs.length+3*cs.length from hlen]
    exact Nat.add_le_add_left hedge _

/-- Compose the checked signed-clause compiler with the graph construction. -/
theorem sat_reduction (D : Section A s t q) (hh : (full A).EdgeTransitive) (hq : 3 ≤ q)
    (n : Nat) (cs : List (BooleanHardness.Clause n)) :
    ∃ N : FiniteListNetwork A, (BooleanHardness.Sat cs ↔ N.Sat) ∧
      N.varEnum.length = 1+q+(2*n+1+2*cs.length)+3*(n+3*cs.length) ∧
      N.constraints.length ≤ q+(2*n+1+2*cs.length)+3*(n+3*cs.length) +
        (q*q+(2*n+1+2*cs.length)*q+(n+3*cs.length)*(3*(q+4))) := by
  let cls := BooleanHardness.compile cs
  let clsU : List (Fin 3 → ULift.{v} (BooleanHardness.Var n cs.length)) :=
    cls.map (fun cl i => ULift.up (cl i))
  let vs := (BooleanHardness.varEnum n cs.length).map (ULift.up : BooleanHardness.Var n cs.length → ULift.{v} _)
  have hv : ∀ x, x ∈ vs := fun x => List.mem_map.mpr ⟨x.down,BooleanHardness.variables_cover _ _ _,rfl⟩
  have hs : BooleanHardness.NAESat cls ↔
      ∃ bits : ULift.{v} (BooleanHardness.Var n cs.length) → Bool,
        ∀ cl ∈ clsU, NotAllEqual (fun r => bits (cl r)) := by
    constructor
    · rintro ⟨bits,hbits⟩
      refine ⟨fun x => bits x.down,?_⟩
      intro cl hc
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
      exact hbits d hd
    · rintro ⟨bits,hbits⟩
      exact ⟨fun x => bits (ULift.up x),fun cl hc => hbits _ (List.mem_map.mpr ⟨cl,hc,rfl⟩)⟩
  obtain ⟨N,hN,hvlen,hclen⟩ := D.nae_reduction hh hq vs hv clsU
  refine ⟨N,(BooleanHardness.compile_correct cs).trans (hs.trans hN),?_,?_⟩
  · simpa [vs,clsU,cls,BooleanHardness.variables_length,BooleanHardness.compile_length] using hvlen
  · simpa [vs,clsU,cls,BooleanHardness.variables_length,BooleanHardness.compile_length] using hclen


end Section

/-- A finite actual domain gives ordinary disequality as its list test. -/
def ofFiniteDomain (o : X s) (L : A.Colour s t → Prop)
    (e : {x : X t // L (A.colour s t o x)} ≃ Fin q) : Section A s t q where
  anchor := o
  domainList := L
  diffList c := c ≠ A.identity t
  value := e
  onto := e.surjective
  diff_iff x y := by
    constructor
    · intro h he
      exact h ((A.identity_iff t x.val y.val).mpr (congrArg Subtype.val (e.injective he)))
    · intro h he
      exact h (congrArg e (Subtype.ext ((A.identity_iff t x.val y.val).mp he)))

theorem obstruction_of_finite_domain (o : X s) (L : A.Colour s t → Prop)
    [Finite {x : X t // L (A.colour s t o x)}]
    (hthree : ∃ f : Fin 3 → {x : X t // L (A.colour s t o x)}, Function.Injective f) :
    HasColouringObstruction A := by
  classical
  let T := {x : X t // L (A.colour s t o x)}
  let : Fintype T := Fintype.ofFinite T
  obtain ⟨f,hf⟩ := hthree
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin] at hcard
  exact ⟨s,t,Fintype.card T,hcard,⟨ofFiniteDomain o L (Fintype.equivFin T)⟩⟩

theorem obstruction_of_three_points (o : X s) (L : A.Colour s t → Prop)
    [Finite {x : X t // L (A.colour s t o x)}]
    (a b c : {x : X t // L (A.colour s t o x)}) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    HasColouringObstruction A :=
  obstruction_of_finite_domain o L ⟨_,LargeSections.three_injective a b c hab hbc hac⟩

theorem obstruction_reduction (h : HasColouringObstruction A) (hh : (full A).EdgeTransitive) :
    ∃ q, 3 ≤ q ∧ ∀ n (cs : List (BooleanHardness.Clause n)),
      ∃ N : FiniteListNetwork A, (BooleanHardness.Sat cs ↔ N.Sat) ∧
        N.varEnum.length = 1+q+(2*n+1+2*cs.length)+3*(n+3*cs.length) ∧
        N.constraints.length ≤ q+(2*n+1+2*cs.length)+3*(n+3*cs.length) +
          (q*q+(2*n+1+2*cs.length)*q+(n+3*cs.length)*(3*(q+4))) := by
  obtain ⟨s,t,q,hq,⟨D⟩⟩ := h
  exact ⟨q,hq,D.sat_reduction hh hq⟩

/-- The actual target fibre of one colour over a real anchor. -/
abbrev Fibre (A : Palette S X) (o : X s) (p : A.Colour s t) :=
  {y : X t // A.colour s t o y = p}

/-- The stabilizer orbit is exactly the colour fibre. -/
theorem orbit_iff_colour (hh : (full A).EdgeTransitive) (o : X s) (y z : X t) :
    (∃ a : Relabelling A, a.forward s o = o ∧ a.forward t y = z) ↔
      A.colour s t o z = A.colour s t o y := by
  constructor
  · rintro ⟨a,ho,hz⟩
    rw [← ho,← hz,a.preserves]
    -- Restore the anchor on the right, which the rewrite also changed.
    rw [ho]
  · intro h
    obtain ⟨a,_,ha⟩ := hh s t (o,y) (o,z) h.symm
    exact ⟨a,congrArg Prod.fst ha,congrArg Prod.snd ha⟩

abbrev AnchorOrbit (A : Palette S X) (o : X s) (y : X t) :=
  {z : X t // ∃ a : Relabelling A, a.forward s o = o ∧ a.forward t y = z}

def orbitEquiv (hh : (full A).EdgeTransitive) (o : X s) (y : X t) :
    AnchorOrbit A o y ≃ Fibre A o (A.colour s t o y) where
  toFun z := ⟨z.val,(orbit_iff_colour hh o y z.val).mp z.property⟩
  invFun z := ⟨z.val,(orbit_iff_colour hh o y z.val).mpr z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def Algebraic (A : Palette S X) (o : X s) (y : X t) : Prop :=
  Finite (Fibre A o (A.colour s t o y))

theorem algebraic_iff_finite_orbit (hh : (full A).EdgeTransitive) (o : X s) (y : X t) :
    Algebraic A o y ↔ Finite (AnchorOrbit A o y) := by
  constructor
  · intro h
    let _ : Finite (Fibre A o (A.colour s t o y)) := h
    exact Finite.of_injective _ (orbitEquiv hh o y).injective
  · intro h
    let _ := h
    exact Finite.of_injective _ (orbitEquiv hh o y).symm.injective

/-- Readout of algebraic points by a single typed list. -/
def algebraicList (A : Palette S X) (o : X s) (p : A.Colour s t) : Prop := Finite (Fibre A o p)

abbrev AlgebraicPoints (A : Palette S X) (o : X s) (t : S) := {y : X t // Algebraic A o y}

theorem algebraicPoints_finite (o : X s) (t : S) [Finite (A.Colour s t)] : Finite (AlgebraicPoints A o t) := by
  let C := {p : A.Colour s t // Finite (Fibre A o p)}
  let _ : ∀ p : C, Finite (Fibre A o p.val) := fun p => p.property
  let _ : Finite C := Finite.of_injective Subtype.val Subtype.val_injective
  let _ : Fintype C := Fintype.ofFinite C
  let _ : ∀ p : C, Fintype (Fibre A o p.val) := fun p => @Fintype.ofFinite _ p.property
  let f : AlgebraicPoints A o t → Σ p : C, Fibre A o p.val :=
    fun y => ⟨⟨A.colour s t o y.val,y.property⟩,⟨y.val,rfl⟩⟩
  exact Finite.of_injective f (fun y z he => Subtype.ext (congrArg (fun p : Σ p : C, Fibre A o p.val => p.2.val) he))

/-- With finitely many colours, the full algebraic target set is itself a
    finite list-domain, so three algebraic points give a mixed obstruction. -/
theorem algebraic_no_three (h : ¬ HasColouringObstruction A) (o : X s) (t : S)
    [Finite (A.Colour s t)] (a b c : AlgebraicPoints A o t) : a = b ∨ a = c ∨ b = c := by
  classical
  let _ : Finite {x : X t // algebraicList A o (A.colour s t o x)} := algebraicPoints_finite (A := A) o t
  by_contra hn
  push Not at hn
  exact h (obstruction_of_three_points o (algebraicList A o) a b c hn.1 hn.2.2 hn.2.1)

/-- An automorphism transports the finite list fibres, including empty ones. -/
def fibreEquiv (a : Relabelling A) (o : X s) (p : A.Colour s t) :
    Fibre A o p ≃ Fibre A (a.forward s o) p where
  toFun y := ⟨a.forward t y.val,by rw [a.preserves]; exact y.property⟩
  invFun y := ⟨a.backward t y.val,by
    have he := a.preserves s t o (a.backward t y.val)
    rw [a.forward_backward] at he
    exact he.symm.trans y.property⟩
  left_inv y := Subtype.ext (a.backward_forward t y.val)
  right_inv y := Subtype.ext (a.forward_backward t y.val)

theorem algebraic_relabel (a : Relabelling A) (o : X s) (y : X t) :
    Algebraic A (a.forward s o) (a.forward t y) ↔ Algebraic A o y := by
  unfold Algebraic
  rw [a.preserves]
  constructor
  · intro h
    let _ := h
    exact Finite.of_injective _ (fibreEquiv a o (A.colour s t o y)).injective
  · intro h
    let _ := h
    exact Finite.of_injective _ (fibreEquiv a o (A.colour s t o y)).symm.injective

/-- The more general mixed obstruction includes the earlier same-sort one. -/
theorem of_same_sort_obstruction (h : LargeSections.HasColouringObstruction A) :
    HasColouringObstruction A := by
  obtain ⟨r,q,hq,⟨D⟩⟩ := h
  exact ⟨r,r,q,hq,⟨⟨D.anchor,D.domainList,D.diffList,D.value,D.onto,D.diff_iff⟩⟩⟩

theorem algebraic_refl (x : X s) : Algebraic A x x := by
  unfold Algebraic
  have : Subsingleton (Fibre A x (A.colour s s x x)) := by
    constructor
    intro a b
    have read (z : Fibre A x (A.colour s s x x)) : x = z.val :=
      (A.identity_iff _ _ _).mp (z.property.trans ((A.identity_iff _ _ _).mpr rfl))
    exact Subtype.ext ((read a).symm.trans (read b))
  infer_instance

/-- Algebraicity over one real point is transitive, by the finite union of
    the transported second fibres above the finite first fibre. -/
theorem algebraic_trans (hh : (full A).EdgeTransitive) {r : S}
    {x : X s} {y : X t} {z : X r} (hxy : Algebraic A x y) (hyz : Algebraic A y z) :
    Algebraic A x z := by
  classical
  let C := Fibre A x (A.colour s t x y)
  let _ : Finite C := hxy
  let p := A.colour t r y z
  have hfinite (a : C) : Finite (Fibre A a.val p) := by
    obtain ⟨g,_,hg⟩ := hh s t (x,y) (x,a.val) a.property.symm
    have he : g.forward t y = a.val := congrArg Prod.snd hg
    rw [← he]
    let _ : Finite (Fibre A y p) := hyz
    exact Finite.of_injective _ (fibreEquiv g y p).symm.injective
  let _ : Fintype C := Fintype.ofFinite C
  let _ : ∀ a : C, Fintype (Fibre A a.val p) := fun a => @Fintype.ofFinite _ (hfinite a)
  have lifts (b : Fibre A x (A.colour s r x z)) : ∃ a : C, A.colour t r a.val b.val = p := by
    obtain ⟨g,hg⟩ := (orbit_iff_colour hh x z b.val).mpr b.property
    have ha : A.colour s t x (g.forward t y) = A.colour s t x y := by
      simpa only [hg.1] using g.preserves s t x y
    refine ⟨⟨g.forward t y,ha⟩,?_⟩
    simpa only [hg.2] using g.preserves t r y z
  let f (b : Fibre A x (A.colour s r x z)) : Σ a : C, Fibre A a.val p :=
    ⟨Classical.choose (lifts b),⟨b.val,Classical.choose_spec (lifts b)⟩⟩
  exact Finite.of_injective f (fun a b he => Subtype.ext (congrArg (fun c : Σ a : C, Fibre A a.val p => c.2.val) he))

/-- Any value given by an actual equivariant map is algebraic over its input;
    in fact its stabilizer orbit is a singleton. -/
theorem algebraic_of_equivariant (hh : (full A).EdgeTransitive) (f : X s → X t)
    (hf : ∀ (a : Relabelling A) x, f (a.forward s x) = a.forward t (f x)) (x : X s) :
    Algebraic A x (f x) := by
  apply (algebraic_iff_finite_orbit hh x (f x)).mpr
  have : Subsingleton (AnchorOrbit A x (f x)) := by
    constructor
    intro a b
    have read (z : AnchorOrbit A x (f x)) : f x = z.val := by
      obtain ⟨g,hx,hz⟩ := z.property
      simpa only [hx,hz] using hf g x
    exact Subtype.ext ((read a).symm.trans (read b))
  infer_instance

end NspFormalization.MixedFiniteFibres
