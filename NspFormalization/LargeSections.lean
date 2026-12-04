import NspFormalization.PrependObstruction
import NspFormalization.ObstructionReduction
import Mathlib.Data.Fintype.EquivFin

namespace NspFormalization.LargeSections

universe u v w
open OrderPlacement (RefSlot unaryAssignment refSlot_finite)
open CutGeometry
open BooleanCode (NotAllEqual)

/-- Finite graph constraints, allowing repetitions and loops in an input list. -/
def Colourable {B : Type v} (q : Nat) (edges : List (B × B)) : Prop :=
  ∃ f : B → Fin q, ∀ e ∈ edges, f e.1 ≠ f e.2

namespace GraphReduction

def bitColour (b : Bool) : Fin 3 := if b then 1 else 0

/-- The three auxiliary vertices of a clause form a triangle. -/
theorem triangle_iff (b : Fin 3 → Bool) : NotAllEqual b ↔
    ∃ z : Fin 3 → Fin 3, (∀ i j, i ≠ j → z i ≠ z j) ∧ ∀ i, z i ≠ bitColour (b i) := by
  have h : ∀ b : Fin 3 → Bool,
      (∃ i j : Fin 3, b i ≠ b j) ↔ ∃ z : Fin 3 → Fin 3,
        (∀ i j : Fin 3, i ≠ j → z i ≠ z j) ∧ (∀ i, z i ≠ bitColour (b i)) := by decide
  exact h b

inductive Vertex (B : Type v) (q m : Nat) where
  | ref : Fin q → Vertex B q m
  | base : B → Vertex B q m
  | aux : Fin m → Fin 3 → Vertex B q m

variable {B : Type v}

def referenceEdges (q m : Nat) : List (Vertex B q m × Vertex B q m) :=
  (List.finRange q).flatMap fun i => ((List.finRange q).filter fun j => decide (i ≠ j)).map fun j => (.ref i,.ref j)

def restrictEdges {q m : Nat} (bound : Nat) (x : Vertex B q m) : List (Vertex B q m × Vertex B q m) :=
  ((List.finRange q).filter fun j => decide (bound ≤ j.val)).map fun j => (x,.ref j)

def clauseEdges (q : Nat) (cs : List (Fin 3 → B)) (k : Fin cs.length) :
    List (Vertex B q cs.length × Vertex B q cs.length) :=
  (List.finRange 3).flatMap fun i =>
    [(.aux k i,.base (cs.get k i))] ++ restrictEdges 3 (.aux k i) ++
      ((List.finRange 3).filter fun j => decide (i ≠ j)).map fun j => (.aux k i,.aux k j)

def edges (q : Nat) (vs : List B) (cs : List (Fin 3 → B)) :
    List (Vertex B q cs.length × Vertex B q cs.length) :=
  referenceEdges q cs.length ++ vs.flatMap (fun x => restrictEdges 2 (.base x)) ++
    (List.finRange cs.length).flatMap (clauseEdges q cs)

def vertices (q : Nat) (vs : List B) (m : Nat) : List (Vertex B q m) :=
  (List.finRange q).map Vertex.ref ++ vs.map Vertex.base ++
    (List.finRange m).flatMap (fun k => (List.finRange 3).map (Vertex.aux k))

theorem vertices_cover (q m : Nat) (vs : List B) (hv : ∀ b, b ∈ vs) (x : Vertex B q m) :
    x ∈ vertices q vs m := by
  cases x with
  | ref i => exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩))))
  | base b => exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨b,hv b,rfl⟩))))
  | aux k i => exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨k,List.mem_finRange k,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩⟩))

theorem flatMap_length_bound {α : Type*} {β : Type*} (l : List α) (f : α → List β) (n : Nat)
    (h : ∀ a ∈ l, (f a).length ≤ n) : (l.flatMap f).length ≤ l.length*n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem vertices_length (q m : Nat) (vs : List B) : (vertices q vs m).length = q+vs.length+3*m := by
  have h (ks : List (Fin m)) : (ks.flatMap (fun k => (List.finRange 3).map (Vertex.aux (B := B) (q := q) k))).length = 3*ks.length := by
    induction ks with
    | nil => simp
    | cons k ks ih => simp [List.flatMap_cons,ih,Nat.mul_add]; omega
  simp [vertices,h,Nat.add_assoc]

theorem edges_bound (q : Nat) (vs : List B) (cs : List (Fin 3 → B)) :
    (edges q vs cs).length ≤ q*q+vs.length*q+cs.length*(3*(q+4)) := by
  have href : (referenceEdges (B := B) q cs.length).length ≤ q*q := by
    unfold referenceEdges
    simpa using flatMap_length_bound (List.finRange q) _ q (fun i _ => by simpa using List.length_filter_le (fun j => decide (i ≠ j)) (List.finRange q))
  have hrest {m : Nat} (n : Nat) (x : Vertex B q m) : (restrictEdges n x).length ≤ q := by
    unfold restrictEdges
    simpa using List.length_filter_le (fun j : Fin q => decide (n ≤ j.val)) (List.finRange q)
  have hb := flatMap_length_bound vs (fun x => restrictEdges 2 (Vertex.base (q := q) (m := cs.length) x)) q (fun x _ => hrest 2 (Vertex.base x))
  have hc : ∀ k : Fin cs.length, (clauseEdges q cs k).length ≤ 3*(q+4) := by
    intro k
    unfold clauseEdges
    have h := flatMap_length_bound (List.finRange 3) (fun i =>
      [(Vertex.aux (q := q) k i,Vertex.base (cs.get k i))] ++ restrictEdges 3 (.aux k i) ++
      ((List.finRange 3).filter fun j => decide (i ≠ j)).map fun j => (Vertex.aux k i,Vertex.aux k j)) (q+4) (by
        intro i _
        have hr := hrest 3 (Vertex.aux k i)
        have ht := List.length_filter_le (fun j : Fin 3 => decide (i ≠ j)) (List.finRange 3)
        simp only [List.length_append,List.length_cons,List.length_nil,List.length_map,List.length_finRange] at *
        omega)
    simpa using h
  have hcs := flatMap_length_bound (List.finRange cs.length) (clauseEdges q cs) (3*(q+4)) (fun k _ => hc k)
  simp only [edges,List.length_append,List.length_finRange] at *
  omega

/-- Exact edge constraints of the graph; the auxiliary triangle is private to
    each clause, even if its occurrences repeat variables. -/
def Valid (vs : List B) (cs : List (Fin 3 → B)) {q : Nat} (f : Vertex B q cs.length → Fin q) : Prop :=
  (∀ i j : Fin q, i ≠ j → f (.ref i) ≠ f (.ref j)) ∧
  (∀ x ∈ vs, ∀ j : Fin q, 2 ≤ j.val → f (.base x) ≠ f (.ref j)) ∧
  ∀ k : Fin cs.length, ∀ i : Fin 3,
    f (.aux k i) ≠ f (.base (cs.get k i)) ∧
    (∀ j : Fin q, 3 ≤ j.val → f (.aux k i) ≠ f (.ref j)) ∧
    (∀ j : Fin 3, i ≠ j → f (.aux k i) ≠ f (.aux k j))

theorem valid_iff_edges (q : Nat) (vs : List B) (cs : List (Fin 3 → B)) (f : Vertex B q cs.length → Fin q) :
    Valid vs cs f ↔ ∀ e ∈ edges q vs cs, f e.1 ≠ f e.2 := by
  simp only [Valid,edges,referenceEdges,restrictEdges,clauseEdges,List.forall_mem_append,List.forall_mem_flatMap,
    List.forall_mem_map,List.mem_finRange,List.mem_filter,decide_eq_true_eq,true_and,true_implies,
    List.forall_mem_cons,List.not_mem_nil,false_implies]
  constructor
  · rintro ⟨h1,h2,h3⟩
    exact ⟨⟨h1,h2⟩,fun k i => ⟨⟨⟨(h3 k i).1,fun _ => trivial⟩,(h3 k i).2.1⟩,(h3 k i).2.2⟩⟩
  · rintro ⟨⟨h1,h2⟩,h3⟩
    exact ⟨h1,h2,fun k i => ⟨(h3 k i).1.1.1,(h3 k i).1.2,(h3 k i).2⟩⟩

theorem nae_graph_iff (q : Nat) (hq : 3 ≤ q) (vs : List B) (hvs : ∀ x, x ∈ vs)
    (cs : List (Fin 3 → B)) :
    (∃ b : B → Bool, ∀ c ∈ cs, NotAllEqual (fun i => b (c i))) ↔ Colourable q (edges q vs cs) := by
  classical
  constructor
  · rintro ⟨b,hb⟩
    have haux (k : Fin cs.length) := (triangle_iff (fun i => b (cs.get k i))).mp (hb _ (List.get_mem _ _))
    let aux (k : Fin cs.length) := Classical.choose (haux k)
    have hspec (k : Fin cs.length) := Classical.choose_spec (haux k)
    let f : Vertex B q cs.length → Fin q := fun x => match x with
      | .ref i => i
      | .base x => Fin.castLE hq (bitColour (b x))
      | .aux k i => Fin.castLE hq (aux k i)
    refine ⟨f,(valid_iff_edges q vs cs f).mp ⟨fun _ _ h => h,?_,?_⟩⟩
    · intro x _ j hj he
      have he' := congrArg Fin.val he
      change (bitColour (b x)).val = j.val at he'
      cases h : b x <;> simp [bitColour,h] at he' <;> omega
    · intro k i
      refine ⟨fun he => (hspec k).2 i (Fin.ext (congrArg (fun z : Fin q => z.val) he)),?_,?_⟩
      · intro j hj he
        have he' : (aux k i).val = j.val := congrArg Fin.val he
        exact (Nat.not_lt_of_ge hj) (he' ▸ (aux k i).isLt)
      · intro j hne he
        exact (hspec k).1 i j hne (Fin.ext (congrArg (fun z : Fin q => z.val) he))
  · rintro ⟨f,hf⟩
    have hv := (valid_iff_edges q vs cs f).mpr hf
    let r : Fin q → Fin q := fun i => f (.ref i)
    have hr : Function.Injective r := fun _ _ he => by by_contra hn; exact hv.1 _ _ hn he
    let e := Equiv.ofBijective r ⟨hr,Finite.injective_iff_surjective.mp hr⟩
    let g : Vertex B q cs.length → Fin q := fun x => e.symm (f x)
    have hg : Valid vs cs g := by
      refine ⟨fun i j h he => hv.1 i j h (e.symm.injective he),?_,?_⟩
      · intro x hx j hj he
        exact hv.2.1 x hx j hj (e.symm.injective he)
      · intro k i
        exact ⟨fun he => (hv.2.2 k i).1 (e.symm.injective he),
          fun j hj he => (hv.2.2 k i).2.1 j hj (e.symm.injective he),
          fun j hj he => (hv.2.2 k i).2.2 j hj (e.symm.injective he)⟩
    have gref (i : Fin q) : g (.ref i) = i := e.symm_apply_apply i
    have small (x : B) : (g (.base x)).val < 2 := by
      by_contra hn
      exact hg.2.1 x (hvs x) (g (.base x)) (by omega) (gref _).symm
    have auxSmall (k : Fin cs.length) (i : Fin 3) : (g (.aux k i)).val < 3 := by
      by_contra hn
      exact (hg.2.2 k i).2.1 (g (.aux k i)) (by omega) (gref _).symm
    let b (x : B) : Bool := decide ((g (.base x)).val = 1)
    have read (x : B) : g (.base x) = Fin.castLE hq (bitColour (b x)) := by
      apply Fin.ext
      by_cases h : (g (.base x)).val = 1
      · simp [b,bitColour,h]
      · have h0 : (g (.base x)).val = 0 := by have := small x; omega
        simp [b,bitColour,h0]
    refine ⟨b,?_⟩
    intro c hc
    obtain ⟨k,hk⟩ := List.get_of_mem hc
    rw [← hk]
    apply (triangle_iff _).mpr
    let z (i : Fin 3) : Fin 3 := ⟨(g (.aux k i)).val,auxSmall k i⟩
    refine ⟨z,?_,?_⟩
    · intro i j hne he
      exact (hg.2.2 k i).2.2 j hne (Fin.ext (congrArg (fun z : Fin 3 => z.val) he))
    · intro i he
      apply (hg.2.2 k i).1
      rw [read]
      exact Fin.ext (congrArg (fun z : Fin 3 => z.val) he)

end GraphReduction

variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X} {s : S} {q : Nat}

/-- A finite colour domain, with one anchored membership list and one
    relative disequality list. Multiple real representatives are allowed. -/
structure Section (A : Palette S X) (s : S) (q : Nat) where
  anchor : X s
  domainList : A.Colour s s → Prop
  diffList : A.Colour s s → Prop
  value : {x : X s // domainList (A.colour s s anchor x)} → Fin q
  onto : Function.Surjective value
  diff_iff : ∀ x y, diffList (A.colour s s x.val y.val) ↔ value x ≠ value y

def HasColouringObstruction (A : Palette S X) : Prop :=
  ∃ s q, 3 ≤ q ∧ Nonempty (Section A s q)

namespace Section
variable (D : Section A s q) {B : Type v}

abbrev Domain (D : Section A s q) := {x : X s // D.domainList (A.colour s s D.anchor x)}

abbrev Var (s : S) (B : Type v) := FrameAnd (RefSlot.{u,v} s) (fun t => B × RefSlot.{u,v} s t)

abbrev root (s : S) (B : Type v) : Var s B s := .inl ⟨⟨rfl⟩⟩
abbrev arg (s : S) (b : B) : Var s B s := .inr (b,⟨⟨rfl⟩⟩)

def edge (x y : Var s B s) (allowed : A.Colour s s → Prop) : BinaryConstraint A (Var s B) := ⟨s,s,x,y,allowed⟩

def constraints (vs : List B) (es : List (B × B)) : List (BinaryConstraint A (Var s B)) :=
  vs.map (fun x => edge (root s B) (arg s x) D.domainList) ++
    es.map (fun e => edge (arg s e.1) (arg s e.2) D.diffList)

def varEnum (s : S) (vs : List B) : List (Sigma (Var s B)) :=
  ⟨s,root s B⟩ :: vs.map (fun b => ⟨s,arg s b⟩)

theorem varEnum_cover (vs : List B) (hvs : ∀ x, x ∈ vs) : ∀ x, x ∈ varEnum s vs := by
  rintro ⟨t,⟨⟨⟨ht⟩⟩⟩ | ⟨b,⟨⟨ht⟩⟩⟩⟩ <;> subst t
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b,hvs b,rfl⟩)

def network (vs : List B) (hvs : ∀ x, x ∈ vs) (es : List (B × B)) : FiniteListNetwork A :=
  ⟨Var s B,varEnum s vs,varEnum_cover vs hvs,D.constraints vs es⟩

theorem network_counts (vs : List B) (hvs : ∀ x, x ∈ vs) (es : List (B × B)) :
    (D.network vs hvs es).varEnum.length = 1+vs.length ∧
    (D.network vs hvs es).constraints.length = vs.length+es.length := by
  simp [network,varEnum,constraints,Nat.add_comm]

/-- Align the freely assigned anchor to the specified one. -/
theorem align (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J) (x : X s) :
    ∃ a : Relabelling A, a.forward s x = D.anchor := by
  have same : ∀ t u p r, A.colour t u (unaryAssignment x t p) (unaryAssignment x u r) =
      A.colour t u (unaryAssignment D.anchor t p) (unaryAssignment D.anchor u r) := by
    rintro t u ⟨⟨ht⟩⟩ ⟨⟨hu⟩⟩
    subst t; subst u
    exact ((A.identity_iff _ _ _).mpr rfl).trans ((A.identity_iff _ _ _).mpr rfl).symm
  obtain ⟨a,ha⟩ := relocates_of_homogeneous hh (refSlot_finite s) (unaryAssignment x) (unaryAssignment D.anchor) same
  exact ⟨a,ha s ⟨⟨rfl⟩⟩⟩

theorem network_correct (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (vs : List B) (hvs : ∀ x, x ∈ vs) (es : List (B × B)) :
    Colourable q es ↔ (D.network vs hvs es).Sat := by
  classical
  constructor
  · rintro ⟨f,hf⟩
    let p (x : B) : D.Domain := Classical.choose (D.onto (f x))
    have hp (x : B) : D.value (p x) = f x := Classical.choose_spec (D.onto (f x))
    let g : Assignment (Var s B) X := fun r x => match x with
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
    obtain ⟨a,ha⟩ := D.align hh (f s (root s B))
    let g : Assignment (Var s B) X := fun t x => a.forward t (f t x)
    have hg (c : BinaryConstraint A (Var s B)) (hc : c ∈ D.constraints vs es) : c.Holds g :=
      c.relabel_holds f a (hf c hc)
    have dom (x : B) : D.domainList (A.colour s s D.anchor (g s (arg s x))) := by
      rw [← ha]
      exact hg (edge (root s B) (arg s x) D.domainList) (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨x,hvs x,rfl⟩)))
    let p (x : B) : D.Domain := ⟨g s (arg s x),dom x⟩
    refine ⟨fun x => D.value (p x),?_⟩
    intro e he
    apply (D.diff_iff (p e.1) (p e.2)).mp
    exact hg (edge (arg s e.1) (arg s e.2) D.diffList) (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨e,he,rfl⟩)))

/-- A finite three-or-more-class obstruction gives an actual list network
    for each NAE instance, with the anchor eliminated. -/
theorem nae_reduction (D : Section A s q) (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J) (hq : 3 ≤ q)
    (vs : List B) (hvs : ∀ x, x ∈ vs) (cs : List (Fin 3 → B)) :
    ∃ N : FiniteListNetwork A,
      ((∃ b : B → Bool, ∀ c ∈ cs, NotAllEqual (fun i => b (c i))) ↔ N.Sat) ∧
      N.varEnum.length = 1+q+vs.length+3*cs.length ∧
      N.constraints.length ≤ q+vs.length+3*cs.length + (q*q+vs.length*q+cs.length*(3*(q+4))) := by
  let gs := GraphReduction.vertices q vs cs.length
  let es := GraphReduction.edges q vs cs
  let hv := GraphReduction.vertices_cover q cs.length vs hvs
  let N := D.network gs hv es
  have hcount := D.network_counts gs hv es
  have hlen := GraphReduction.vertices_length q cs.length vs
  have hedge := GraphReduction.edges_bound q vs cs
  refine ⟨N,(GraphReduction.nae_graph_iff q hq vs hvs cs).trans (D.network_correct hh gs hv es),?_,?_⟩
  · change (D.network gs hv es).varEnum.length = _
    rw [hcount.1,show gs.length = q+vs.length+3*cs.length from hlen]
    omega
  · change (D.network gs hv es).constraints.length ≤ _
    rw [hcount.2,show gs.length = q+vs.length+3*cs.length from hlen]
    exact Nat.add_le_add_left hedge _

/-- Compose the checked signed-clause compiler with the graph construction. -/
theorem sat_reduction (D : Section A s q) (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J) (hq : 3 ≤ q)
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

open CoordinateCharts.Coordinate (restrictedSetoid)

def cutDomainList (F : Setoid (X s)) (c : A.Colour s s) : Prop :=
  ∃ x y, F.r x y ∧ A.colour s s x y = c

def cutDiffList (E F : Setoid (X s)) (c : A.Colour s s) : Prop :=
  ∃ x y, F.r x y ∧ ¬ E.r x y ∧ A.colour s s x y = c

theorem cutDomainList_iff (F : Setoid (X s)) (hF : ColourInvariant (A.colour s s) F) (x y : X s) :
    cutDomainList (A := A) F (A.colour s s x y) ↔ F.r x y := by
  constructor
  · rintro ⟨a,b,hab,hcol⟩
    exact (hF _ _ _ _ hcol).mp hab
  · exact fun h => ⟨x,y,h,rfl⟩

theorem cutDiffList_iff (E F : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (hF : ColourInvariant (A.colour s s) F) (x y : X s) :
    cutDiffList (A := A) E F (A.colour s s x y) ↔ F.r x y ∧ ¬ E.r x y := by
  constructor
  · rintro ⟨a,b,hab,hne,hcol⟩
    exact ⟨(hF _ _ _ _ hcol).mp hab,fun he => hne ((hE _ _ _ _ hcol).mpr he)⟩
  · exact fun h => ⟨x,y,h.1,h.2,rfl⟩

/-- Relative disequality is the actual colour list F\E, read on one F-class. -/
def ofCuts (E F : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (hF : ColourInvariant (A.colour s s) F) (o : X s)
    (e : Quotient (restrictedSetoid E F o) ≃ Fin q) : Section A s q := by
  let p := fun x : {x : X s // cutDomainList (A := A) F (A.colour s s o x)} =>
    (⟨x.val,(cutDomainList_iff F hF o x.val).mp x.property⟩ : CutClass F o)
  refine ⟨o,cutDomainList F,cutDiffList E F,fun x => e (Quotient.mk _ (p x)),?_,?_⟩
  · intro j
    obtain ⟨r,hr⟩ := e.surjective j
    induction r using Quotient.inductionOn with
    | _ x => exact ⟨⟨x.val,(cutDomainList_iff F hF o x.val).mpr x.property⟩,hr⟩
  · intro x y
    have hx := (cutDomainList_iff F hF o x.val).mp x.property
    have hy := (cutDomainList_iff F hF o y.val).mp y.property
    have hxy := F.iseqv.trans (F.iseqv.symm hx) hy
    rw [cutDiffList_iff E F hE hF]
    constructor
    · intro h he
      exact h.2 (@Quotient.exact (CutClass F o) (restrictedSetoid E F o) (p x) (p y) (e.injective he))
    · intro h
      exact ⟨hxy,fun he => h (congrArg e (Quotient.sound he))⟩

/-- The special case of a finite anchored list-domain, with ordinary disequality. -/
def ofFiniteDomain (o : X s) (L : A.Colour s s → Prop)
    (e : {x : X s // L (A.colour s s o x)} ≃ Fin q) : Section A s q where
  anchor := o
  domainList := L
  diffList c := c ≠ A.identity s
  value := e
  onto := e.surjective
  diff_iff x y := by
    constructor
    · intro h he
      exact h ((A.identity_iff s x.val y.val).mpr (congrArg Subtype.val (e.injective he)))
    · intro h he
      exact h (congrArg e (Subtype.ext ((A.identity_iff s x.val y.val).mp he)))

theorem obstruction_of_finite_cut (E F : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (hF : ColourInvariant (A.colour s s) F) (o : X s)
    [Finite (Quotient (restrictedSetoid E F o))]
    (hthree : ∃ f : Fin 3 → Quotient (restrictedSetoid E F o), Function.Injective f) :
    HasColouringObstruction A := by
  classical
  let T := Quotient (restrictedSetoid E F o)
  let : Fintype T := Fintype.ofFinite T
  obtain ⟨f,hf⟩ := hthree
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin] at hcard
  exact ⟨s,Fintype.card T,hcard,⟨ofCuts E F hE hF o (Fintype.equivFin T)⟩⟩

theorem obstruction_of_finite_domain (o : X s) (L : A.Colour s s → Prop)
    [Finite {x : X s // L (A.colour s s o x)}]
    (hthree : ∃ f : Fin 3 → {x : X s // L (A.colour s s o x)}, Function.Injective f) :
    HasColouringObstruction A := by
  classical
  let T := {x : X s // L (A.colour s s o x)}
  let : Fintype T := Fintype.ofFinite T
  obtain ⟨f,hf⟩ := hthree
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin] at hcard
  exact ⟨s,Fintype.card T,hcard,⟨ofFiniteDomain o L (Fintype.equivFin T)⟩⟩

/-- Three distinct representatives suffice for the lower bound on cardinality. -/
theorem three_injective {T : Type*} (a b c : T) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Function.Injective (BooleanHardness.triple a b c) := by
  intro i j h
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    simp_all [BooleanHardness.triple,Ne.symm hab,Ne.symm hbc,Ne.symm hac]

theorem obstruction_of_three_classes (E F : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (hF : ColourInvariant (A.colour s s) F) (o : X s)
    [Finite (Quotient (restrictedSetoid E F o))] (a b c : CutClass F o)
    (hab : ¬ E.r a.val b.val) (hbc : ¬ E.r b.val c.val) (hac : ¬ E.r a.val c.val) : HasColouringObstruction A := by
  let mk := Quotient.mk (restrictedSetoid E F o)
  have distinct (x y : CutClass F o) (h : ¬ E.r x.val y.val) : mk x ≠ mk y := by
    intro he
    apply h
    exact @Quotient.exact (CutClass F o) (restrictedSetoid E F o) x y he
  exact obstruction_of_finite_cut E F hE hF o ⟨_,three_injective (mk a) (mk b) (mk c)
    (distinct a b hab) (distinct b c hbc) (distinct a c hac)⟩

theorem obstruction_of_three_points (o : X s) (L : A.Colour s s → Prop)
    [Finite {x : X s // L (A.colour s s o x)}]
    (a b c : {x : X s // L (A.colour s s o x)}) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    HasColouringObstruction A :=
  obstruction_of_finite_domain o L ⟨_,three_injective a b c hab hbc hac⟩

/-- The finite obstruction gives uniform satisfiability equivalence and
    affine-linear bounds for a fixed number of classes. -/
theorem obstruction_reduction (h : HasColouringObstruction A)
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J) :
    ∃ q, 3 ≤ q ∧ ∀ n (cs : List (BooleanHardness.Clause n)),
      ∃ N : FiniteListNetwork A, (BooleanHardness.Sat cs ↔ N.Sat) ∧
        N.varEnum.length = 1+q+(2*n+1+2*cs.length)+3*(n+3*cs.length) ∧
        N.constraints.length ≤ q+(2*n+1+2*cs.length)+3*(n+3*cs.length) +
          (q*q+(2*n+1+2*cs.length)*q+(n+3*cs.length)*(3*(q+4))) := by
  obtain ⟨s,q,hq,⟨D⟩⟩ := h
  exact ⟨q,hq,D.sat_reduction hh hq⟩

end NspFormalization.LargeSections
