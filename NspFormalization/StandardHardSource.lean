import NspFormalization.StandardNetwork
import NspFormalization.MixedFiniteFibres
import CslibFrontier.Computability.Complexity.Problems.ExactThreeSAT
import CslibFrontier.Computability.Complexity.Problems.Coloring

namespace NspFormalization.StandardHardSource

open Cslib.Logic.PL Cslib.Complexity

/-- Read native binary variable names by first occurrence, never by their
    numerical maximum. The extra position provides a total literal map. -/
def num (F : CNF Nat) : Nat := F.vars.length + 1

def name (F : CNF Nat) (n : Nat) : Fin (num F) :=
  ⟨F.vars.idxOf n, Nat.lt_succ_of_le (List.idxOf_le_length)⟩

def lit (F : CNF Nat) (l : Literal Nat) : BooleanHardness.Literal (num F) :=
  (name F l.1,l.2)

def readClause (F : CNF Nat) (c : Clause Nat) : BooleanHardness.Clause (num F) :=
  fun i => lit F (c.getD i.val (0,false))

def read (F : CNF Nat) : List (BooleanHardness.Clause (num F)) := F.map (readClause F)

def exactValid (F : CNF Nat) : Bool := F.all fun c => decide (c.length = 3)

theorem exactValid_iff (F : CNF Nat) : exactValid F = true ↔ ∀ c ∈ F, c.length = 3 := by
  simp [exactValid,List.all_eq_true]

theorem lit_iff (F : CNF Nat) (a : Fin (num F) → Bool) (l : Literal Nat) :
    BooleanHardness.literalValue a (lit F l) = true ↔ a (name F l.1) = l.2 := by
  rcases l with ⟨n,b⟩
  cases b <;> simp [BooleanHardness.literalValue,lit]

theorem var_mem (F : CNF Nat) (c : Clause Nat) (hc : c ∈ F) (l : Literal Nat) (hl : l ∈ c) :
    l.1 ∈ F.vars := by
  exact List.mem_map.mpr ⟨l,List.mem_flatten.mpr ⟨c,hc,hl⟩,rfl⟩

theorem readClause_mem (c : Clause Nat) (h : c.length = 3) (i : Fin 3) :
    c.getD i.val (0,false) ∈ c := by
  have hi : i.val < c.length := by omega
  rw [List.getD_eq_getElem c (0,false) hi]
  exact List.getElem_mem hi

theorem readClause_surj (c : Clause Nat) (h : c.length = 3) (l : Literal Nat) (hl : l ∈ c) :
    ∃ i : Fin 3, c.getD i.val (0,false) = l := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hl
  refine ⟨⟨i.val, by omega⟩,?_⟩
  rw [List.getD_eq_getElem c (0,false) i.isLt]
  exact hi

/-- The native exact-three-literal source allows repeated variables, and its
    signed-literal semantics agrees with the existing Boolean compiler. -/
theorem exactThreeSAT_iff (F : CNF Nat) : F ∈ ExactThreeSAT ↔
    exactValid F = true ∧ BooleanHardness.Sat (read F) := by
  rw [ExactThreeSAT,Set.mem_ofPred_eq,exactValid_iff]
  apply and_congr_right
  intro hwidth
  constructor
  · rintro ⟨a,ha⟩
    let b : Fin (num F) → Bool := fun i => a (F.vars.getD i.val 0)
    have hb (n : Nat) (hn : n ∈ F.vars) : b (name F n) = a n := by
      change a (F.vars.getD (F.vars.idxOf n) 0) = a n
      rw [List.getD_idxOf hn 0]
    refine ⟨b,?_⟩
    intro d hd
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
    obtain ⟨l,hl,he⟩ := (Clause.eval_eq_true_iff a c).mp ((CNF.eval_eq_true_iff a F).mp ha c hc)
    obtain ⟨i,hi⟩ := readClause_surj c (hwidth c hc) l hl
    refine ⟨i,?_⟩
    change BooleanHardness.literalValue b (lit F (c.getD i.val (0,false))) = true
    rw [hi,lit_iff,hb _ (var_mem F c hc l hl)]
    exact he
  · rintro ⟨b,hb⟩
    let a : Nat → Bool := fun n => b (name F n)
    refine ⟨a,(CNF.eval_eq_true_iff a F).mpr ?_⟩
    intro c hc
    obtain ⟨i,hi⟩ := hb (readClause F c) (List.mem_map.mpr ⟨c,hc,rfl⟩)
    change BooleanHardness.literalValue b (lit F (c.getD i.val (0,false))) = true at hi
    exact (Clause.eval_eq_true_iff a c).mpr ⟨_,readClause_mem c (hwidth c hc) i,(lit_iff F b _).mp hi⟩

/-- For at-most-three CNF, use the standard library's verified padding.
    Empty clauses stay malformed for the exact-three guard and are rejected. -/
theorem threeSAT_iff (F : CNF Nat) : F ∈ ThreeSAT ↔
    exactValid (toExactThreeSAT F) = true ∧ BooleanHardness.Sat (read (toExactThreeSAT F)) :=
  (mem_ExactThreeSAT_toExactThreeSAT_iff F).symm.trans (exactThreeSAT_iff _)

/-- The native graph semantics includes only adjacent declared vertices.
    Enumerate them directly using the standard executable adjacency test. -/
def graphPairs (G : Graph) : List (Nat × Nat) :=
  G.vertices.flatMap fun u => (G.vertices.filter (G.adjBool u)).map (fun v => (u,v))

theorem mem_graphPairs (G : Graph) (u v : Nat) : (u,v) ∈ graphPairs G ↔
    u ∈ G.vertices ∧ v ∈ G.vertices ∧ G.toSimpleGraph.Adj u v := by
  constructor
  · intro h
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
    injection he with hu hv
    subst a; subst b
    obtain ⟨hb,hE⟩ := List.mem_filter.mp hb
    exact ⟨ha,hb,(Graph.adjBool_eq_true_iff G u v).mp hE⟩
  · rintro ⟨hu,hv,he⟩
    exact List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨v,
      List.mem_filter.mpr ⟨hv,(Graph.adjBool_eq_true_iff G u v).mpr he⟩,rfl⟩⟩

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

/-- Explicit native CSP for one fixed finite section. The anchor uses name
    zero and vertex n uses n+1, so it remains a free network variable. -/
def graphCompile (s t : S) (L : A.Colour s t → Bool) (M : A.Colour t t → Bool)
    (G : Graph) : CSP (StandardNetwork.Rel A) Nat :=
  ⟨.inl s,[0]⟩ :: ((G.vertices.map fun n => ⟨.inr ⟨s,t,L⟩,[0,n+1]⟩) ++
    ((graphPairs G).map fun e => ⟨.inr ⟨t,t,M⟩,[e.1+1,e.2+1]⟩))

theorem graphCompile_wellFormed (s t : S) (L : A.Colour s t → Bool)
    (M : A.Colour t t → Bool) (G : Graph) :
    (graphCompile s t L M G).WellFormed (StandardNetwork.arity A) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl|hc
  · rfl
  · rcases List.mem_append.mp hc with hc|hc <;> obtain ⟨e,_,rfl⟩ := List.mem_map.mp hc <;> rfl

variable [DecidableEq S]

/-- A direct native graph compiler, using the existing actual section's
    onto and relative-disequality readouts. No loop or undeclared edge is
    accidentally interpreted as a disequality constraint. -/
theorem graphCompile_correct {s t : S} {q : Nat} (D : MixedFiniteFibres.Section A s t q)
    (hh : (BinaryExtraction.full A).EdgeTransitive)
    (L : A.Colour s t → Bool) (M : A.Colour t t → Bool)
    (hL : ∀ c, L c = true ↔ D.domainList c) (hM : ∀ c, M c = true ↔ D.diffList c)
    (G : Graph) : G ∈ KColoring q ↔ graphCompile s t L M G ∈ StandardNetwork.problem A := by
  classical
  rw [mem_KColoring_iff,StandardNetwork.problem,ExactCSPSAT.mem_iff,
    and_iff_right (graphCompile_wellFormed s t L M G)]
  constructor
  · rintro ⟨col,hbound,hcol⟩
    let p (n : Nat) (hn : n ∈ G.vertices) : D.Domain := Classical.choose (D.onto ⟨col n,hbound n hn⟩)
    have hp (n : Nat) (hn : n ∈ G.vertices) : D.value (p n hn) = ⟨col n,hbound n hn⟩ :=
      Classical.choose_spec (D.onto ⟨col n,hbound n hn⟩)
    let f : Nat → Sigma X := fun n => match n with
      | 0 => ⟨s,D.anchor⟩
      | k+1 => if h : k ∈ G.vertices then ⟨t,(p k h).val⟩ else ⟨s,D.anchor⟩
    have h0 : f 0 = ⟨s,D.anchor⟩ := rfl
    have hf (n : Nat) (hn : n ∈ G.vertices) : f (n+1) = ⟨t,(p n hn).val⟩ := by
      simp [f,hn]
    refine ⟨f,(StandardNetwork.eval_iff A _ f).mpr ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact (StandardNetwork.guard_iff A s _).mpr (congrArg Sigma.fst h0)
    · rcases List.mem_append.mp hc with hc|hc
      · obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hc
        exact (StandardNetwork.edge_iff A s t L (f 0) (f (n+1))).mpr
          ⟨D.anchor,(p n hn).val,h0,hf n hn,(hL _).mpr (p n hn).property⟩
      · obtain ⟨⟨u,v⟩,he,rfl⟩ := List.mem_map.mp hc
        obtain ⟨hu,hv,hadj⟩ := (mem_graphPairs G u v).mp he
        refine (StandardNetwork.edge_iff A t t M (f (u+1)) (f (v+1))).mpr
          ⟨(p u hu).val,(p v hv).val,hf u hu,hf v hv,(hM _).mpr ?_⟩
        apply (D.diff_iff (p u hu) (p v hv)).mpr
        rw [hp u hu,hp v hv]
        intro eq
        exact hcol u hu v hv hadj (congrArg Fin.val eq)
  · rintro ⟨f,hf⟩
    have he := (StandardNetwork.eval_iff A _ f).mp hf
    have hs : (f 0).1 = s := (StandardNetwork.guard_iff A s _).mp
      (he ⟨.inl s,[0]⟩ (by simp [graphCompile]))
    let o : X s := hs ▸ (f 0).2
    have h0 : f 0 = ⟨s,o⟩ := StandardNetwork.tag_cast (f 0) s hs
    have domain (n : Nat) (hn : n ∈ G.vertices) :
        ∃ y : X t, f (n+1) = ⟨t,y⟩ ∧ D.domainList (A.colour s t o y) := by
      have h := he ⟨.inr ⟨s,t,L⟩,[0,n+1]⟩ (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_map.mpr ⟨n,hn,rfl⟩)))
      obtain ⟨a,y,ha,hy,hl⟩ := (StandardNetwork.edge_iff A s t L (f 0) (f (n+1))).mp h
      have hao : a = o := by
        have e : (⟨s,a⟩ : Sigma X) = ⟨s,o⟩ := ha.symm.trans h0
        simpa using e
      exact ⟨y,hy,(hL _).mp (hao ▸ hl)⟩
    let y (n : Nat) (hn : n ∈ G.vertices) : X t := Classical.choose (domain n hn)
    have hy (n : Nat) (hn : n ∈ G.vertices) := Classical.choose_spec (domain n hn)
    obtain ⟨a,_,ha⟩ := hh s s (o,o) (D.anchor,D.anchor)
      (((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm))
    have ho : a.forward s o = D.anchor := congrArg Prod.fst ha
    let p (n : Nat) (hn : n ∈ G.vertices) : D.Domain := ⟨a.forward t (y n hn),by
      rw [← ho,a.preserves]
      exact (hy n hn).2⟩
    refine ⟨fun n => if h : n ∈ G.vertices then (D.value (p n h)).val else 0,?_,?_⟩
    · intro n hn
      simp only [hn,dite_true]
      exact (D.value (p n hn)).isLt
    · intro u hu v hv hadj
      simp only [hu,hv,dite_true]
      have hm := (mem_graphPairs G u v).mpr ⟨hu,hv,hadj⟩
      have h := he ⟨.inr ⟨t,t,M⟩,[u+1,v+1]⟩ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_map.mpr ⟨(u,v),hm,rfl⟩)))
      obtain ⟨b,c,hb,hc,hdiff⟩ := (StandardNetwork.edge_iff A t t M (f (u+1)) (f (v+1))).mp h
      have hbu : b = y u hu := by
        have e : (⟨t,b⟩ : Sigma X) = ⟨t,y u hu⟩ := hb.symm.trans (hy u hu).1
        simpa using e
      have hcv : c = y v hv := by
        have e : (⟨t,c⟩ : Sigma X) = ⟨t,y v hv⟩ := hc.symm.trans (hy v hv).1
        simpa using e
      have hneq : D.value (p u hu) ≠ D.value (p v hv) := by
        apply (D.diff_iff (p u hu) (p v hv)).mp
        change D.diffList (A.colour t t (a.forward t (y u hu)) (a.forward t (y v hv)))
        rw [a.preserves,← hbu,← hcv]
        exact (hM _).mp hdiff
      intro eq
      exact hneq (Fin.ext eq)


open BooleanCode (Copies NotAllEqual naeOccurrences)

/-- The finite data of a fixed pp interpretation. Enumerations are supplied
    once with the template and used to compile all input formulas. -/
structure PPData (A : Palette.{0,v,0} S X) where
  J : S → Type v
  V : S → Type v
  g : Assignment J X
  C : BooleanCode X V
  P : PPDefinition A g C.NAERelation
  frame : List (Sigma J)
  frameCover : ∀ x, x ∈ frame
  args : List (Sigma (Copies V 3))
  argsCover : ∀ x, x ∈ args
  terminals : List (Sigma V)
  terminalsCover : ∀ x, x ∈ terminals
  gadget : List (Sigma P.Var)
  gadgetCover : ∀ x, x ∈ gadget

omit [DecidableEq S] in
theorem ppData_nonempty (h : CoordinateCharts.Coordinate.HasNAEObstruction A) :
    Nonempty (PPData A) := by
  obtain ⟨J,V,g,⟨frame,hframe⟩,⟨vs,hvs⟩,C,⟨P⟩⟩ := h
  obtain ⟨args,hargs⟩ := BooleanCode.copies_finite (show FiniteFamily V from ⟨vs,hvs⟩) 3
  obtain ⟨gadget,hgadget⟩ := P.finite
  exact ⟨⟨J,V,g,C,P,frame,hframe,args,hargs,vs,hvs,gadget,hgadget⟩⟩

namespace PPData
variable (D : PPData A) {Q : Type v}

/-- Shared variables for the Boolean variables, and a private copy of the
    finite gadget per clause. The entire frame is shared, not pinned in
    the native instance. -/
def enum (qs : List Q) (cls : List (Fin 3 → Q)) :
    List (Sigma (D.P.CompiledVar (naeOccurrences (V := D.V) cls))) :=
  let occ := naeOccurrences (V := D.V) cls
  (D.frame.map fun p => ⟨p.1,D.P.frameNode occ p.1 p.2⟩) ++
  (qs.flatMap fun q => D.terminals.map fun p => ⟨p.1,D.P.sharedNode occ p.1 (q,p.2)⟩) ++
  ((List.finRange occ.length).flatMap fun r => D.gadget.map fun p =>
    ⟨p.1,D.P.privateNode occ r p.1 p.2⟩)

omit [DecidableEq S] in
theorem enum_cover (qs : List Q) (hqs : ∀ x, x ∈ qs) (cls : List (Fin 3 → Q)) :
    ∀ x, x ∈ D.enum qs cls := by
  rintro ⟨s,x | (⟨q,x⟩ | ⟨r,x⟩)⟩
  · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
      (List.mem_map.mpr ⟨⟨s,x⟩,D.frameCover _,rfl⟩))))
  · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
      (List.mem_flatMap.mpr ⟨q,hqs q,List.mem_map.mpr ⟨⟨s,x⟩,D.terminalsCover _,rfl⟩⟩))))
  · exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
      ⟨r,List.mem_finRange r,List.mem_map.mpr ⟨⟨s,x⟩,D.gadgetCover _,rfl⟩⟩))

def network (qs : List Q) (hqs : ∀ x, x ∈ qs) (cls : List (Fin 3 → Q)) : FiniteListNetwork A :=
  ⟨D.P.CompiledVar (naeOccurrences cls),D.enum qs cls,D.enum_cover qs hqs cls,
    D.P.compile (naeOccurrences cls) D.frame D.args⟩

omit [DecidableEq S] in
theorem network_correct (hh : Relocates A D.J) (qs : List Q) (hqs : ∀ x, x ∈ qs)
    (cls : List (Fin 3 → Q)) :
    (∃ bits : Q → Bool, ∀ c ∈ cls, NotAllEqual (fun i => bits (c i))) ↔ (D.network qs hqs cls).Sat :=
  D.C.nae_compiled_iff D.P cls D.frame D.args D.frameCover D.argsCover hh

/-- Concrete enumeration of the Boolean variables and their positive NAE
    triples, after signed-literal elimination by the existing compiler. -/
def boolVars (F : CNF Nat) : List (ULift.{v} (BooleanHardness.Var (num F) (read F).length)) :=
  (BooleanHardness.varEnum (num F) (read F).length).map ULift.up

def boolClauses (F : CNF Nat) : List (Fin 3 → ULift.{v} (BooleanHardness.Var (num F) (read F).length)) :=
  (BooleanHardness.compile (read F)).map fun c i => ULift.up (c i)

theorem boolVars_cover (F : CNF Nat) (x : ULift.{v} (BooleanHardness.Var (num F) (read F).length)) :
    x ∈ boolVars F := List.mem_map.mpr ⟨x.down,BooleanHardness.variables_cover _ _ _,rfl⟩

def satNetwork (F : CNF Nat) : FiniteListNetwork A :=
  D.network (boolVars F) (boolVars_cover F) (boolClauses F)

omit [DecidableEq S] in
theorem satNetwork_correct (hh : Relocates A D.J) (F : CNF Nat) :
    BooleanHardness.Sat (read F) ↔ (D.satNetwork F).Sat := by
  rw [BooleanHardness.compile_correct, satNetwork, ← D.network_correct hh]
  constructor
  · rintro ⟨bits,hbits⟩
    refine ⟨fun x => bits x.down,?_⟩
    intro cl hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    exact hbits d hd
  · rintro ⟨bits,hbits⟩
    exact ⟨fun x => bits (ULift.up x),fun cl hc => hbits _ (List.mem_map.mpr ⟨cl,hc,rfl⟩)⟩

end PPData

/-- An empty binary list is a fixed unsatisfiable native instance. -/
def reject (s : S) : CSP (StandardNetwork.Rel A) Nat := [⟨.inr ⟨s,s,fun _ => false⟩,[0,0]⟩]

theorem reject_not_mem (s : S) : reject (A := A) s ∉ StandardNetwork.problem A := by
  rintro ⟨_,f,hf⟩
  have he := (StandardNetwork.eval_iff A _ f).mp hf ⟨.inr ⟨s,s,fun _ => false⟩,[0,0]⟩ (by simp [reject])
  obtain ⟨_,_,_,_,h⟩ := (StandardNetwork.edge_iff A s s (fun _ => false) (f 0) (f 0)).mp he
  exact Bool.false_ne_true h

namespace PPData
variable (D : PPData A)

/-- Fixed pp gadget, standard source guard, and native sorted-network syntax.
    Classical finite indexing of fixed gadget data is kept at this boundary. -/
noncomputable def compileExact (badSort : S) (F : CNF Nat) : CSP (StandardNetwork.Rel A) Nat :=
  if exactValid F then StandardNetwork.compile (D.satNetwork F) else reject badSort

theorem compileExact_correct [Nonempty (Sigma X)] (hh : Relocates A D.J) (badSort : S) (F : CNF Nat) :
    F ∈ ExactThreeSAT ↔ D.compileExact badSort F ∈ StandardNetwork.problem A := by
  rw [exactThreeSAT_iff]
  by_cases h : exactValid F = true
  · simp only [compileExact,h,ite_true,true_and,StandardNetwork.compile_correct]
    exact D.satNetwork_correct hh F
  · simp [compileExact,h,reject_not_mem]

noncomputable def compileThree (badSort : S) (F : CNF Nat) : CSP (StandardNetwork.Rel A) Nat :=
  D.compileExact badSort (toExactThreeSAT F)

theorem compileThree_correct [Nonempty (Sigma X)] (hh : Relocates A D.J) (badSort : S) (F : CNF Nat) :
    F ∈ ThreeSAT ↔ D.compileThree badSort F ∈ StandardNetwork.problem A :=
  (mem_ExactThreeSAT_toExactThreeSAT_iff F).symm.trans (D.compileExact_correct hh badSort _)

end PPData
end NspFormalization.StandardHardSource
