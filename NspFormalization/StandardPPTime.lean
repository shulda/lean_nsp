import NspFormalization.StandardHardSource
import NspFormalization.StandardCertificateTime
import CslibFrontier.Computability.Complexity.Problems.NAEThreeSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Data.List.Zip

namespace NspFormalization.StandardPPTime

open Cslib.Logic.PL Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open ComputableInPolyTime StandardHardSource

abbrev BitName := Nat × Bool
abbrev Triple := BitName × (BitName × BitName)

def tripleFun (p : Triple) : Fin 3 → BitName := BooleanHardness.triple p.1 p.2.1 p.2.2

def complementTriple (n : Nat) : Triple := ((n,true),(n,true),(n,false))

def readTriple (c : Clause Nat) : Triple :=
  (c.getD 0 (0,false),c.getD 1 (0,false),c.getD 2 (0,false))

/-- Signed native NAE clauses become positive triples, with a separate
    complement constraint for every occurring variable. -/
def positive (F : CNF Nat) : List Triple := F.vars.map complementTriple ++ F.map readTriple

def PositiveSat (cs : List Triple) : Prop :=
  ∃ b : BitName → Bool, ∀ c ∈ cs, BooleanHardness.NAE (b c.1) (b c.2.1) (b c.2.2)

private theorem triple_bits (a b c : Bool) :
    BooleanHardness.NAE a b c ↔ (a || b || c) = true ∧ (!a || !b || !c) = true := by
  rw [BooleanHardness.nae_iff]
  cases a <;> cases b <;> cases c <;> decide

private theorem lit_complement (σ : Nat → Bool) (l : Literal Nat) :
    Literal.eval (fun v => !σ v) l = !Literal.eval σ l := by
  rcases l with ⟨n,s⟩
  cases s <;> cases h : σ n <;> simp [Literal.eval,h]

private theorem readTriple_iff (σ : Nat → Bool) (c : Clause Nat) (hc : c.length = 3) :
    BooleanHardness.NAE (Literal.eval σ (readTriple c).1) (Literal.eval σ (readTriple c).2.1)
      (Literal.eval σ (readTriple c).2.2) ↔
    c.eval σ = true ∧ c.eval (fun v => !σ v) = true := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, rest⟩⟩⟩ <;> simp at hc
  subst rest
  simpa [readTriple,Clause.eval_cons,lit_complement,Bool.or_assoc] using
    triple_bits (Literal.eval σ a) (Literal.eval σ b) (Literal.eval σ d)

theorem positive_correct (F : CNF Nat) (hw : ∀ c ∈ F, c.length = 3) :
    F.NAESatisfiable ↔ PositiveSat (positive F) := by
  constructor
  · rintro ⟨σ,hσ⟩
    have he : F.eval σ = true ∧ F.eval (fun v => !σ v) = true := by
      simpa only [CNF.evalNAE, Bool.and_eq_true] using hσ
    refine ⟨Literal.eval σ,?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hc|hc
    · obtain ⟨n,_,rfl⟩ := List.mem_map.mp hc
      apply (BooleanHardness.nae_duplicate _ _).mpr
      cases h : σ n <;> simp [complementTriple,Literal.eval,h]
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
      exact (readTriple_iff σ d (hw d hd)).mpr
        ⟨(CNF.eval_eq_true_iff σ F).mp he.1 d hd,(CNF.eval_eq_true_iff _ F).mp he.2 d hd⟩
  · rintro ⟨b,hb⟩
    let σ : Nat → Bool := fun n => b (n,true)
    have hn (n : Nat) (hn : n ∈ F.vars) : b (n,false) = !b (n,true) :=
      (BooleanHardness.nae_duplicate _ _).mp (hb _ (List.mem_append_left _
        (List.mem_map.mpr ⟨n,hn,rfl⟩)))
    have hl (l : Literal Nat) (hl : l.1 ∈ F.vars) : Literal.eval σ l = b l := by
      rcases l with ⟨n,s⟩
      cases s <;> simp [Literal.eval,σ,hn n hl]
    have hcl (c : Clause Nat) (hc : c ∈ F) : c.eval σ = true ∧ c.eval (fun v => !σ v) = true := by
      have hm (i : Fin 3) : (c.getD i.val (0,false)).1 ∈ F.vars :=
        var_mem F c hc _ (readClause_mem c (hw c hc) i)
      apply (readTriple_iff σ c (hw c hc)).mp
      change BooleanHardness.NAE (Literal.eval σ (c.getD 0 (0,false)))
        (Literal.eval σ (c.getD 1 (0,false))) (Literal.eval σ (c.getD 2 (0,false)))
      have h0 : (c.getD 0 (0,false)).1 ∈ F.vars := hm (0 : Fin 3)
      have h1 : (c.getD 1 (0,false)).1 ∈ F.vars := hm (1 : Fin 3)
      have h2 : (c.getD 2 (0,false)).1 ∈ F.vars := hm (2 : Fin 3)
      rw [hl _ h0,hl _ h1,hl _ h2]
      exact hb (readTriple c) (List.mem_append_right _ (List.mem_map.mpr ⟨c,hc,rfl⟩))
    refine ⟨σ,?_⟩
    simp only [CNF.evalNAE,Bool.and_eq_true]
    exact ⟨(CNF.eval_eq_true_iff _ _).mpr (fun c hc => (hcl c hc).1),
      (CNF.eval_eq_true_iff _ _).mpr (fun c hc => (hcl c hc).2)⟩

private def encBitName : BitName ↪ List Bool := encProd encNat encBool
private def encTriple : Triple ↪ List Bool := encProd encBitName (encProd encBitName encBitName)

private theorem complementTriple_time : ComputableInPolyTime complementTriple encNat encTriple := by
  unfold complementTriple encTriple encBitName
  exact (id'.prod (const true)).prod ((id'.prod (const true)).prod (id'.prod (const false)))

private theorem readTriple_time : ComputableInPolyTime readTriple (encList encBitName) encTriple := by
  unfold readTriple encTriple
  exact (listGetDWithInput id' (const 0) (0,false)).prod
    ((listGetDWithInput id' (const 1) (0,false)).prod (listGetDWithInput id' (const 2) (0,false)))

theorem positive_time : ComputableInPolyTime positive encCNF (encList encTriple) := by
  have hv : ComputableInPolyTime (CNF.vars (V := Nat)) encCNF (encList encNat) := by fun_prop
  unfold positive
  exact listAppend' ((map complementTriple_time).comp hv) (map readTriple_time)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

abbrev RawName := Nat × (BitName × Nat)
abbrev RawConstraint (A : Palette.{0,v,0} S X) := Constraint (StandardNetwork.Rel A) RawName

private def frameName (i : Nat) : RawName := (0,((0,false),i))
private def sharedName (q : BitName) (i : Nat) : RawName := (1,(q,i))
private def privateName (r i : Nat) : RawName := (2,((r,false),i))

variable (D : PPData A)

private noncomputable def fid (x : Sigma D.J) : Nat := by
  classical
  exact D.frame.idxOf x
private noncomputable def tid (x : Sigma D.V) : Nat := by
  classical
  exact D.terminals.idxOf x
private noncomputable def gid (x : Sigma D.P.Var) : Nat := by
  classical
  exact D.gadget.idxOf x

private theorem fid_inj : Function.Injective (fid D) := by
  classical
  intro x y h
  exact (List.idxOf_inj (D.frameCover x)).mp h
private theorem tid_inj : Function.Injective (tid D) := by
  classical
  intro x y h
  exact (List.idxOf_inj (D.terminalsCover x)).mp h
private theorem gid_inj : Function.Injective (gid D) := by
  classical
  intro x y h
  exact (List.idxOf_inj (D.gadgetCover x)).mp h

private def guard (s : S) (x : RawName) : RawConstraint A := ⟨.inl s,[x]⟩
private noncomputable def edge (s t : S) (L : A.Colour s t → Prop) (x y : RawName) : RawConstraint A := by
  classical
  exact ⟨.inr ⟨s,t,fun z => decide (L z)⟩,[x,y]⟩

private noncomputable def frameGuards : List (RawConstraint A) :=
  D.frame.map fun x => guard x.1 (frameName ((fid D) x))
private noncomputable def sharedGuards (q : BitName) : List (RawConstraint A) :=
  D.terminals.map fun x => guard x.1 (sharedName q ((tid D) x))
private noncomputable def privateGuards (r : Nat) : List (RawConstraint A) :=
  D.gadget.map fun x => guard x.1 (privateName r ((gid D) x))
private noncomputable def frameEdges : List (RawConstraint A) :=
  D.frame.flatMap fun x => D.frame.map fun y =>
    edge x.1 y.1 (fun z => z = A.colour x.1 y.1 (D.g x.1 x.2) (D.g y.1 y.2))
      (frameName ((fid D) x)) (frameName ((fid D) y))

private noncomputable def localEdges (c : Triple) (r : Nat) : List (RawConstraint A) :=
  (D.P.constraints.map fun k => edge k.s k.t k.allowed
    (privateName r ((gid D) ⟨k.s,k.left⟩)) (privateName r ((gid D) ⟨k.t,k.right⟩))) ++
  (D.frame.map fun x => edge x.1 x.1 (fun z => z = A.identity x.1)
    (privateName r ((gid D) ⟨x.1,D.P.frameVar x.1 x.2⟩)) (frameName ((fid D) x))) ++
  (D.args.map fun x => edge x.1 x.1 (fun z => z = A.identity x.1)
    (privateName r ((gid D) ⟨x.1,D.P.terminalVar x.1 x.2⟩))
    (sharedName (tripleFun c x.2.1) ((tid D) ⟨x.1,x.2.2⟩)))

/-- The pp data are fixed. Every dynamic name records its role, the source
    variable or occurrence, and a fixed template slot. -/
noncomputable def raw (vs : List BitName) (cs : List Triple) : CSP (StandardNetwork.Rel A) RawName :=
  (frameGuards D) ++ vs.flatMap (sharedGuards D) ++ cs.zipIdx.flatMap (fun p => (privateGuards D) p.2) ++
  ((frameEdges D) ++ cs.zipIdx.flatMap (fun p => (localEdges D) p.1 p.2))

private def tripleOf {Q : Type v} (code : Q → BitName) (c : Fin 3 → Q) : Triple :=
  (code (c 0),code (c 1),code (c 2))

private theorem tripleOf_read {Q : Type v} (code : Q → BitName) (c : Fin 3 → Q) (i : Fin 3) :
    tripleFun (tripleOf code c) i = code (c i) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl|rfl|rfl <;> rfl

open BooleanCode (naeOccurrences)

private noncomputable def compiledName {Q : Type v} (code : Q → BitName) (cs : List (Fin 3 → Q)) :
    Sigma (D.P.CompiledVar (naeOccurrences (V := D.V) cs)) → RawName
  | ⟨s,.inl x⟩ => frameName ((fid D) ⟨s,x⟩)
  | ⟨s,.inr (.inl (q,x))⟩ => sharedName (code q) ((tid D) ⟨s,x⟩)
  | ⟨s,.inr (.inr (r,x))⟩ => privateName r.val ((gid D) ⟨s,x⟩)

private theorem compiledName_inj {Q : Type v} (code : Q → BitName) (hc : Function.Injective code)
    (cs : List (Fin 3 → Q)) : Function.Injective ((compiledName D) code cs) := by
  rintro ⟨s,x| (⟨q,x⟩ | ⟨r,x⟩)⟩ ⟨t,y| (⟨q',y⟩ | ⟨r',y⟩)⟩ he <;>
    simp [compiledName,frameName,sharedName,privateName] at he
  · have h := (fid_inj D) he
    cases h
    rfl
  · have hq := hc he.1
    have hx := (tid_inj D) he.2
    subst q'
    cases hx
    rfl
  · have hr : r = r' := Fin.ext he.1
    have hx := (gid_inj D) he.2
    subst r'
    cases hx
    rfl

private noncomputable def namedRaw (N : FiniteListNetwork A) (name : Sigma N.Var → RawName) :
    CSP (StandardNetwork.Rel A) RawName :=
  (N.varEnum.map fun x => guard x.1 (name x)) ++
  (N.constraints.map fun c => edge c.s c.t c.allowed (name ⟨c.s,c.left⟩) (name ⟨c.t,c.right⟩))

private theorem zipIdx_finRange {α : Type*} (l : List α) :
    l.zipIdx = (List.finRange l.length).map (fun i => (l.get i,i.val)) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem_zipIdx,List.getElem_finRange,List.get_eq_getElem]

private theorem get_occurrence {Q : Type v} (cs : List (Fin 3 → Q))
    (r : Fin (naeOccurrences (V := D.V) cs).length) (s : S) (x : Fin 3 × D.V s) :
    (naeOccurrences cs).get r s x = ((cs.get (Fin.cast (by simp [naeOccurrences]) r)) x.1,x.2) := by
  change (List.map (fun c : Fin 3 → Q => fun (s : S) (p : Fin 3 × D.V s) => (c p.1,p.2)) cs)[r.val] s x = _
  rw [List.getElem_map]
  rfl

/-- A structural equality of the direct compiler and the already verified
    pp network, after using the explicit structured names. -/
private theorem raw_eq {Q : Type v} (code : Q → BitName) (qs : List Q) (hqs : ∀ q, q ∈ qs)
    (cs : List (Fin 3 → Q)) :
    (raw D) (qs.map code) (cs.map (tripleOf code)) =
      namedRaw (D.network qs hqs cs) ((compiledName D) code cs) := by
  classical
  simp only [raw,namedRaw,PPData.network,PPData.enum,PPDefinition.compile,
    List.map_append,List.map_flatMap,List.map_map,List.flatMap_map,Function.comp_def,
    frameGuards,sharedGuards,privateGuards,frameEdges,compiledName,PPDefinition.frameNode,
    PPDefinition.sharedNode,PPDefinition.privateNode,PPDefinition.frameEdge]
  -- Transport row enumeration from the native list to the dependent occurrence list.
  have rows : (cs.map (tripleOf code)).zipIdx =
      (List.finRange (naeOccurrences (V := D.V) cs).length).map
        (fun r => (tripleOf code (cs.get (Fin.cast (by simp [naeOccurrences]) r)),r.val)) := by
    rw [zipIdx_finRange]
    apply List.ext_getElem (by simp [naeOccurrences])
    intro i hi hj
    simp [List.getElem_finRange,List.get_eq_getElem,naeOccurrences]
    rfl
  rw [rows]
  simp only [List.flatMap_map]
  congr 1
  apply congrArg₂ List.append
  · rfl
  · congr 1
    funext r
    simp [localEdges,PPDefinition.localConstraints,BinaryConstraint.reindex,
      PPDefinition.frameLink,PPDefinition.terminalLink,BinaryConstraint.equality,
      PPDefinition.privateNode,PPDefinition.frameNode,PPDefinition.sharedNode,
      List.map_append,List.map_map,Function.comp_def,tripleOf_read]
    intro a _
    have he := get_occurrence D cs r a.fst a.snd
    change (naeOccurrences cs)[r.val] a.fst a.snd = _ at he
    rw [he]
    rfl


private theorem dense_namedRaw [DecidableEq S] [Nonempty (Sigma X)]
    (N : FiniteListNetwork A) (name : Sigma N.Var → RawName) (hi : Function.Injective name) :
    (namedRaw N name).denseRelabel ∈ StandardNetwork.problem A ↔ N.Sat := by
  classical
  let F := namedRaw N name
  let nm := fun x => F.distinctVars.idxOf (name x)
  have hv (x : Sigma N.Var) : name x ∈ F.distinctVars := by
    apply CSP.mem_distinctVars.mpr
    exact List.mem_flatMap.mpr ⟨guard x.1 (name x), List.mem_append_left _
      (List.mem_map.mpr ⟨x,N.covers x,rfl⟩),by simp [guard]⟩
  have hinj : Function.Injective nm := fun x y h => hi ((List.idxOf_inj (hv x)).mp h)
  have he : F.denseRelabel = StandardNetwork.compileWith N nm := by
    unfold F nm CSP.denseRelabel CSP.relabel namedRaw StandardNetwork.compileWith
    simp [Constraint.relabel,guard,edge,List.map_append,List.map_map,Function.comp_def,F]
    rfl
  rw [← show (namedRaw N name).denseRelabel = F.denseRelabel from rfl,he]
  exact StandardNetwork.compileWith_correct N nm hinj

/-- The compiler need not use the magnitude of an input name to allocate a
    variable. Only the finite list of occurrences is used. -/
def names (cs : List Triple) : List BitName := cs.flatMap fun p => [p.1,p.2.1,p.2.2]

private theorem triple_mem (cs : List Triple) (p : Triple) (hp : p ∈ cs) (i : Fin 3) :
    tripleFun p i ∈ names cs := by
  apply List.mem_flatMap.mpr
  refine ⟨p,hp,?_⟩
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl|rfl|rfl <;> simp [tripleFun,BooleanHardness.triple]

private abbrev Q (cs : List Triple) := ULift.{v} {q : BitName // q ∈ names cs}
private def code (cs : List Triple) (q : Q cs) : BitName := q.down.val
private theorem code_inj (cs : List Triple) : Function.Injective (code cs : Q cs → BitName) := by
  intro x y h
  cases x; cases y
  exact congrArg ULift.up (Subtype.ext h)

private def qenum (cs : List Triple) : List (Q cs) := (names cs).attach.map ULift.up
private theorem qcover (cs : List Triple) (q : Q cs) : q ∈ qenum cs :=
  List.mem_map.mpr ⟨q.down,List.mem_attach _ _,by cases q; rfl⟩
private theorem qenum_code (cs : List Triple) : (qenum cs).map (code cs) = names cs := by
  simpa [qenum,code,List.map_map,Function.comp_def] using (List.attach_map_val (l := names cs) (f := id))

private def rows (cs : List Triple) : List (Fin 3 → Q cs) :=
  cs.attach.map fun p i => ⟨⟨tripleFun p.val i,triple_mem cs p.val p.property i⟩⟩
private theorem rows_code (cs : List Triple) : (rows cs).map (tripleOf (code cs)) = cs := by
  simp only [rows,List.map_map,Function.comp_def,tripleOf,code]
  have h (p : {x // x ∈ cs}) :
      ((tripleFun p.val 0,tripleFun p.val 1,tripleFun p.val 2) : Triple) = p.val := by
    rcases p.val with ⟨a,b,c⟩
    rfl
  rw [List.map_congr_left (fun p _ => h p)]
  simpa using (List.attach_map_val (l := cs) (f := id))

private theorem rows_correct (cs : List Triple) : PositiveSat cs ↔
    ∃ b : Q cs → Bool, ∀ c ∈ rows cs, BooleanCode.NotAllEqual (fun i => b (c i)) := by
  classical
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨fun q => b (code cs q),?_⟩
    intro c hc
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hc
    exact (BooleanHardness.eval_triple b p.val.1 p.val.2.1 p.val.2.2).mpr (hb _ p.property)
  · rintro ⟨b,hb⟩
    let bits : BitName → Bool := fun q => if h : q ∈ names cs then b ⟨⟨q,h⟩⟩ else false
    refine ⟨bits,?_⟩
    intro p hp
    have h := hb _ (List.mem_map.mpr ⟨⟨p,hp⟩,List.mem_attach _ _,rfl⟩)
    have he (i : Fin 3) : bits (tripleFun p i) = b ⟨⟨tripleFun p i,triple_mem cs p hp i⟩⟩ := by
      simp [bits,triple_mem cs p hp i]
    exact (BooleanHardness.eval_triple bits p.1 p.2.1 p.2.2).mp
      (by
        change BooleanCode.NotAllEqual (fun i => bits (tripleFun p i))
        simpa only [← he] using h)

variable [DecidableEq S] [Nonempty (Sigma X)]

theorem raw_correct (hh : Relocates A D.J) (cs : List Triple) :
    (raw D (names cs) cs).denseRelabel ∈ StandardNetwork.problem A ↔ PositiveSat cs := by
  have hr := raw_eq D (code cs) (qenum cs) (qcover cs) (rows cs)
  rw [qenum_code cs,rows_code cs] at hr
  rw [hr]
  exact (dense_namedRaw _ _ (compiledName_inj D (code cs) (code_inj cs) (rows cs))).trans
    ((D.network_correct hh (qenum cs) (qcover cs) (rows cs)).symm.trans (rows_correct cs).symm)


section Time

variable [Finite S] [∀ s t, Finite (A.Colour s t)]

private def encRaw : RawName ↪ List Bool := encProd encNat (encProd encBitName encNat)
private noncomputable def encRC := encConstraint (StandardNetwork.encRel A) encRaw
private def encRow := encProd encTriple encUnary

omit [DecidableEq S] [Nonempty (Sigma X)] in
private theorem guard_time {I : Type} {e : I ↪ List Bool} (s : S) {f : I → RawName}
    (hf : ComputableInPolyTime f e encRaw) :
    ComputableInPolyTime (fun i => (guard (A := A) s (f i))) e (encRC (A := A)) := by
  unfold guard encRC
  exact encConstraint_mk_polyTime (encRel := StandardNetwork.encRel A) (encV := encRaw)
    (const (.inl s : StandardNetwork.Rel A)) ((cons encRaw).comp (hf.prod (const [])))

omit [DecidableEq S] [Nonempty (Sigma X)] in
private theorem edge_time {I : Type} {e : I ↪ List Bool} (s t : S) (L : A.Colour s t → Prop)
    {f g : I → RawName} (hf : ComputableInPolyTime f e encRaw)
    (hg : ComputableInPolyTime g e encRaw) :
    ComputableInPolyTime (fun i => edge s t L (f i) (g i)) e (encRC (A := A)) := by
  classical
  unfold edge encRC
  exact encConstraint_mk_polyTime (encRel := StandardNetwork.encRel A) (encV := encRaw)
    (const (.inr ⟨s,t,fun z => decide (L z)⟩ : StandardNetwork.Rel A))
    ((cons encRaw).comp (hf.prod ((cons encRaw).comp (hg.prod (const [])))))

private theorem sharedName_time {I : Type} {e : I ↪ List Bool} {q : I → BitName} (h : ComputableInPolyTime q e encBitName)
    (i : Nat) : ComputableInPolyTime (fun a => sharedName (q a) i) e encRaw := by
  unfold sharedName encRaw
  exact (const 1).prod (h.prod (const i))

private theorem privateName_time {I : Type} {e : I ↪ List Bool} {r : I → Nat} (h : ComputableInPolyTime r e encNat)
    (i : Nat) : ComputableInPolyTime (fun a => privateName (r a) i) e encRaw := by
  unfold privateName encRaw encBitName
  exact (const 2).prod ((h.prod (const false)).prod (const i))

private theorem rowNat_time : ComputableInPolyTime (fun p : Triple × Nat => p.2) encRow encNat := by
  unfold encRow
  fun_prop

private theorem slot_time (i : Fin 3) :
    ComputableInPolyTime (fun p : Triple × Nat => tripleFun p.1 i) encRow encBitName := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hp := fst encTriple encUnary
  rcases h with rfl|rfl|rfl
  · exact hp.fst'
  · exact hp.snd'.fst'
  · exact hp.snd'.snd'

omit [DecidableEq S] [Nonempty (Sigma X)] in
private theorem sharedGuards_time : ComputableInPolyTime (sharedGuards D) encBitName (encList (encRC (A := A))) := by
  unfold sharedGuards
  apply mapConst
  intro x _
  exact guard_time x.1 (sharedName_time id' (tid D x))

omit [DecidableEq S] [Nonempty (Sigma X)] in
private theorem privateGuards_time : ComputableInPolyTime (fun p : Triple × Nat => privateGuards D p.2)
    encRow (encList (encRC (A := A))) := by
  unfold privateGuards
  apply mapConst
  intro x _
  exact guard_time x.1 (privateName_time rowNat_time (gid D x))

omit [DecidableEq S] [Nonempty (Sigma X)] in
private theorem localEdges_time : ComputableInPolyTime (fun p : Triple × Nat => localEdges D p.1 p.2)
    encRow (encList (encRC (A := A))) := by
  unfold localEdges
  apply listAppend'
  · apply listAppend'
    · apply mapConst
      intro k _
      exact edge_time k.s k.t k.allowed
        (privateName_time rowNat_time (gid D ⟨k.s,k.left⟩))
        (privateName_time rowNat_time (gid D ⟨k.t,k.right⟩))
    · apply mapConst
      intro x _
      exact edge_time x.1 x.1 (fun z => z = A.identity x.1)
        (privateName_time rowNat_time (gid D ⟨x.1,D.P.frameVar x.1 x.2⟩)) (const _)
  · apply mapConst
    intro x _
    exact edge_time x.1 x.1 (fun z => z = A.identity x.1)
      (privateName_time rowNat_time (gid D ⟨x.1,D.P.terminalVar x.1 x.2⟩))
      (sharedName_time (slot_time x.2.1) (tid D ⟨x.1,x.2.2⟩))

private theorem flatMap_time {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {f : α → List β} (hf : ComputableInPolyTime f ea (encList eb)) :
    ComputableInPolyTime (List.flatMap f) (encList ea) (encList eb) := by
  simpa only [Function.comp_def,List.flatten_eq_flatMap,List.flatMap_map,id_eq] using
    (flatten eb).comp (map hf)

private theorem names_time : ComputableInPolyTime names (encList encTriple) (encList encBitName) := by
  unfold names
  apply flatMap_time
  exact (cons encBitName).comp ((fst encBitName (encProd encBitName encBitName)).prod
    ((cons encBitName).comp (((snd encBitName (encProd encBitName encBitName)).fst').prod
      ((cons encBitName).comp (((snd encBitName (encProd encBitName encBitName)).snd').prod (const []))))))

omit [DecidableEq S] [Nonempty (Sigma X)] in
theorem raw_time : ComputableInPolyTime (fun cs => raw D (names cs) cs)
    (encList encTriple) (encCSP (StandardNetwork.encRel A) encRaw) := by
  unfold raw
  have hr : ComputableInPolyTime (fun cs : List Triple => cs.zipIdx) (encList encTriple) (encList encRow) := zipIdx encTriple
  exact listAppend' (listAppend' (listAppend' (const (frameGuards D))
    ((flatMap_time (sharedGuards_time D)).comp names_time))
    ((flatMap_time (privateGuards_time D)).comp hr))
    (listAppend' (const (frameEdges D)) ((flatMap_time (localEdges_time D)).comp hr))

/-- Use the native exact-three distinct-variable NAE source, whose hardness
    is already verified in the pinned library. Signed literals are handled
    by positive above, and malformed inputs are rejected. -/
noncomputable def compile (badSort : S) (F : CNF Nat) : CSP (StandardNetwork.Rel A) Nat :=
  if EUThreeSAT.syntaxCheck F then (raw D (names (positive F)) (positive F)).denseRelabel
  else StandardHardSource.reject badSort

omit [DecidableEq S] [Nonempty (Sigma X)] in
theorem compile_time (badSort : S) : ComputableInPolyTime (compile D badSort) encCNF (StandardNetwork.encoding A) := by
  unfold compile
  exact ite EUThreeSAT.computableInPolyTime_syntaxCheck
    ((CSP.computableInPolyTime_denseRelabel (StandardNetwork.encRel A) encRaw).comp
      ((raw_time D).comp positive_time)) (const _)

omit [Finite S] [∀ s t, Finite (A.Colour s t)] in
theorem compile_correct (hh : Relocates A D.J) (badSort : S) (F : CNF Nat) :
    F ∈ NAEEUThreeSAT ↔ compile D badSort F ∈ StandardNetwork.problem A := by
  by_cases h : EUThreeSAT.syntaxCheck F = true
  · have hw := (EUThreeSAT.syntaxCheck_iff F).mp h
    rw [NAEEUThreeSAT,Set.mem_ofPred_eq,and_iff_right hw]
    simp only [compile,h,ite_true,raw_correct D hh]
    exact positive_correct F (fun c hc => (hw c hc).1)
  · have hw : ¬ F.IsExactThreeDistinct := fun hw => h ((EUThreeSAT.syntaxCheck_iff F).mpr hw)
    simp [NAEEUThreeSAT,hw,compile,h,reject_not_mem]

theorem reducible (hh : Relocates A D.J) (badSort : S) :
    PolyTimeReducible encCNF (StandardNetwork.encoding A) NAEEUThreeSAT (StandardNetwork.problem A) :=
  ⟨compile D badSort,compile_time D badSort,compile_correct D hh badSort⟩

end Time

omit [DecidableEq S] [Nonempty (Sigma X)] in
private theorem carrier_nonempty (D : PPData A) : Nonempty (Sigma X) := by
  by_contra hn
  obtain ⟨a, _, ha⟩ := D.C.onto false
  obtain ⟨b, _, hb⟩ := D.C.onto true
  have he : a = b := by
    funext s x
    exact (hn ⟨⟨s,a s x⟩⟩).elim
  rw [he,hb] at ha
  contradiction

omit [Nonempty (Sigma X)] in
theorem nae_hard [Finite S] [∀ s t, Finite (A.Colour s t)]
    (h : CoordinateCharts.Coordinate.HasNAEObstruction A)
    (hh : ∀ J : S → Type v, Relocates A J) :
    NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A) := by
  obtain ⟨P⟩ := ppData_nonempty h
  let _ : Nonempty (Sigma X) := carrier_nonempty P
  obtain ⟨p⟩ := carrier_nonempty P
  exact NAEEUThreeSAT_npHard.trans (reducible P (hh P.J) p.1)

omit [Nonempty (Sigma X)] in
theorem nae_complete [Finite S] [∀ s t, Finite (A.Colour s t)]
    (h : CoordinateCharts.Coordinate.HasNAEObstruction A)
    (hh : ∀ J : S → Type v, Relocates A J)
    (hn : ∀ J : S → Type v, TriangleNormal A J) :
    NPComplete (StandardNetwork.encoding A) (StandardNetwork.problem A) :=
  ⟨StandardCertificateTime.mem_NP A hn,nae_hard h hh⟩

end NspFormalization.StandardPPTime
