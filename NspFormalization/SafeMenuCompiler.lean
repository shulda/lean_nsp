import NspFormalization.StandardMenuReduction

namespace NspFormalization.SafeMenuCompiler
open Cslib.Logic.PL Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open ComputableInPolyTime
open RankMenuGadget (Slot next)
open StandardPPTime (BitName Triple tripleFun names)
open StandardMenuReduction (RawName guardName anchorName repName privateName slotCode)
universe v

/-- The compiler is independent of the interpretation of its fixed symbols. -/
structure Symbols (R : Type) where
  classRel : R
  spokeRel : R
  pinRel : Bool → R
  linkRel : R
  crossRel : R
  testRel : R

variable {R : Type} (B : Symbols R)

def edge (r : R) (x y : RawName) : Constraint R RawName := ⟨r,[x,y]⟩

def rowEdges (x : RawName) : List (Constraint R RawName) :=
  [edge B.classRel guardName x,edge B.spokeRel x anchorName]

def localEdges (c : Triple) (k : Nat) (side : Bool) (i : Fin 3) : List (Constraint R RawName) :=
  let x := privateName k side (false,i)
  let y := privateName k side (true,i)
  let z := privateName k side (false,next i)
  let t := repName (tripleFun c i)
  rowEdges B x ++ rowEdges B y ++
    [edge (B.pinRel side) y anchorName,
     edge B.linkRel (if side then x else t) (if side then t else x),
     edge B.crossRel (if side then y else z) (if side then z else y),
     edge B.testRel (if side then y else x) (if side then x else y)]

def raw (cs : List Triple) : CSP R RawName :=
  rowEdges B guardName ++ (names cs).flatMap (fun n => rowEdges B (repName n)) ++
    cs.zipIdx.flatMap (fun c => [true,false].flatMap (fun side =>
      (List.finRange 3).flatMap (localEdges B c.1 c.2 side)))

/-- The six symbol roles are binary. -/
def Binary (arity : R → Nat) : Prop :=
  arity B.classRel = 2 ∧ arity B.spokeRel = 2 ∧ (∀ b, arity (B.pinRel b) = 2) ∧
  arity B.linkRel = 2 ∧ arity B.crossRel = 2 ∧ arity B.testRel = 2

theorem raw_wellFormed (arity : R → Nat) (hB : Binary B arity) (cs : List Triple) :
    (raw B cs).WellFormed arity := by
  obtain ⟨hclass,hspoke,hpin,hlink,hcross,htest⟩ := hB
  intro c hc
  have row (x : RawName) (hc : c ∈ rowEdges B x) : c.scope.length = arity c.rel := by
    simp only [rowEdges,List.mem_cons,List.mem_nil_iff,or_false] at hc
    rcases hc with rfl|rfl <;> simp [edge,hclass,hspoke]
  simp only [raw,List.mem_append,List.mem_flatMap] at hc
  rcases hc with (hc|⟨n,_,hc⟩)|⟨cn,_,side,_,i,_,hc⟩
  · exact row _ hc
  · exact row _ hc
  · simp only [localEdges,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hc
    rcases hc with (hc|hc)|rfl|rfl|rfl|rfl
    · exact row _ hc
    · exact row _ hc
    all_goals simp [edge,hpin,hlink,hcross,htest]

theorem dense_wellFormed (arity : R → Nat) (hB : Binary B arity) (cs : List Triple) :
    (raw B cs).denseRelabel.WellFormed arity := by
  intro c hc
  change c ∈ (raw B cs).map (Constraint.relabel (raw B cs).distinctVars.idxOf) at hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  simpa [Constraint.relabel] using raw_wellFormed B arity hB cs d hd

/-- Dense relabelling does not need a finite semantic domain. The total
    assignment outside the used names is extended by the old guard value. -/
theorem dense_sat_iff {D : Type v} (sem : R → List D → Bool) (C : CSP R RawName) :
    C.denseRelabel.Satisfiable sem ↔ C.Satisfiable sem := by
  classical
  let nm := fun x : RawName => C.distinctVars.idxOf x
  have mapped (c : Constraint R RawName) (hc : c ∈ C) : c.relabel nm ∈ C.denseRelabel :=
    List.mem_map.mpr ⟨c,hc,rfl⟩
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨fun x => f (nm x),?_⟩
    simp only [CSP.eval,Constraint.eval,List.all_eq_true] at hf ⊢
    intro c hc
    have he := hf _ (mapped c hc)
    simpa [Constraint.relabel,List.map_map,Function.comp_def] using he
  · rintro ⟨g,hg⟩
    let f : Nat → D := fun k => if hv : ∃ n ∈ C.distinctVars, nm n = k then
      g (Classical.choose hv) else g guardName
    have read (n : RawName) (hn : n ∈ C.distinctVars) : f (nm n) = g n := by
      unfold f
      split
      · rename_i he
        have hn' := (List.idxOf_inj (Classical.choose_spec he).1).mp (Classical.choose_spec he).2
        rw [hn']
      · rename_i he
        exact (he ⟨n,hn,rfl⟩).elim
    refine ⟨f,?_⟩
    simp only [CSP.eval,Constraint.eval,List.all_eq_true] at hg ⊢
    intro d hd
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
    have scope_read : (c.scope.map nm).map f = c.scope.map g := by
      rw [List.map_map]
      apply List.map_congr_left
      intro n hn
      exact read n (CSP.mem_distinctVars.mpr (List.mem_flatMap.mpr ⟨c,hc,hn⟩))
    change sem c.rel ((c.scope.map nm).map f) = true
    rw [scope_read]
    exact hg c hc

section Time
variable (encR : R ↪ List Bool)
private def encBitName : BitName ↪ List Bool := encProd encNat encBool
private def encTriple : Triple ↪ List Bool := encProd encBitName (encProd encBitName encBitName)
private def encRaw : RawName ↪ List Bool := encProd encNat (encProd encBitName encNat)
private def encRC := encConstraint encR encRaw
private def encOcc := encProd encTriple encUnary

private theorem edge_time {I : Type} {e : I ↪ List Bool} (l : R)
    {f g : I → RawName} (hf : ComputableInPolyTime f e encRaw) (hg : ComputableInPolyTime g e encRaw) :
    ComputableInPolyTime (fun i => edge l (f i) (g i)) e (encRC encR) := by
  unfold edge encRC
  exact encConstraint_mk_polyTime (encRel := encR) (encV := encRaw)
    (const l)
    ((cons encRaw).comp (hf.prod ((cons encRaw).comp (hg.prod (const [])))))

private theorem repName_time {I : Type} {e : I ↪ List Bool} {f : I → BitName}
    (hf : ComputableInPolyTime f e encBitName) :
    ComputableInPolyTime (fun i => repName (f i)) e encRaw := by
  unfold repName encRaw
  exact (const 1).prod (hf.prod (const 0))

private theorem privateName_time {I : Type} {e : I ↪ List Bool} {f : I → Nat}
    (hf : ComputableInPolyTime f e encNat) (side : Bool) (slot : Slot) :
    ComputableInPolyTime (fun i => privateName (f i) side slot) e encRaw := by
  unfold privateName encRaw encBitName
  exact (const 2).prod ((hf.prod (const side)).prod (const (slotCode slot)))

private theorem occNat_time : ComputableInPolyTime (fun p : Triple × Nat => p.2) encOcc encNat := by
  unfold encOcc
  fun_prop

private theorem slot_time (i : Fin 3) :
    ComputableInPolyTime (fun p : Triple × Nat => tripleFun p.1 i) encOcc encBitName := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hp := fst encTriple encUnary
  rcases h with rfl|rfl|rfl
  · exact hp.fst'
  · exact hp.snd'.fst'
  · exact hp.snd'.snd'

private theorem rowEdges_time {I : Type} {e : I ↪ List Bool} {f : I → RawName}
    (hf : ComputableInPolyTime f e encRaw) :
    ComputableInPolyTime (fun i => rowEdges B (f i)) e (encList (encRC encR)) := by
  unfold rowEdges
  exact (cons (encRC encR)).comp ((edge_time encR B.classRel (const guardName) hf).prod
    ((cons (encRC encR)).comp ((edge_time encR B.spokeRel hf (const anchorName)).prod (const []))))

private theorem localEdges_time (side : Bool) (i : Fin 3) :
    ComputableInPolyTime (fun u : Triple × Nat => localEdges B u.1 u.2 side i)
      encOcc (encList (encRC encR)) := by
  have hx := privateName_time occNat_time side (false,i)
  have hy := privateName_time occNat_time side (true,i)
  have hz := privateName_time occNat_time side (false,next i)
  have ht := repName_time (slot_time i)
  let x := fun u : Triple × Nat => privateName u.2 side (false,i)
  let y := fun u : Triple × Nat => privateName u.2 side (true,i)
  let z := fun u : Triple × Nat => privateName u.2 side (false,next i)
  let t := fun u : Triple × Nat => repName (tripleFun u.1 i)
  have choose {f g : Triple × Nat → RawName} (hf : ComputableInPolyTime f encOcc encRaw)
      (hg : ComputableInPolyTime g encOcc encRaw) :
      ComputableInPolyTime (fun u => if side then f u else g u) encOcc encRaw := by
    cases side
    · exact hg
    · exact hf
  have pinTime := edge_time encR (B.pinRel side) hy (const anchorName)
  have linkTime := edge_time encR B.linkRel (choose hx ht) (choose ht hx)
  have crossTime := edge_time encR B.crossRel (choose hy hz) (choose hz hy)
  have testTime := edge_time encR B.testRel (choose hy hx) (choose hx hy)
  change ComputableInPolyTime (fun u => (rowEdges B (x u) ++ rowEdges B (y u)) ++
    [edge (B.pinRel side) (y u) anchorName,
     edge B.linkRel (if side then x u else t u) (if side then t u else x u),
     edge B.crossRel (if side then y u else z u) (if side then z u else y u),
     edge B.testRel (if side then y u else x u) (if side then x u else y u)]) encOcc _
  exact listAppend' (listAppend' (rowEdges_time B encR hx) (rowEdges_time B encR hy))
    ((cons (encRC encR)).comp (pinTime.prod ((cons (encRC encR)).comp
      (linkTime.prod ((cons (encRC encR)).comp (crossTime.prod
        ((cons (encRC encR)).comp (testTime.prod (const [])))))))))

private theorem flatMap_time {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {f : α → List β} (hf : ComputableInPolyTime f ea (encList eb)) :
    ComputableInPolyTime (List.flatMap f) (encList ea) (encList eb) := by
  simpa only [Function.comp_def,List.flatten_eq_flatMap,List.flatMap_map,id_eq] using
    (flatten eb).comp (map hf)

private theorem flatMapConst_time {I β : Type} {T : Type*} {e : I ↪ List Bool} {eb : β ↪ List Bool}
    (l : List T) {f : I → T → List β}
    (hf : ∀ t ∈ l, ComputableInPolyTime (fun u => f u t) e (encList eb)) :
    ComputableInPolyTime (fun u => l.flatMap (f u)) e (encList eb) := by
  simpa only [Function.comp_def,List.flatten_eq_flatMap,List.flatMap_map,id_eq] using
    (flatten eb).comp (mapConst l hf)

private theorem names_time : ComputableInPolyTime names (encList encTriple) (encList encBitName) := by
  unfold names
  apply flatMap_time
  exact (cons encBitName).comp ((fst encBitName (encProd encBitName encBitName)).prod
    ((cons encBitName).comp (((snd encBitName (encProd encBitName encBitName)).fst').prod
      ((cons encBitName).comp (((snd encBitName (encProd encBitName encBitName)).snd').prod (const []))))))

private theorem occurrence_time : ComputableInPolyTime (fun u : Triple × Nat =>
    [true,false].flatMap (fun side => (List.finRange 3).flatMap (localEdges B u.1 u.2 side)))
    encOcc (encList (encRC encR)) := by
  apply flatMapConst_time
  intro side _
  apply flatMapConst_time
  intro i _
  exact localEdges_time B encR side i

/-- Actual machine-polynomial time of the structured-name compiler. -/
theorem raw_time : ComputableInPolyTime (raw B)
    (encList encTriple) (encCSP encR encRaw) := by
  unfold raw
  exact listAppend' (listAppend' (const (rowEdges B guardName))
    ((flatMap_time (rowEdges_time B encR (repName_time id'))).comp names_time))
    ((flatMap_time (occurrence_time B encR)).comp (zipIdx encTriple))

def compile (reject : CSP R Nat) (F : CNF Nat) : CSP R Nat :=
  if EUThreeSAT.syntaxCheck F then (raw B (StandardPPTime.positive F)).denseRelabel
  else reject

theorem compile_time (reject : CSP R Nat) : ComputableInPolyTime (compile B reject) encCNF (encCSP encR encNat) := by
  unfold compile
  exact ite EUThreeSAT.computableInPolyTime_syntaxCheck
    ((CSP.computableInPolyTime_denseRelabel encR encRaw).comp
      ((raw_time B encR).comp StandardPPTime.positive_time)) (const _)

end Time

section Native
open CutGeometry RankTransversal RankOrdered
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {s t : S}
variable {E F : Setoid (X s)} {h : Adjacent (A := A) E F} {o : X s}
variable (D : Data h o) (p q : A.Colour s t) (r b : A.Colour s s)

/-- All relation symbols are fixed typed lists, including the possibly
    heterogeneous spokes. -/
noncomputable def native : Symbols (StandardNetwork.Rel A) := by
  classical
  exact ⟨.inr ⟨s,s,fun c => decide (StandardMenuReduction.classMask F c)⟩,
    .inr ⟨s,t,fun c => decide (c = p ∨ c = q)⟩,
    fun side => .inr ⟨s,t,fun c => decide (c = (if side then p else q))⟩,
    .inr ⟨s,s,fun c => decide (c = r)⟩,
    .inr ⟨s,s,fun c => decide (D.Forward c)⟩,
    .inr ⟨s,s,fun c => decide (c = r ∨ c = b)⟩⟩

theorem native_binary : Binary (native D p q r b) (StandardNetwork.arity A) := by
  classical
  exact ⟨rfl,rfl,fun _ => rfl,rfl,rfl,rfl⟩

variable [Finite S] [∀ u v, Finite (A.Colour u v)]

noncomputable def nativeCompile : CNF Nat → CSP (StandardNetwork.Rel A) Nat :=
  compile (native D p q r b) (StandardHardSource.reject s)

theorem native_time : ComputableInPolyTime (nativeCompile D p q r b) encCNF (StandardNetwork.encoding A) :=
  compile_time (native D p q r b) (StandardNetwork.encRel A) _

end Native
end NspFormalization.SafeMenuCompiler
