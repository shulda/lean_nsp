import NspFormalization.RankMenuReduction
import NspFormalization.StandardPPTime

namespace NspFormalization.StandardMenuReduction
open CutGeometry RankTransversal RankOrdered RankMenuGadget RankMenuReduction
open Cslib.Logic.PL Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open ComputableInPolyTime
open StandardPPTime (BitName Triple tripleFun names)
universe v

abbrev RawName := Nat × (BitName × Nat)
def guardName : RawName := (0,((0,false),0))
def anchorName : RawName := (0,((0,false),1))
def repName (q : BitName) : RawName := (1,(q,0))
def slotCode (i : Slot) : Nat := i.2.val + (if i.1 then 3 else 0)
def privateName (k : Nat) (side : Bool) (i : Slot) : RawName := (2,((k,side),slotCode i))

private theorem slotCode_inj : Function.Injective slotCode := by
  have h : ∀ i j : Slot, slotCode i = slotCode j → i = j := by decide
  exact fun _ _ => h _ _

abbrev V (cs : List Triple) := ULift.{v} {q : BitName // q ∈ names cs}
abbrev K (cs : List Triple) := ULift.{v} (Fin cs.length)

private theorem triple_mem (cs : List Triple) (p : Triple) (hp : p ∈ cs) (i : Fin 3) :
    tripleFun p i ∈ names cs := by
  apply List.mem_flatMap.mpr
  refine ⟨p,hp,?_⟩
  have he : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases he with rfl|rfl|rfl <;> simp [tripleFun,BooleanHardness.triple]

def clauses (cs : List Triple) (k : K cs) (i : Fin 3) : V cs :=
  ⟨⟨tripleFun (cs.get k.down) i,triple_mem cs _ (cs.get_mem k.down) i⟩⟩

def rowName (cs : List Triple) : Row (V cs) (K cs) → RawName
  | none => guardName
  | some (.inl q) => repName q.down.val
  | some (.inr (side,k,i)) => privateName k.down.val side i

@[simp] theorem rowName_guard (cs : List Triple) : rowName cs none = guardName := rfl
@[simp] theorem rowName_rep (cs : List Triple) (q : V cs) : rowName cs (rep q) = repName q.down.val := rfl
@[simp] theorem rowName_private (cs : List Triple) (side : Bool) (k : K cs) (i : Slot) :
    rowName cs (privateRow side k i) = privateName k.down.val side i := rfl

private theorem rowName_injective (cs : List Triple) : Function.Injective (rowName cs) := by
  rintro (_| (q|⟨side,k,i⟩)) (_| (q'|⟨side',k',i'⟩)) he <;>
    simp [rowName,guardName,repName,privateName] at he ⊢
  · cases q; cases q'; congr; exact Subtype.ext he
  · obtain ⟨⟨hk,hs⟩,hi⟩ := he
    subst side'
    have he' : k = k' := by cases k; cases k'; congr; exact Fin.ext hk
    subst k'
    have he' := slotCode_inj hi
    subst i'
    simp

private theorem row_not_anchor (cs : List Triple) (i : Row (V cs) (K cs)) : rowName cs i ≠ anchorName := by
  rcases i with _|(_|⟨side,k,i⟩) <;> simp [rowName,anchorName,guardName,repName,privateName]

private theorem zip_mem (cs : List Triple) (k : Fin cs.length) : (cs.get k,k.val) ∈ cs.zipIdx := by
  apply List.mem_iff_getElem.mpr
  refine ⟨k.val,by simp,?_⟩
  rw [List.getElem_zipIdx]
  simp [List.get_eq_getElem]

private theorem zip_get {cs : List Triple} {c : Triple} {n : Nat} (hc : (c,n) ∈ cs.zipIdx) :
    ∃ k : Fin cs.length, k.val = n ∧ cs.get k = c := by
  obtain ⟨_,hn,he⟩ := List.mem_zipIdx hc
  simp at hn he
  exact ⟨⟨n,hn⟩,rfl,he.symm⟩

private theorem positive_iff (cs : List Triple) :
    RankMenuReduction.PositiveSat (clauses cs) ↔ StandardPPTime.PositiveSat cs := by
  classical
  constructor
  · rintro ⟨b,hb⟩
    let σ : BitName → Bool := fun q => if h : q ∈ names cs then b ⟨⟨q,h⟩⟩ else false
    refine ⟨σ,?_⟩
    intro c hc
    obtain ⟨k,hk⟩ := List.mem_iff_get.mp hc
    have he (i : Fin 3) : σ (tripleFun c i) = b (clauses cs ⟨k⟩ i) := by
      have hk' : cs[k.val] = c := hk
      simp [σ,clauses,hk',triple_mem cs c hc i]
    exact (BooleanHardness.eval_triple σ c.1 c.2.1 c.2.2).mp
      (by change BooleanCode.NotAllEqual (fun i => σ (tripleFun c i)); simpa only [he] using hb ⟨k⟩)
  · rintro ⟨b,hb⟩
    refine ⟨fun q => b q.down.val,fun k => ?_⟩
    have he := (BooleanHardness.eval_triple b (cs.get k.down).1 (cs.get k.down).2.1
      (cs.get k.down).2.2).mpr (hb _ (cs.get_mem k.down))
    exact he

section Actual
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {s : S}
variable {E F : Setoid (X s)} {h : Adjacent (A := A) E F} {o : X s}
variable (D : Data h o) (p q r b : A.Colour s s)
abbrev RawConstraint (A : Palette.{0,v,0} S X) := Constraint (StandardNetwork.Rel A) RawName

noncomputable def edge (L : A.Colour s s → Prop) (x y : RawName) : RawConstraint A := by
  classical
  exact ⟨.inr ⟨s,s,fun c => decide (L c)⟩,[x,y]⟩

def classMask (F : Setoid (X s)) (c : A.Colour s s) : Prop :=
  ∃ x y : X s, A.colour s s x y = c ∧ F.r x y

private theorem classMask_iff (hF : ColourInvariant (A.colour s s) F) (x y : X s) : classMask F (A.colour s s x y) ↔ F.r x y := by
  constructor
  · rintro ⟨u,v,he,huv⟩
    exact (hF _ _ _ _ he).mp huv
  · exact fun he => ⟨x,y,rfl,he⟩

noncomputable def rowEdges (F : Setoid (X s)) (p q : A.Colour s s) (x : RawName) : List (RawConstraint A) :=
  [edge (classMask F) guardName x,edge (fun c => c = p ∨ c = q) x anchorName]

noncomputable def localEdges (c : Triple) (k : Nat) (side : Bool) (i : Fin 3) : List (RawConstraint A) :=
  let x := privateName k side (false,i)
  let y := privateName k side (true,i)
  let z := privateName k side (false,next i)
  let t := repName (tripleFun c i)
  rowEdges F p q x ++ rowEdges F p q y ++
    [edge (fun d => d = state p q side) y anchorName,
     edge (fun d => d = r) (if side then x else t) (if side then t else x),
     edge D.Forward (if side then y else z) (if side then z else y),
     edge (fun d => d = r ∨ d = b) (if side then y else x) (if side then x else y)]

/-- The compiler uses a constant list of rows per occurrence and never
    allocates variables up to the maximum source variable name. -/
noncomputable def raw (cs : List Triple) : CSP (StandardNetwork.Rel A) RawName :=
  rowEdges F p q guardName ++ (names cs).flatMap (fun n => rowEdges F p q (repName n)) ++
    cs.zipIdx.flatMap (fun c => [true,false].flatMap (fun side =>
      (List.finRange 3).flatMap (localEdges D p q r b c.1 c.2 side)))

variable [DecidableEq S]

def Good (g : RawName → X s) (l : List (RawConstraint A)) : Prop :=
  ∀ c ∈ l, StandardNetwork.sem A c.rel (c.scope.map (fun n => (⟨s,g n⟩ : Sigma X))) = true

private theorem good_append (g : RawName → X s) (l m : List (RawConstraint A)) :
    Good g (l ++ m) ↔ Good g l ∧ Good g m := by
  simp [Good,List.mem_append,or_imp,forall_and]

private theorem good_flatMap {T : Type*} (g : RawName → X s) (l : List T) (f : T → List (RawConstraint A)) :
    Good g (l.flatMap f) ↔ ∀ a ∈ l, Good g (f a) := by
  simp only [Good,List.mem_flatMap]
  constructor
  · intro hh x hx c hc
    exact hh c ⟨x,hx,hc⟩
  · rintro hh c ⟨x,hx,hc⟩
    exact hh x hx c hc

private theorem good_edge (g : RawName → X s) (L : A.Colour s s → Prop) (x y : RawName) :
    StandardNetwork.sem A (edge L x y).rel ((edge L x y).scope.map (fun n => (⟨s,g n⟩ : Sigma X))) = true ↔
    L (A.colour s s (g x) (g y)) := by
  classical
  simp [edge,StandardNetwork.sem]

def RowOK (g : RawName → X s) (x : RawName) : Prop :=
  F.r (g guardName) (g x) ∧ (A.colour s s (g x) (g anchorName) = p ∨ A.colour s s (g x) (g anchorName) = q)

private theorem row_good (hF : ColourInvariant (A.colour s s) F) (g : RawName → X s) (x : RawName) :
    Good g (rowEdges F p q x) ↔ RowOK (F := F) p q g x := by
  classical
  simp only [rowEdges,Good,List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,forall_eq,
    good_edge,RowOK,classMask_iff hF]

private theorem local_good (g : RawName → X s) (c : Triple) (k : Nat) (side : Bool) (i : Fin 3) :
    Good g (localEdges D p q r b c k side i) ↔
    let x := privateName k side (false,i)
    let y := privateName k side (true,i)
    let z := privateName k side (false,next i)
    let t := repName (tripleFun c i)
    RowOK (F := F) p q g x ∧ RowOK (F := F) p q g y ∧
    A.colour s s (g y) (g anchorName) = state p q side ∧
    A.colour s s (g (if side then x else t)) (g (if side then t else x)) = r ∧
    D.Forward (A.colour s s (g (if side then y else z)) (g (if side then z else y))) ∧
    (A.colour s s (g (if side then y else x)) (g (if side then x else y)) = r ∨
      A.colour s s (g (if side then y else x)) (g (if side then x else y)) = b) := by
  classical
  simp only [localEdges,good_append,row_good (hF := h.upper)]
  simp only [Good,List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,forall_eq,good_edge]
  tauto

private theorem raw_good (g : RawName → X s) (cs : List Triple) :
    Good g (raw D p q r b cs) ↔
    RowOK (F := F) p q g guardName ∧
    (∀ n ∈ names cs, RowOK (F := F) p q g (repName n)) ∧
    (∀ k : Fin cs.length, ∀ side i, Good g (localEdges D p q r b (cs.get k) k.val side i)) := by
  simp only [raw,good_append,good_flatMap,row_good (hF := h.upper),List.mem_cons,List.mem_nil_iff,or_false]
  constructor
  · rintro ⟨⟨hg,hr⟩,hp⟩
    refine ⟨hg,hr,fun k side i => hp _ (zip_mem cs k) side (by cases side <;> simp) i (List.mem_finRange i)⟩
  · rintro ⟨hg,hr,hp⟩
    refine ⟨⟨hg,hr⟩,?_⟩
    rintro ⟨c,n⟩ hc side _ i _
    obtain ⟨k,hk,he⟩ := zip_get hc
    rw [← hk,← he]
    exact hp k side i

/-- Every variable of the finite semantic network has a fixed role in the
    concrete compiler. All representative variables may be chosen together. -/
theorem raw_real_correct (cs : List Triple) :
    (∃ g : RawName → X s, Good g (raw D p q r b cs)) ↔ Sat D (clauses cs) p q r b := by
  classical
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨hg,hr,hp⟩ := (raw_good D p q r b g cs).mp hg
    let x := fun i : Row (V cs) (K cs) => g (rowName cs i)
    have row (i : Row (V cs) (K cs)) : RowOK (F := F) p q g (rowName cs i) := by
      rcases i with _| (n|⟨side,k,⟨b',j⟩⟩)
      · exact hg
      · exact hr _ n.down.property
      · have he := (local_good D p q r b g (cs.get k.down) k.down.val side j).mp (hp k.down side j)
        cases b'
        · exact he.1
        · exact he.2.1
    refine ⟨x,g anchorName,fun i => (row i).1,fun i => (row i).2,?_,?_,?_,?_⟩
    · intro side k i
      exact ((local_good D p q r b g _ _ side i).mp (hp k.down side i)).2.2.1
    · intro i j hj
      rcases hj with ⟨k,t,rfl,rfl⟩|⟨k,t,rfl,rfl⟩
      · exact ((local_good D p q r b g _ _ true t).mp (hp k.down true t)).2.2.2.1
      · exact ((local_good D p q r b g _ _ false t).mp (hp k.down false t)).2.2.2.1
    · intro i j hj
      rcases hj with ⟨k,t,rfl,rfl⟩|⟨k,t,rfl,rfl⟩
      · exact ((local_good D p q r b g _ _ true t).mp (hp k.down true t)).2.2.2.2.1
      · exact ((local_good D p q r b g _ _ false t).mp (hp k.down false t)).2.2.2.2.1
    · intro i j hj
      rcases hj with ⟨k,t,rfl,rfl⟩|⟨k,t,rfl,rfl⟩
      · exact ((local_good D p q r b g _ _ true t).mp (hp k.down true t)).2.2.2.2.2
      · exact ((local_good D p q r b g _ _ false t).mp (hp k.down false t)).2.2.2.2.2
  · rintro ⟨x,y,hclass,hstate,hpin,hlink,hcross,htest⟩
    let g : RawName → X s := fun n => if n = anchorName then y else
      if h : ∃ i : Row (V cs) (K cs), rowName cs i = n then x (Classical.choose h) else o
    have ha : g anchorName = y := by simp [g]
    have hx (i : Row (V cs) (K cs)) : g (rowName cs i) = x i := by
      unfold g
      rw [ite_eq_right (row_not_anchor cs i),dite_eq_left ⟨i,rfl⟩]
      rw [rowName_injective cs (Classical.choose_spec (show ∃ j, rowName cs j = rowName cs i from ⟨i,rfl⟩))]
    have hguard : g guardName = x none := hx none
    have hprivate (k : Fin cs.length) (side : Bool) (i : Slot) :
        g (privateName k.val side i) = x (privateRow side (⟨k⟩ : K cs) i) := hx (privateRow side ⟨k⟩ i)
    have row (i : Row (V cs) (K cs)) : RowOK (F := F) p q g (rowName cs i) := by
      unfold RowOK
      rw [hguard,ha,hx i]
      exact ⟨hclass i,hstate i⟩
    refine ⟨g,(raw_good D p q r b g cs).mpr ⟨row none,fun n hn => row (rep ⟨⟨n,hn⟩⟩),?_⟩⟩
    intro k side i
    let k' : K cs := ⟨k⟩
    have ht : g (repName (tripleFun (cs.get k) i)) = x (rep (clauses cs k' i)) := hx (rep (clauses cs k' i))
    apply (local_good D p q r b g _ _ side i).mpr
    refine ⟨row (privateRow side k' (false,i)),row (privateRow side k' (true,i)),?_,?_,?_,?_⟩
    · rw [ha,hprivate k]; exact hpin side k' i
    · cases side
      · simp only [Bool.false_eq_true,ite_false,ht,hprivate k]
        exact hlink _ _ (Or.inr ⟨k',i,rfl,rfl⟩)
      · simp only [ite_true,ht,hprivate k]
        exact hlink _ _ (Or.inl ⟨k',i,rfl,rfl⟩)
    · cases side
      · simp only [Bool.false_eq_true,ite_false,hprivate k]
        exact hcross _ _ (Or.inr ⟨k',i,rfl,rfl⟩)
      · simp only [ite_true,hprivate k]
        exact hcross _ _ (Or.inl ⟨k',i,rfl,rfl⟩)
    · cases side
      · simp only [Bool.false_eq_true,ite_false,hprivate k]
        exact htest _ _ (Or.inr ⟨k',i,rfl,rfl⟩)
      · simp only [ite_true,hprivate k]
        exact htest _ _ (Or.inl ⟨k',i,rfl,rfl⟩)

omit [DecidableEq S] in
/-- The compiler emits only actual typed binary list constraints. -/
private theorem raw_shape (cs : List Triple) (c : RawConstraint A) (hc : c ∈ raw D p q r b cs) :
    ∃ (L : A.Colour s s → Prop) (x y : RawName), c = edge L x y := by
  have row_shape (x : RawName) (hc : c ∈ rowEdges F p q x) :
      ∃ (L : A.Colour s s → Prop) (x y : RawName), c = edge L x y := by
    simp only [rowEdges,List.mem_cons,List.mem_nil_iff,or_false] at hc
    rcases hc with rfl|rfl <;> exact ⟨_,_,_,rfl⟩
  simp only [raw,List.mem_append,List.mem_flatMap] at hc
  rcases hc with (hc|⟨n,_,hc⟩)|⟨cn,_,side,_,i,_,hc⟩
  · exact row_shape _ hc
  · exact row_shape _ hc
  · simp only [localEdges,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hc
    rcases hc with (hc|hc)|rfl|rfl|rfl|rfl
    · exact row_shape _ hc
    · exact row_shape _ hc
    all_goals exact ⟨_,_,_,rfl⟩

/-- Dense relabelling preserves exact satisfaction. The extension to all
    Nat names uses a real default point, not an extra domain value. -/
theorem dense_correct (cs : List Triple) :
    (raw D p q r b cs).denseRelabel ∈ StandardNetwork.problem A ↔
    ∃ g : RawName → X s, Good g (raw D p q r b cs) := by
  classical
  let R := raw D p q r b cs
  let nm := fun x : RawName => R.distinctVars.idxOf x
  have hm (c : RawConstraint A) (hc : c ∈ R) : c.relabel nm ∈ R.denseRelabel := by
    exact List.mem_map.mpr ⟨c,hc,rfl⟩
  have wf : R.denseRelabel.WellFormed (StandardNetwork.arity A) := by
    intro d hd
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
    obtain ⟨L,x,y,rfl⟩ := raw_shape D p q r b cs c hc
    rfl
  rw [show (raw D p q r b cs).denseRelabel = R.denseRelabel from rfl,StandardNetwork.problem,
    ExactCSPSAT.mem_iff,and_iff_right wf]
  constructor
  · rintro ⟨f,hf⟩
    let g : RawName → X s := fun n => if ht : (f (nm n)).1 = s then ht ▸ (f (nm n)).2 else o
    have read (n : RawName) (a : X s) (he : f (nm n) = ⟨s,a⟩) : g n = a := by
      unfold g
      rw [he]
      simp
    refine ⟨g,?_⟩
    intro c hc
    obtain ⟨L,x,y,rfl⟩ := raw_shape D p q r b cs c hc
    have hsat := (StandardNetwork.eval_iff A _ f).mp hf _ (hm _ hc)
    change StandardNetwork.sem A (.inr ⟨s,s,fun d => decide (L d)⟩) [f (nm x),f (nm y)] = true at hsat
    obtain ⟨a,a',hx,hy,hL⟩ := (StandardNetwork.edge_iff A s s _ _ _).mp hsat
    apply (good_edge g L x y).mpr
    rw [read x a hx,read y a' hy]
    exact of_decide_eq_true hL
  · rintro ⟨g,hg⟩
    let f : Nat → Sigma X := fun k => if hv : ∃ n ∈ R.distinctVars, nm n = k then
      ⟨s,g (Classical.choose hv)⟩ else ⟨s,o⟩
    have f_read (n : RawName) (hn : n ∈ R.distinctVars) : f (nm n) = ⟨s,g n⟩ := by
      unfold f
      split
      · rename_i he
        have hn' : Classical.choose he = n := (List.idxOf_inj (Classical.choose_spec he).1).mp (Classical.choose_spec he).2
        rw [hn']
      · rename_i he
        exact (he ⟨n,hn,rfl⟩).elim
    refine ⟨f,(StandardNetwork.eval_iff A _ f).mpr ?_⟩
    intro d hd
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
    obtain ⟨L,x,y,rfl⟩ := raw_shape D p q r b cs c hc
    have hmem (n : RawName) (hn : n ∈ (edge L x y).scope) : n ∈ R.distinctVars := by
      apply CSP.mem_distinctVars.mpr
      exact List.mem_flatMap.mpr ⟨edge L x y,hc,hn⟩
    have hx : x ∈ R.distinctVars := hmem x (by simp [edge])
    have hy : y ∈ R.distinctVars := hmem y (by simp [edge])
    change StandardNetwork.sem A (.inr ⟨s,s,fun d => decide (L d)⟩) [f (nm x),f (nm y)] = true
    rw [f_read x hx,f_read y hy]
    exact hg _ hc

/-- Exact native positive-instance semantics; no time assertion is used. -/
theorem raw_correct (cs : List Triple)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (a : A.Colour s s) (hr : D.Forward r) (ha : D.Forward a)
    (hb : RankColour E F b) (hback : ¬ D.Forward b)
    (realP : ∃ x y : X s, A.colour s s x y = p) (realQ : ∃ x y : X s, A.colour s s x y = q)
    (hpp : ∀ c, RankColour E F c → RankMenuGeometry.Menu p p c)
    (hqq : ∀ c, RankColour E F c → RankMenuGeometry.Menu q q c)
    (hm : RankMenuGeometry.Menu p q a) (hm' : RankMenuGeometry.Menu p q b)
    (missing : ¬ RankMenuGeometry.Menu p q r) :
    (raw D p q r b cs).denseRelabel ∈ StandardNetwork.problem A ↔ StandardPPTime.PositiveSat cs := by
  classical
  let : Finite (V cs) := by
    let f (q : V cs) : Fin (names cs).length := ⟨(names cs).idxOf q.down.val,List.idxOf_lt_length_iff.mpr q.down.property⟩
    apply Finite.of_injective f
    intro x y he
    have hxy := (List.idxOf_inj x.down.property).mp (congrArg Fin.val he)
    cases x; cases y
    exact congrArg ULift.up (Subtype.ext hxy)
  let : Finite (K cs) := inferInstance
  exact (dense_correct D p q r b cs).trans ((raw_real_correct D p q r b cs).trans
    ((RankMenuReduction.correct D (clauses cs) p q r b hn hh a hr ha hb hback realP realQ hpp hqq hm hm' missing).trans
    (positive_iff cs)))

section Time
variable [Finite S] [∀ t u, Finite (A.Colour t u)]

private def encBitName : BitName ↪ List Bool := encProd encNat encBool
private def encTriple : Triple ↪ List Bool := encProd encBitName (encProd encBitName encBitName)
private def encRaw : RawName ↪ List Bool := encProd encNat (encProd encBitName encNat)
private noncomputable def encRC := encConstraint (StandardNetwork.encRel A) encRaw
private def encOcc := encProd encTriple encUnary

omit [DecidableEq S] in
private theorem edge_time {I : Type} {e : I ↪ List Bool} (L : A.Colour s s → Prop)
    {f g : I → RawName} (hf : ComputableInPolyTime f e encRaw) (hg : ComputableInPolyTime g e encRaw) :
    ComputableInPolyTime (fun i => edge L (f i) (g i)) e (encRC (A := A)) := by
  classical
  unfold edge encRC
  exact encConstraint_mk_polyTime (encRel := StandardNetwork.encRel A) (encV := encRaw)
    (const (.inr ⟨s,s,fun z => decide (L z)⟩ : StandardNetwork.Rel A))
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

omit [DecidableEq S] in
private theorem rowEdges_time {I : Type} {e : I ↪ List Bool} {f : I → RawName}
    (hf : ComputableInPolyTime f e encRaw) :
    ComputableInPolyTime (fun i => rowEdges F p q (f i)) e (encList (encRC (A := A))) := by
  unfold rowEdges
  exact (cons (encRC (A := A))).comp ((edge_time (classMask F) (const guardName) hf).prod
    ((cons (encRC (A := A))).comp ((edge_time (fun c => c = p ∨ c = q) hf (const anchorName)).prod (const []))))

omit [DecidableEq S] in
private theorem localEdges_time (side : Bool) (i : Fin 3) :
    ComputableInPolyTime (fun u : Triple × Nat => localEdges D p q r b u.1 u.2 side i)
      encOcc (encList (encRC (A := A))) := by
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
  have pinTime := edge_time (fun d => d = state p q side) hy (const anchorName)
  have linkTime := edge_time (fun d => d = r) (choose hx ht) (choose ht hx)
  have crossTime := edge_time D.Forward (choose hy hz) (choose hz hy)
  have testTime := edge_time (fun d => d = r ∨ d = b) (choose hy hx) (choose hx hy)
  change ComputableInPolyTime (fun u => (rowEdges F p q (x u) ++ rowEdges F p q (y u)) ++
    [edge (fun d => d = state p q side) (y u) anchorName,
     edge (fun d => d = r) (if side then x u else t u) (if side then t u else x u),
     edge D.Forward (if side then y u else z u) (if side then z u else y u),
     edge (fun d => d = r ∨ d = b) (if side then y u else x u) (if side then x u else y u)]) encOcc _
  exact listAppend' (listAppend' (rowEdges_time p q hx) (rowEdges_time p q hy))
    ((cons (encRC (A := A))).comp (pinTime.prod ((cons (encRC (A := A))).comp
      (linkTime.prod ((cons (encRC (A := A))).comp (crossTime.prod
        ((cons (encRC (A := A))).comp (testTime.prod (const [])))))))))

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

omit [DecidableEq S] in
private theorem occurrence_time : ComputableInPolyTime (fun u : Triple × Nat =>
    [true,false].flatMap (fun side => (List.finRange 3).flatMap (localEdges D p q r b u.1 u.2 side)))
    encOcc (encList (encRC (A := A))) := by
  apply flatMapConst_time
  intro side _
  apply flatMapConst_time
  intro i _
  exact localEdges_time D p q r b side i

omit [DecidableEq S] in
/-- Actual machine-polynomial time of the structured-name compiler. -/
theorem raw_time : ComputableInPolyTime (raw D p q r b)
    (encList encTriple) (encCSP (StandardNetwork.encRel A) encRaw) := by
  unfold raw
  exact listAppend' (listAppend' (const (rowEdges F p q guardName))
    ((flatMap_time (rowEdges_time p q (repName_time id'))).comp names_time))
    ((flatMap_time (occurrence_time D p q r b)).comp (zipIdx encTriple))

noncomputable def compile (F : CNF Nat) : CSP (StandardNetwork.Rel A) Nat :=
  if EUThreeSAT.syntaxCheck F then (raw D p q r b (StandardPPTime.positive F)).denseRelabel
  else StandardHardSource.reject s

omit [DecidableEq S] in
theorem compile_time : ComputableInPolyTime (compile D p q r b) encCNF (StandardNetwork.encoding A) := by
  unfold compile
  exact ite EUThreeSAT.computableInPolyTime_syntaxCheck
    ((CSP.computableInPolyTime_denseRelabel (StandardNetwork.encRel A) encRaw).comp
      ((raw_time D p q r b).comp StandardPPTime.positive_time)) (const _)

end Time

section Conclusion
variable [Finite S] [∀ t u, Finite (A.Colour t u)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (a : A.Colour s s) (hr : D.Forward r) (ha : D.Forward a)
variable (hb : RankColour E F b) (hback : ¬ D.Forward b)
variable (realP : ∃ x y : X s, A.colour s s x y = p) (realQ : ∃ x y : X s, A.colour s s x y = q)
variable (hpp : ∀ c, RankColour E F c → RankMenuGeometry.Menu p p c)
variable (hqq : ∀ c, RankColour E F c → RankMenuGeometry.Menu q q c)
variable (hm : RankMenuGeometry.Menu p q a) (hm' : RankMenuGeometry.Menu p q b)
variable (missing : ¬ RankMenuGeometry.Menu p q r)
include hn hh a hr ha hb hback realP realQ hpp hqq hm hm' missing

omit [Finite S] [∀ t u, Finite (A.Colour t u)] in
theorem compile_correct (F' : CNF Nat) :
    F' ∈ NAEEUThreeSAT ↔ compile D p q r b F' ∈ StandardNetwork.problem A := by
  by_cases h' : EUThreeSAT.syntaxCheck F' = true
  · have hw := (EUThreeSAT.syntaxCheck_iff F').mp h'
    rw [NAEEUThreeSAT,Set.mem_ofPred_eq,and_iff_right hw]
    simp only [compile,h',ite_true,raw_correct D p q r b _ hn hh a hr ha hb hback realP realQ hpp hqq hm hm' missing]
    exact StandardPPTime.positive_correct F' (fun c hc => (hw c hc).1)
  · have hw : ¬ F'.IsExactThreeDistinct := fun hw => h' ((EUThreeSAT.syntaxCheck_iff F').mpr hw)
    simp [NAEEUThreeSAT,hw,compile,h',StandardHardSource.reject_not_mem]

/-- The direct reduction is a native polynomial many-one reduction, not a
    pp relation on arbitrarily prescribed representatives. -/
theorem hard : NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A) :=
  NAEEUThreeSAT_npHard.trans ⟨compile D p q r b,compile_time D p q r b,
    compile_correct D p q r b hn hh a hr ha hb hback realP realQ hpp hqq hm hm' missing⟩

end Conclusion

section Full
open RankSigns RankMenuGeometry
variable [Finite S] [∀ t u, Finite (A.Colour t u)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
include hn hh hno

/-- Both admitted signs force the full mixed menu, under the repeated-state
    full-menu hypotheses. The missing backward case reverses the two spokes. -/
theorem full_of_signs (a : A.Colour s s) (ha : D.Forward a)
    (hb : RankColour E F b) (hback : ¬ D.Forward b)
    (realP : ∃ x y : X s, A.colour s s x y = p) (realQ : ∃ x y : X s, A.colour s s x y = q)
    (hpp : ∀ c, RankColour E F c → Menu p p c) (hqq : ∀ c, RankColour E F c → Menu q q c)
    (hm : Menu p q a) (hm' : Menu p q b) (hrank : RankColour E F r) : Menu p q r := by
  by_contra missing
  by_cases hr : D.Forward r
  · exact hno (hard D p q r b hn hh a hr ha hb hback realP realQ hpp hqq hm hm' missing)
  · have hc : D.Forward (A.converse s s r) := (converse_forward D hrank).mpr hr
    have hb' : D.Forward (A.converse s s b) := (converse_forward D hb).mpr hback
    have ha' : ¬ D.Forward (A.converse s s a) := fun hc => (converse_forward D (D.forward_rank ha)).mp hc ha
    have twice : A.converse s s (A.converse s s r) = r := by
      obtain ⟨x,y,hxy,_,_⟩ := hrank
      exact DiagramGlue.converse_twice ⟨x,y,hxy⟩
    have missing' : ¬ Menu q p (A.converse s s r) := by
      intro ht
      exact missing (twice ▸ ht.swap12)
    exact hno (hard D q p (A.converse s s r) (A.converse s s a) hn hh
      (A.converse s s b) hc hb' (converse_rank (D.forward_rank ha)) ha'
      realQ realP hqq hpp hm'.swap12 hm.swap12 missing')

/-- The ordered-higher-rank case of full exterior menus is unconditional
    under the ordinary native nonhard hypotheses. -/
theorem ordered_full [∀ t, Countable (X t)] [Infinite (X s)]
    (floor : TopCuts.AboveFloor A s E) {T R : Setoid (X s)}
    (k : Adjacent (A := A) T R) (hFT : Refines F T) {u v' y : X s}
    (Dlow : Data h u) {t : A.Colour s s} (ht : RankColour T R t)
    (hacyc : ¬ TransversalRecurrence.Returns (fun a b : X s => A.colour s s a b = t))
    (huv : F.r u v') (huy : R.r u y) (hout : ¬ T.r u y)
    (hrank : RankColour E F r) : Menu (A.colour s s u y) (A.colour s s v' y) r := by
  obtain ⟨a,b,_,hb,ha,hback,hm,hm'⟩ := ordered_menu_signs hn hh hno h floor k hFT Dlow ht hacyc huv huy hout
  have hu : ¬ F.r u y := fun he => hout (hFT _ _ he)
  have hv : ¬ F.r v' y := fun he => hu (F.iseqv.trans huv he)
  exact full_of_signs Dlow _ _ r b hn hh hno a ha hb hback ⟨u,y,rfl⟩ ⟨v',y,rfl⟩
    (fun c hc => repeated_full hn hh hno h floor hu hc)
    (fun c hc => repeated_full hn hh hno h floor hv hc) hm hm' hrank

end Full

end Actual
end NspFormalization.StandardMenuReduction
