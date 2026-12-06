import NspFormalization.SafeMenuCompiler
import NspFormalization.SafeMixedMenu

namespace NspFormalization.SafeMenuCompilerCorrect
open CutGeometry RankTransversal RankOrdered
open Cslib.Logic.PL Cslib.Complexity
open RankMenuGadget (Slot next)
open RankMenuReduction (Row rep privateRow Link Cross Test)
open StandardPPTime (BitName Triple tripleFun names)
open StandardMenuReduction (RawName guardName anchorName repName privateName slotCode V K clauses rowName)
open SafeMenuCompiler
universe v

private theorem slotCode_inj : Function.Injective slotCode := by
  have h : ∀ i j : Slot, slotCode i = slotCode j → i = j := by decide
  exact fun _ _ => h _ _

private theorem triple_mem (cs : List Triple) (p : Triple) (hp : p ∈ cs) (i : Fin 3) :
    tripleFun p i ∈ names cs := by
  apply List.mem_flatMap.mpr
  refine ⟨p,hp,?_⟩
  have he : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases he with rfl|rfl|rfl <;> simp [tripleFun,BooleanHardness.triple]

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

section Generic
variable {R : Type} {Z : Type v} (B : Symbols R) (sem : R → List Z → Bool)

def check (r : R) (x y : Z) : Prop := sem r [x,y] = true

def Good (g : RawName → Z) (l : List (Constraint R RawName)) : Prop :=
  ∀ c ∈ l, sem c.rel (c.scope.map g) = true

private theorem good_append (g : RawName → Z) (l m : List (Constraint R RawName)) :
    Good sem g (l ++ m) ↔ Good sem g l ∧ Good sem g m := by
  simp [Good,List.mem_append,or_imp,forall_and]

private theorem good_flatMap {T : Type*} (g : RawName → Z) (l : List T) (f : T → List (Constraint R RawName)) :
    Good sem g (l.flatMap f) ↔ ∀ a ∈ l, Good sem g (f a) := by
  simp only [Good,List.mem_flatMap]
  constructor
  · intro hh x hx c hc
    exact hh c ⟨x,hx,hc⟩
  · rintro hh c ⟨x,hx,hc⟩
    exact hh x hx c hc

/-- The two common constraints on every actual row. -/
def RowOK (g : RawName → Z) (x : RawName) : Prop :=
  check sem B.classRel (g guardName) (g x) ∧ check sem B.spokeRel (g x) (g anchorName)

private theorem row_good (g : RawName → Z) (x : RawName) :
    Good sem g (rowEdges B x) ↔ RowOK B sem g x := by
  simp [rowEdges,Good,edge,RowOK,check]

private theorem local_good (g : RawName → Z) (c : Triple) (k : Nat) (side : Bool) (i : Fin 3) :
    Good sem g (localEdges B c k side i) ↔
    let x := privateName k side (false,i)
    let y := privateName k side (true,i)
    let z := privateName k side (false,next i)
    let t := repName (tripleFun c i)
    RowOK B sem g x ∧ RowOK B sem g y ∧
    check sem (B.pinRel side) (g y) (g anchorName) ∧
    check sem B.linkRel (g (if side then x else t)) (g (if side then t else x)) ∧
    check sem B.crossRel (g (if side then y else z)) (g (if side then z else y)) ∧
    check sem B.testRel (g (if side then y else x)) (g (if side then x else y)) := by
  simp only [localEdges,good_append,row_good]
  simp [Good,edge,check,and_assoc]

private theorem raw_good (g : RawName → Z) (cs : List Triple) :
    Good sem g (raw B cs) ↔
    RowOK B sem g guardName ∧
    (∀ n ∈ names cs, RowOK B sem g (repName n)) ∧
    (∀ k : Fin cs.length, ∀ side i, Good sem g (localEdges B (cs.get k) k.val side i)) := by
  simp only [raw,good_append,good_flatMap,row_good,List.mem_cons,List.mem_nil_iff,or_false]
  constructor
  · rintro ⟨⟨hg,hr⟩,hp⟩
    refine ⟨hg,hr,fun k side i => hp _ (zip_mem cs k) side (by cases side <;> simp) i (List.mem_finRange i)⟩
  · rintro ⟨hg,hr,hp⟩
    refine ⟨⟨hg,hr⟩,?_⟩
    rintro ⟨c,n⟩ hc side _ i _
    obtain ⟨k,hk,he⟩ := zip_get hc
    rw [← hk,← he]
    exact hp k side i

/-- Satisfaction in the row representation, independently of the alphabet. -/
def RowSat {V K : Type v} (cs : K → Fin 3 → V) : Prop :=
  ∃ x : Row V K → Z, ∃ y : Z,
    (∀ i, check sem B.classRel (x none) (x i)) ∧
    (∀ i, check sem B.spokeRel (x i) y) ∧
    (∀ side k i, check sem (B.pinRel side) (x (privateRow side k (true,i))) y) ∧
    (∀ i j, Link cs i j → check sem B.linkRel (x i) (x j)) ∧
    (∀ i j, Cross i j → check sem B.crossRel (x i) (x j)) ∧
    (∀ i j, Test i j → check sem B.testRel (x i) (x j))

/-- All named rows and the anchor can be read from, and extended to, total
    assignments on concrete raw variable names. -/
theorem raw_sat_iff (cs : List Triple) :
    (raw B cs).Satisfiable sem ↔ RowSat B sem (clauses cs) := by
  classical
  change (∃ g : RawName → Z, (raw B cs).eval sem g = true) ↔ _
  simp only [CSP.eval, Constraint.eval, List.all_eq_true]
  change (∃ g : RawName → Z, Good sem g (raw B cs)) ↔ _
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨hg,hr,hp⟩ := (raw_good B sem g cs).mp hg
    let x := fun i : Row (V cs) (K cs) => g (rowName cs i)
    have row (i : Row (V cs) (K cs)) : RowOK B sem g (rowName cs i) := by
      rcases i with _| (n|⟨side,k,⟨b',j⟩⟩)
      · exact hg
      · exact hr _ n.down.property
      · have he := (local_good B sem g (cs.get k.down) k.down.val side j).mp (hp k.down side j)
        cases b'
        · exact he.1
        · exact he.2.1
    refine ⟨x,g anchorName,fun i => (row i).1,fun i => (row i).2,?_,?_,?_,?_⟩
    · intro side k i
      exact ((local_good B sem g _ _ side i).mp (hp k.down side i)).2.2.1
    · intro i j hj
      rcases hj with ⟨k,t,rfl,rfl⟩|⟨k,t,rfl,rfl⟩
      · exact ((local_good B sem g _ _ true t).mp (hp k.down true t)).2.2.2.1
      · exact ((local_good B sem g _ _ false t).mp (hp k.down false t)).2.2.2.1
    · intro i j hj
      rcases hj with ⟨k,t,rfl,rfl⟩|⟨k,t,rfl,rfl⟩
      · exact ((local_good B sem g _ _ true t).mp (hp k.down true t)).2.2.2.2.1
      · exact ((local_good B sem g _ _ false t).mp (hp k.down false t)).2.2.2.2.1
    · intro i j hj
      rcases hj with ⟨k,t,rfl,rfl⟩|⟨k,t,rfl,rfl⟩
      · exact ((local_good B sem g _ _ true t).mp (hp k.down true t)).2.2.2.2.2
      · exact ((local_good B sem g _ _ false t).mp (hp k.down false t)).2.2.2.2.2
  · rintro ⟨x,y,hclass,hstate,hpin,hlink,hcross,htest⟩
    let g : RawName → Z := fun n => if n = anchorName then y else
      if h : ∃ i : Row (V cs) (K cs), rowName cs i = n then x (Classical.choose h) else x none
    have ha : g anchorName = y := by simp [g]
    have hx (i : Row (V cs) (K cs)) : g (rowName cs i) = x i := by
      unfold g
      rw [ite_eq_right (row_not_anchor cs i),dite_eq_left ⟨i,rfl⟩]
      rw [rowName_injective cs (Classical.choose_spec (show ∃ j, rowName cs j = rowName cs i from ⟨i,rfl⟩))]
    have hguard : g guardName = x none := hx none
    have hprivate (k : Fin cs.length) (side : Bool) (i : Slot) :
        g (privateName k.val side i) = x (privateRow side (⟨k⟩ : K cs) i) := hx (privateRow side ⟨k⟩ i)
    have row (i : Row (V cs) (K cs)) : RowOK B sem g (rowName cs i) := by
      unfold RowOK
      rw [hguard,ha,hx i]
      exact ⟨hclass i,hstate i⟩
    refine ⟨g,(raw_good B sem g cs).mpr ⟨row none,fun n hn => row (rep ⟨⟨n,hn⟩⟩),?_⟩⟩
    intro k side i
    let k' : K cs := ⟨k⟩
    have ht : g (repName (tripleFun (cs.get k) i)) = x (rep (clauses cs k' i)) := hx (rep (clauses cs k' i))
    apply (local_good B sem g _ _ side i).mpr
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


end Generic

section Native
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {s t : S}
variable {E F : Setoid (X s)} {h : Adjacent (A := A) E F} {o : X s}
variable (D : Data h o) (p q : A.Colour s t) (r b : A.Colour s s)
variable [DecidableEq S]

omit [DecidableEq S] in
private theorem classMask_iff (hF : ColourInvariant (A.colour s s) F) (x y : X s) :
    StandardMenuReduction.classMask F (A.colour s s x y) ↔ F.r x y := by
  constructor
  · rintro ⟨u,v,he,huv⟩
    exact (hF _ _ _ _ he).mp huv
  · exact fun he => ⟨x,y,rfl,he⟩

/-- The native symbols force exactly the indicated sorts, even when the
    anchor and reference sort coincide. -/
theorem native_row_iff {V K : Type v} (cs : K → Fin 3 → V) :
    RowSat (native D p q r b) (StandardNetwork.sem A) cs ↔ SafeMixedMenu.Sat D cs p q r b := by
  classical
  constructor
  · rintro ⟨x,y,hclass,hstate,hpin,hlink,hcross,htest⟩
    have hs (i : Row V K) : (x i).1 = s := by
      have he := hclass i
      simp only [check,native,StandardNetwork.edge_iff] at he
      obtain ⟨_,u,_,hu,_⟩ := he
      exact congrArg Sigma.fst hu
    have ht : y.1 = t := by
      have he := hstate none
      simp only [check,native,StandardNetwork.edge_iff] at he
      obtain ⟨_,u,_,hu,_⟩ := he
      exact congrArg Sigma.fst hu
    let g (i : Row V K) : X s := hs i ▸ (x i).2
    let z : X t := ht ▸ y.2
    have hg (i : Row V K) : x i = ⟨s,g i⟩ := StandardNetwork.tag_cast _ _ (hs i)
    have hz : y = ⟨t,z⟩ := StandardNetwork.tag_cast _ _ ht
    refine ⟨g,z,?_,?_,?_,?_,?_,?_⟩
    · intro i
      simpa [check,native,hg,StandardNetwork.sem,classMask_iff h.upper] using hclass i
    · intro i
      simpa [check,native,hg,hz,StandardNetwork.sem] using hstate i
    · intro side k i
      simpa [check,native,hg,hz,StandardNetwork.sem,SafeMixedMenu.state] using hpin side k i
    · intro i j hl
      simpa [check,native,hg,StandardNetwork.sem] using hlink i j hl
    · intro i j hc
      simpa [check,native,hg,StandardNetwork.sem] using hcross i j hc
    · intro i j ht'
      simpa [check,native,hg,StandardNetwork.sem] using htest i j ht'
  · rintro ⟨x,y,hclass,hstate,hpin,hlink,hcross,htest⟩
    refine ⟨fun i => (⟨s,x i⟩ : Sigma X),⟨t,y⟩,?_,?_,?_,?_,?_,?_⟩
    · intro i
      simpa [check,native,StandardNetwork.sem,classMask_iff h.upper] using hclass i
    · intro i
      simpa [check,native,StandardNetwork.sem] using hstate i
    · intro side k i
      simpa [check,native,StandardNetwork.sem,SafeMixedMenu.state] using hpin side k i
    · intro i j hl
      simpa [check,native,StandardNetwork.sem] using hlink i j hl
    · intro i j hc
      simpa [check,native,StandardNetwork.sem] using hcross i j hc
    · intro i j ht'
      simpa [check,native,StandardNetwork.sem] using htest i j ht'

/-- Exact native CSP semantics, including dense relabelling. -/
theorem dense_correct (cs : List Triple) :
    (raw (native D p q r b) cs).denseRelabel ∈ StandardNetwork.problem A ↔
      SafeMixedMenu.Sat D (clauses cs) p q r b := by
  rw [StandardNetwork.problem,ExactCSPSAT.mem_iff,
    and_iff_right (dense_wellFormed (native D p q r b) (StandardNetwork.arity A) (native_binary D p q r b) cs)]
  exact (dense_sat_iff (StandardNetwork.sem A) _).trans
    ((raw_sat_iff (native D p q r b) (StandardNetwork.sem A) cs).trans (native_row_iff D p q r b _))

/-- Exact native positive-instance semantics; no time assertion is used. -/
theorem raw_correct (cs : List Triple)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (a : A.Colour s s) (hr : D.Forward r) (ha : D.Forward a)
    (hb : RankColour E F b) (hback : ¬ D.Forward b)
    (realP : ∃ (x : X s) (y : X t), A.colour s t x y = p) (realQ : ∃ (x : X s) (y : X t), A.colour s t x y = q)
    (hpp : SafeMixedMenu.Menu p p r)
    (hqq : SafeMixedMenu.Menu q q r)
    (hm : SafeMixedMenu.Menu p q a) (hm' : SafeMixedMenu.Menu p q b)
    (missing : ¬ SafeMixedMenu.Menu p q r) :
    (raw (native D p q r b) cs).denseRelabel ∈ StandardNetwork.problem A ↔ StandardPPTime.PositiveSat cs := by
  classical
  let : Finite (V cs) := by
    let f (q : V cs) : Fin (names cs).length := ⟨(names cs).idxOf q.down.val,List.idxOf_lt_length_iff.mpr q.down.property⟩
    apply Finite.of_injective f
    intro x y he
    have hxy := (List.idxOf_inj x.down.property).mp (congrArg Fin.val he)
    cases x; cases y
    exact congrArg ULift.up (Subtype.ext hxy)
  let : Finite (K cs) := inferInstance
  exact (dense_correct D p q r b cs).trans ((SafeMixedMenu.correct D (clauses cs) p q r b hn hh a hr ha hb hback realP realQ hpp hqq hm hm' missing).trans
    (positive_iff cs))

section Conclusion
variable [Finite S] [∀ t u, Finite (A.Colour t u)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (a : A.Colour s s) (hr : D.Forward r) (ha : D.Forward a)
variable (hb : RankColour E F b) (hback : ¬ D.Forward b)
variable (realP : ∃ (x : X s) (y : X t), A.colour s t x y = p) (realQ : ∃ (x : X s) (y : X t), A.colour s t x y = q)
variable (hpp : SafeMixedMenu.Menu p p r)
variable (hqq : SafeMixedMenu.Menu q q r)
variable (hm : SafeMixedMenu.Menu p q a) (hm' : SafeMixedMenu.Menu p q b)
variable (missing : ¬ SafeMixedMenu.Menu p q r)
include hn hh a hr ha hb hback realP realQ hpp hqq hm hm' missing

omit [Finite S] [∀ t u, Finite (A.Colour t u)] in
theorem compile_correct (F' : CNF Nat) :
    F' ∈ NAEEUThreeSAT ↔ nativeCompile D p q r b F' ∈ StandardNetwork.problem A := by
  by_cases h' : EUThreeSAT.syntaxCheck F' = true
  · have hw := (EUThreeSAT.syntaxCheck_iff F').mp h'
    rw [NAEEUThreeSAT,Set.mem_ofPred_eq,and_iff_right hw]
    simp only [nativeCompile,compile,h',ite_true,raw_correct D p q r b _ hn hh a hr ha hb hback realP realQ hpp hqq hm hm' missing]
    exact StandardPPTime.positive_correct F' (fun c hc => (hw c hc).1)
  · have hw : ¬ F'.IsExactThreeDistinct := fun hw => h' ((EUThreeSAT.syntaxCheck_iff F').mpr hw)
    simp [NAEEUThreeSAT,hw,nativeCompile,compile,h',StandardHardSource.reject_not_mem]

/-- The direct reduction is a native polynomial many-one reduction, not a
    pp relation on arbitrarily prescribed representatives. -/
theorem hard : NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A) :=
  NAEEUThreeSAT_npHard.trans ⟨nativeCompile D p q r b,native_time D p q r b,
    compile_correct D p q r b hn hh a hr ha hb hback realP realQ hpp hqq hm hm' missing⟩

end Conclusion

/-- A common repeated forward colour belongs to the mixed menu whenever
    the two mixed signs are present in a nonhard template. -/
theorem safe_of_signs [Finite S] [∀ u v, Finite (A.Colour u v)]
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (a : A.Colour s s) (hr : D.Forward r) (ha : D.Forward a)
    (hb : RankColour E F b) (hback : ¬ D.Forward b)
    (realP : ∃ (x : X s) (y : X t), A.colour s t x y = p)
    (realQ : ∃ (x : X s) (y : X t), A.colour s t x y = q)
    (hpp : SafeMixedMenu.Menu p p r) (hqq : SafeMixedMenu.Menu q q r)
    (hm : SafeMixedMenu.Menu p q a) (hm' : SafeMixedMenu.Menu p q b) : SafeMixedMenu.Menu p q r := by
  by_contra missing
  exact hno (hard D p q r b hn hh a hr ha hb hback realP realQ hpp hqq hm hm' missing)

end Native
end NspFormalization.SafeMenuCompilerCorrect
