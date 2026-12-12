import NspFormalization.StandardFiniteBatchSchedule
import NspFormalization.StandardIndexedTableReadout
import NspFormalization.FineTableEffective

namespace NspFormalization.StandardFiniteBatchEnumeration

open StandardFiniteBatchReadout (Readout)
open StandardIndexEncoding (Pattern)
open FineTableEffective (assignments assignments_cover)
open StandardIndexedTableReadout (Data fromTriangles patterns mem_patterns)

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X}
variable [DecidableEq S] [∀ s t, DecidableEq (A.Colour s t)]

abbrev ColourKey (A : Palette.{0, v, 0} S X) := Σ s : S, Σ t : S, A.Colour s t

/-- The palette enumeration supplies the keys of every Boolean mask. -/
def colourKeys (sorts : List S) (C : PaletteEnumeration A) : List (ColourKey A) :=
  sorts.flatMap fun s => sorts.flatMap fun t => (C.colours s t).map fun c => ⟨s,t,c⟩

omit [DecidableEq S] [∀ s t, DecidableEq (A.Colour s t)] in
theorem mem_colourKeys (sorts : List S) (C : PaletteEnumeration A) (hs : ∀ s, s ∈ sorts)
    (q : ColourKey A) : q ∈ colourKeys sorts C := by
  obtain ⟨s,t,c⟩ := q
  exact List.mem_flatMap.mpr ⟨s,hs s,List.mem_flatMap.mpr
    ⟨t,hs t,List.mem_map.mpr ⟨c,C.covers s t c,rfl⟩⟩⟩

private def booleans : List Bool := [false,true]

private theorem bool_mem (b : Bool) : b ∈ booleans := by cases b <;> decide

/-- List all possible parent masks, components and prepending polarities. -/
def readouts (sorts : List S) (C : PaletteEnumeration A) (bound : Nat) : List (Readout A) :=
  (assignments booleans false sorts).flatMap fun active =>
    (assignments booleans false (colourKeys sorts C)).flatMap fun mask =>
      (assignments (List.finRange (bound+1)) 0 sorts).flatMap fun component =>
        (assignments booleans false sorts).map fun direction =>
          ⟨active,fun s t c => mask ⟨s,t,c⟩,fun s => (component s).val,direction⟩

theorem mem_readouts (sorts : List S) (C : PaletteEnumeration A) (hs : ∀ s, s ∈ sorts)
    (bound : Nat) (R : Readout A) (hR : ∀ s, R.component s ≤ bound) :
    R ∈ readouts sorts C bound := by
  let mask (q : ColourKey A) := R.equal q.1 q.2.1 q.2.2
  let comp (s : S) : Fin (bound+1) := ⟨R.component s,Nat.lt_succ_of_le (hR s)⟩
  obtain ⟨a,ha,haEq⟩ := assignments_cover booleans false R.active bool_mem sorts
  obtain ⟨m,hm,hmEq⟩ := assignments_cover booleans false mask bool_mem (colourKeys sorts C)
  obtain ⟨c,hc,hcEq⟩ := assignments_cover (List.finRange (bound+1)) 0 comp List.mem_finRange sorts
  obtain ⟨o,ho,hoEq⟩ := assignments_cover booleans false R.direction bool_mem sorts
  have ha' : a = R.active := funext fun s => haEq s (hs s)
  have hm' : (fun s t c => m ⟨s,t,c⟩) = R.equal := by
    funext s t z
    exact hmEq ⟨s,t,z⟩ (mem_colourKeys sorts C hs _)
  have hc' : (fun s => (c s).val) = R.component :=
    funext fun s => congrArg Fin.val (hcEq s (hs s))
  have ho' : o = R.direction := funext fun s => hoEq s (hs s)
  unfold readouts
  exact List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨m,hm,
    List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨o,ho,by rw [ha',hm',hc',ho']⟩⟩⟩⟩

/-- Enumerate schedules of length at most a fixed bound, including the empty one. -/
def sequences {D : Type*} (choices : List D) : Nat → List (List D)
  | 0 => [[]]
  | n+1 => [] :: choices.flatMap fun x => (sequences choices n).map (x :: ·)

theorem mem_sequences {D : Type*} (choices : List D) (n : Nat) (L : List D)
    (hL : L.length ≤ n) (hchoices : ∀ x ∈ L, x ∈ choices) : L ∈ sequences choices n := by
  induction n generalizing L with
  | zero =>
    have he : L = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hL)
    simp [sequences,he]
  | succ n ih =>
    cases L with
    | nil => exact List.mem_cons_self
    | cons x L =>
      have hn : L.length ≤ n := Nat.le_of_succ_le_succ hL
      have hl := ih L hn (fun y hy => hchoices y (List.mem_cons_of_mem _ hy))
      apply List.mem_cons_of_mem
      exact List.mem_flatMap.mpr ⟨x,hchoices x List.mem_cons_self,List.mem_map.mpr ⟨L,hl,rfl⟩⟩

/-- Decoration masks are lists of choices on finitely many colour and pattern keys. -/
def leafTables (sorts : List S) (C : PaletteEnumeration A) (m : Nat)
    (triangle : (s t u : S) → A.Colour s t → A.Colour t u → A.Colour s u → Bool) : List (Data A m) :=
  (assignments booleans false ((colourKeys sorts C).product (patterns m))).map fun f =>
    fromTriangles (fun s t p c => f (⟨s,t,c⟩,p)) triangle

theorem mem_leafTables (sorts : List S) (C : PaletteEnumeration A) (hs : ∀ s, s ∈ sorts) (m : Nat)
    (mask : (s t : S) → Pattern m → A.Colour s t → Bool)
    (triangle : (s t u : S) → A.Colour s t → A.Colour t u → A.Colour s u → Bool) :
    fromTriangles mask triangle ∈ leafTables sorts C m triangle := by
  let f (q : ColourKey A × Pattern m) := mask q.1.1 q.1.2.1 q.2 q.1.2.2
  obtain ⟨g,hg,hgEq⟩ := assignments_cover booleans false f bool_mem
    ((colourKeys sorts C).product (patterns m))
  have he : (fun s t p c => g (⟨s,t,c⟩,p)) = mask := by
    funext s t p c
    exact hgEq _ (List.mem_product.mpr ⟨mem_colourKeys sorts C hs _,mem_patterns p⟩)
  exact List.mem_map.mpr ⟨g,hg,congrArg (fun M => fromTriangles M triangle) he⟩


/-- One complete set of finite comparison data and its decorated leaf. -/
structure Candidate (A : Palette.{0, v, 0} S X) where
  levels : List (Readout A)
  nonempty : 0 < levels.length
  rankCount : Nat
  slot : Fin rankCount → Fin levels.length
  leaf : Data A rankCount

/-- All syntactic candidates within the component, level and rank bounds. -/
def candidates (sorts : List S) (C : PaletteEnumeration A) (componentBound levelBound rankBound : Nat)
    (triangle : (s t u : S) → A.Colour s t → A.Colour t u → A.Colour s u → Bool) :
    List (Candidate A) :=
  (sequences (readouts sorts C componentBound) levelBound).flatMap fun levels =>
    if hl : 0 < levels.length then
      (List.range (rankBound+1)).flatMap fun m =>
        (assignments (List.finRange levels.length) ⟨0,hl⟩ (List.finRange m)).flatMap fun slot =>
          (leafTables sorts C m triangle).map fun table => ⟨levels,hl,m,slot,table⟩
    else []

theorem mem_candidates (sorts : List S) (C : PaletteEnumeration A) (hs : ∀ s, s ∈ sorts)
    (componentBound levelBound rankBound : Nat)
    (triangle : (s t u : S) → A.Colour s t → A.Colour t u → A.Colour s u → Bool)
    (Q : Candidate A) (hl : Q.levels.length ≤ levelBound) (hr : Q.rankCount ≤ rankBound)
    (hc : ∀ level ∈ Q.levels, ∀ s, level.component s ≤ componentBound)
    (hLeaf : ∃ mask, Q.leaf = fromTriangles mask triangle) :
    Q ∈ candidates sorts C componentBound levelBound rankBound triangle := by
  have hlevels := mem_sequences (readouts sorts C componentBound) levelBound Q.levels hl
    (fun level hlevel => mem_readouts sorts C hs componentBound level (hc level hlevel))
  obtain ⟨mask,hMask⟩ := hLeaf
  have hleaf : Q.leaf ∈ leafTables sorts C Q.rankCount triangle :=
    hMask.symm ▸ mem_leafTables sorts C hs Q.rankCount mask triangle
  obtain ⟨slot,hslot,hAgree⟩ := assignments_cover (List.finRange Q.levels.length)
    (⟨0,Q.nonempty⟩ : Fin Q.levels.length) Q.slot List.mem_finRange (List.finRange Q.rankCount)
  have he : slot = Q.slot := funext fun i => hAgree i (List.mem_finRange i)
  unfold candidates
  apply List.mem_flatMap.mpr
  refine ⟨Q.levels,hlevels,?_⟩
  rw [dite_eq_left Q.nonempty]
  refine List.mem_flatMap.mpr ⟨Q.rankCount,List.mem_range.mpr (Nat.lt_succ_of_le hr),?_⟩
  refine List.mem_flatMap.mpr ⟨slot,hslot,List.mem_map.mpr ⟨Q.leaf,hleaf,?_⟩⟩
  rw [he]

end NspFormalization.StandardFiniteBatchEnumeration
