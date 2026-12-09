import NspFormalization.StandardRowOrder
import NspFormalization.StandardRowStateSize
import NspFormalization.ChildScan

namespace NspFormalization.StandardRowTable

open StandardIndexEncoding StandardRowQueries
open StandardRowState (BlockKey encBlockKey keys)
open StandardRowOrder (Order encOrder remaining)
open StandardParentStateSize (prod_length list_cons_length)
open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open ComputableInPolyTime

universe v w
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

abbrev Ids := List Nat
/-- False denotes a failed row; true carries the list of certified ties. -/
abbrev Answer := Bool × Ids
abbrev Entry := Nat × Answer
abbrev Table := List Entry
abbrev Graph := Ids × Table
abbrev Input (A : Palette.{0,v,0} S X) := Nat × (Order × Packet A)
abbrev Request (A : Palette.{0,v,0} S X) := BlockKey × (Order × Packet A)

def centres (q : Input A) : Ids :=
  ((remaining q.2.2 q.2.1).filter fun k => decide (k.1 = q.1)).map Prod.snd

theorem mem_centres (q : Input A) (c : Nat) : c ∈ centres q ↔ (q.1,c) ∈ remaining q.2.2 q.2.1 := by
  simp only [centres,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨d,x⟩,⟨h,rfl⟩,rfl⟩
    exact h
  · intro h
    exact ⟨(q.1,c),⟨h,rfl⟩,rfl⟩

theorem centres_bound (q : Input A) : (centres q).length ≤ (occurrences q.2.2).length := by
  rw [centres,List.length_map]
  exact (List.length_filter_le _ _).trans (StandardRowOrder.remaining_bound _ _)

def request (q : Input A) (c : Nat) : Request A := ((q.1,c),q.2)

def tabulate (oracle : Request A → Answer) (q : Input A) : Table :=
  (centres q).map fun c => (c,oracle (request q c))

def graph (oracle : Request A → Answer) (q : Input A) : Graph := (centres q,tabulate oracle q)

def lookup (T : Table) (c : Nat) : Answer :=
  ((T.filter fun e => decide (e.1 = c)).headD (c,(false,[]))).2

theorem lookup_map (f : Nat → Answer) (xs : Ids) (c : Nat) (hc : c ∈ xs) :
    lookup (xs.map fun x => (x,f x)) c = f c := by
  induction xs with
  | nil => simp at hc
  | cons x xs ih =>
    by_cases h : x = c
    · subst x
      simp [lookup]
    · have h' := (List.mem_cons.mp hc).resolve_left (Ne.symm h)
      simpa [lookup,h] using ih h'

theorem lookup_tabulate (oracle : Request A → Answer) (q : Input A) (c : Nat) (hc : c ∈ centres q) :
    lookup (tabulate oracle q) c = oracle (request q c) := lookup_map _ _ _ hc

def asOption (a : Answer) : Option Ids := if a.1 then some a.2 else none

def semantic (T : Table) : RowSearch.Family.Table Nat := fun c => asOption (lookup T c)

theorem semantic_tabulate (oracle : Request A → Answer) (q : Input A) (c : Nat) (hc : c ∈ centres q) :
    semantic (tabulate oracle q) c = asOption (oracle (request q c)) := by
  rw [semantic,lookup_tabulate _ _ _ hc]

theorem table_correct {W : Type w} (F : RowSearch.Family Nat W) (oracle : Request A → Answer) (q : Input A)
    (ha : F.active = centres q) (h : ∀ c ∈ centres q,
      match asOption (oracle (request q c)) with
      | none => ¬ ∃ a : W, (F.row c).Weak a
      | some C => (F.row c).Certified C) : F.TableCorrect (semantic (tabulate oracle q)) := by
  intro c hc
  rw [ha] at hc
  rw [semantic_tabulate _ _ _ hc]
  cases he : asOption (oracle (request q c)) <;> simpa [he] using h c hc

def edges (T : Table) (c : Nat) : Ids :=
  let a := lookup T c
  if a.1 then a.2 else []

theorem edges_eq (T : Table) (c : Nat) : edges T c = (semantic T c).getD [] := by
  by_cases h : (lookup T c).1 = true <;> simp [edges,semantic,asOption,h]

def contains (xs : Ids) (x : Nat) : Bool := xs.any fun y => decide (y = x)

@[simp] theorem contains_iff (xs : Ids) (x : Nat) : contains xs x = true ↔ x ∈ xs := by
  simp [contains,List.any_eq_true]

/-- Keep the original occurrence enumeration instead of appending reached
    labels. This also bounds the encoded state on arbitrary answer tables. -/
def expand (g : Graph) (D : Ids) : Ids := g.1.filter fun y =>
  contains D y || D.any fun x => contains (edges g.2 x) y

theorem mem_expand (g : Graph) (D : Ids) (y : Nat) : y ∈ expand g D ↔
    y ∈ g.1 ∧ (y ∈ D ∨ ∃ x ∈ D, y ∈ edges g.2 x) := by
  simp [expand,List.mem_filter,Bool.or_eq_true,List.any_eq_true]

theorem expand_active (g : Graph) (D : Ids) : expand g D ⊆ g.1 :=
  fun y hy => ((mem_expand g D y).mp hy).1

abbrev State := Graph × Ids
abbrev ReachInput := Graph × Nat

def grow (s : State) : State := (s.1,expand s.1 s.2)
def start (p : ReachInput) : State := (p.1,p.1.1.filter fun y => decide (y = p.2))
def reach (p : ReachInput) : Ids := ((grow^[p.1.1.length+1]) (start p)).2

theorem expand_agree {W : Type w} (F : RowSearch.Family Nat W) (g : Graph) (ha : g.1 = F.active)
    (D E : Ids) (he : ∀ x, x ∈ D ↔ x ∈ E) (hd : D ⊆ g.1) (y : Nat) :
    y ∈ expand g D ↔ y ∈ E ++ F.extra (semantic g.2) E := by
  rw [mem_expand,List.mem_append,F.mem_extra,ha]
  simp only [edges_eq,he]
  constructor
  · rintro ⟨hy,h | ⟨x,hx,hxy⟩⟩
    · exact Or.inl h
    · by_cases hm : y ∈ E
      · exact Or.inl hm
      · exact Or.inr ⟨⟨hy,hm⟩,x,hx,hxy⟩
  · intro h
    rcases h with hy | ⟨⟨hy,hn⟩,x,hx,hxy⟩
    · exact ⟨ha ▸ hd ((he y).mpr hy),Or.inl hy⟩
    · exact ⟨hy,Or.inr ⟨x,hx,hxy⟩⟩

theorem close_empty {W : Type w} (F : RowSearch.Family Nat W) (T : RowSearch.Family.Table Nat)
    (E : Ids) (h : F.extra T E = []) (n : Nat) : F.close T n E = E := by
  cases n with
  | zero => rfl
  | succ n => simp [RowSearch.Family.close,h]

theorem close_succ {W : Type w} (F : RowSearch.Family Nat W) (T : RowSearch.Family.Table Nat)
    (n : Nat) (E : Ids) : F.close T (n+1) E = F.close T n (E ++ F.extra T E) := by
  by_cases h : F.extra T E = []
  · rw [close_empty F T E h,h,List.append_nil,close_empty F T E h]
  · have hh : (F.extra T E).isEmpty = false := Bool.eq_false_iff.mpr (fun hh => h (List.isEmpty_iff.mp hh))
    simp [RowSearch.Family.close,hh]

theorem iterate_agree {W : Type w} (F : RowSearch.Family Nat W) (g : Graph) (ha : g.1 = F.active)
    (n : Nat) (D E : Ids) (he : ∀ x, x ∈ D ↔ x ∈ E) (hd : D ⊆ g.1) (y : Nat) :
    y ∈ ((grow^[n]) (g,D)).2 ↔ y ∈ F.close (semantic g.2) n E := by
  induction n generalizing D E with
  | zero => exact he y
  | succ n ih =>
    rw [Function.iterate_succ_apply,close_succ]
    exact ih _ _ (expand_agree F g ha D E he hd) (expand_active g D)

theorem reach_agree {W : Type w} (F : RowSearch.Family Nat W) (g : Graph) (ha : g.1 = F.active)
    (x : Nat) (hx : x ∈ g.1) (y : Nat) : y ∈ reach (g,x) ↔ y ∈ F.reach (semantic g.2) x := by
  unfold reach start RowSearch.Family.reach
  rw [← ha]
  apply iterate_agree F g ha _ _ [x] _ _ y
  · intro z
    simp only [List.mem_filter,decide_eq_true_eq,List.mem_singleton]
    exact ⟨And.right,fun h => ⟨h.symm ▸ hx,h⟩⟩
  · exact fun z hz => (List.mem_filter.mp hz).1

theorem reach_spec {W : Type w} (F : RowSearch.Family Nat W) (g : Graph) (ha : g.1 = F.active)
    (ht : F.TableCorrect (semantic g.2)) (x : Nat) (hx : x ∈ g.1) :
    x ∈ reach (g,x) ∧ reach (g,x) ⊆ g.1 ∧ F.successorsClosed (semantic g.2) (reach (g,x)) := by
  have hh := F.reach_spec (semantic g.2) ht x (ha ▸ hx)
  have he := reach_agree F g ha x hx
  refine ⟨(he x).mpr hh.1,fun y hy => ha.symm ▸ hh.2.1 ((he y).mp hy),?_⟩
  intro y hy z hz
  exact (he z).mpr (hh.2.2 y ((he y).mp hy) hz)

/-- The selected closure must consist entirely of passing rows. Failed
    rows cannot be hidden by discarding their outgoing edges. -/
def passing (g : Graph) (D : Ids) : Bool := D.all fun y => (lookup g.2 y).1

theorem passing_iff (g : Graph) (D : Ids) : passing g D = true ↔
    ∀ y ∈ D, ∃ C, semantic g.2 y = some C := by
  simp only [passing,List.all_eq_true,semantic,asOption]
  constructor
  · intro h y hy
    exact ⟨(lookup g.2 y).2,by simp [h y hy]⟩
  · intro h y hy
    obtain ⟨C,hC⟩ := h y hy
    by_contra hn
    simp [hn] at hC

def candidates (g : Graph) : List Ids :=
  (g.1.map fun x => reach (g,x)).filter (passing g)

theorem candidate_closed {W : Type w} (F : RowSearch.Family Nat W) (g : Graph) (ha : g.1 = F.active)
    (ht : F.TableCorrect (semantic g.2)) {D : Ids} (h : D ∈ candidates g) : D ≠ [] ∧ F.Closed (semantic g.2) D := by
  obtain ⟨hm,hp⟩ := List.mem_filter.mp h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
  obtain ⟨hx',hs,hcl⟩ := reach_spec F g ha ht x hx
  refine ⟨(by intro he; simp [he] at hx'),⟨fun y hy => ha ▸ hs hy,?_⟩⟩
  intro y hy
  obtain ⟨C,hC⟩ := (passing_iff g _).mp hp y hy
  exact ⟨C,hC,fun z hz => hcl y hy (by simpa [hC] using hz)⟩

theorem candidate_inside {W : Type w} (F : RowSearch.Family Nat W) (g : Graph) (ha : g.1 = F.active)
    {D : Ids} (hD : F.Closed (semantic g.2) D) (hne : D ≠ []) : ∃ C ∈ candidates g, C ⊆ D := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil D hne
  have hxa : x ∈ g.1 := ha.symm ▸ hD.1 hx
  have hs : reach (g,x) ⊆ D := fun y hy =>
    F.close_minimal (semantic g.2) _ [x] D (by simpa using hx) (F.closed_successors hD)
      ((reach_agree F g ha x hxa y).mp hy)
  have hp : passing g (reach (g,x)) = true := (passing_iff g _).mpr fun y hy => by
    obtain ⟨C,hC,_⟩ := hD.2 y (hs hy)
    exact ⟨C,hC⟩
  exact ⟨reach (g,x),List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x,hxa,rfl⟩,hp⟩,hs⟩

def subsetB (D E : Ids) : Bool := D.all (contains E)

theorem subsetB_iff (D E : Ids) : subsetB D E = true ↔ D ⊆ E := by
  simp [subsetB,List.all_eq_true,List.subset_def]

/-- Select inclusion-minimal candidates, comparing memberships rather than
    counting duplicate occurrences. -/
def minimalCandidates (Cs : List Ids) : List Ids := Cs.filter fun D =>
  Cs.all fun E => !(subsetB E D) || subsetB D E

theorem mem_minimalCandidates (Cs : List Ids) (D : Ids) : D ∈ minimalCandidates Cs ↔
    D ∈ Cs ∧ ∀ E ∈ Cs, E ⊆ D → D ⊆ E := by
  simp only [minimalCandidates,List.mem_filter,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    subsetB_iff]
  constructor
  · rintro ⟨hD,h⟩
    refine ⟨hD,fun E hE hs => ?_⟩
    exact (h E hE).resolve_left (fun hn => by
      have ht := (subsetB_iff E D).mpr hs
      rw [hn] at ht
      contradiction)
  · rintro ⟨hD,h⟩
    refine ⟨hD,fun E hE => ?_⟩
    by_cases hs : E ⊆ D
    · exact Or.inr (h E hE hs)
    · exact Or.inl (Bool.eq_false_iff.mpr (fun ht => hs ((subsetB_iff E D).mp ht)))

theorem minimal_nonempty {W : Type w} (F : RowSearch.Family Nat W) (g : Graph) (ha : g.1 = F.active)
    (ht : F.TableCorrect (semantic g.2)) (h : candidates g ≠ []) : minimalCandidates (candidates g) ≠ [] := by
  have hb := F.best_spec (candidates g)
  cases he : F.best (candidates g) with
  | none => rw [he] at hb; exact (h hb).elim
  | some D =>
    rw [he] at hb
    have hD := (candidate_closed F g ha ht hb.1).2
    have hm : D ∈ minimalCandidates (candidates g) := (mem_minimalCandidates _ _).mpr ⟨hb.1,by
      intro E hE hs x hx
      by_contra hn
      have hh := F.missing_strict hs x (hD.1 hx) hx hn
      have hh' := hb.2 E hE
      omega⟩
    intro hn
    simp [hn] at hm

def choose (g : Graph) : Ids := (minimalCandidates (candidates g)).headD []

theorem choose_empty {W : Type w} (F : RowSearch.Family Nat W) (g : Graph) (ha : g.1 = F.active)
    (ht : F.TableCorrect (semantic g.2)) (h : choose g = []) : candidates g = [] := by
  by_contra hn
  have hm := minimal_nonempty F g ha ht hn
  cases he : minimalCandidates (candidates g) with
  | nil => exact hm he
  | cons D Ds =>
    have hD : D ∈ minimalCandidates (candidates g) := he.symm ▸ List.mem_cons_self
    have hc := (candidate_closed F g ha ht ((mem_minimalCandidates _ _).mp hD).1).1
    exact hc (by simpa [choose,he] using h)

theorem choose_minimal {W : Type w} (F : RowSearch.Family Nat W) (g : Graph) (ha : g.1 = F.active)
    (ht : F.TableCorrect (semantic g.2)) (h : choose g ≠ []) :
    F.Closed (semantic g.2) (choose g) ∧
      ∀ E : Ids, E ≠ [] → F.Closed (semantic g.2) E → E ⊆ choose g → choose g ⊆ E := by
  have hm : choose g ∈ minimalCandidates (candidates g) := by
    cases he : minimalCandidates (candidates g) with
    | nil => exact (h (by simp [choose,he])).elim
    | cons D Ds => simp [choose,he]
  obtain ⟨hD,hmin⟩ := (mem_minimalCandidates _ _).mp hm
  refine ⟨(candidate_closed F g ha ht hD).2,?_⟩
  intro E hne hE hs
  obtain ⟨C,hC,hCE⟩ := candidate_inside F g ha hE hne
  exact fun x hx => hCE (hmin C hC (fun y hy => hs (hCE hy)) hx)

def removable (g : Graph) : Ids := g.1.filter fun c =>
  (lookup g.2 c).1 && decide ((lookup g.2 c).2 = [])

theorem mem_removable (g : Graph) (c : Nat) : c ∈ removable g ↔ c ∈ g.1 ∧ semantic g.2 c = some [] := by
  by_cases h : (lookup g.2 c).1 = true <;> simp [removable,semantic,asOption,h]

/-- Literal native decision tags: done, reject, remove (the first listed
    centre), merge. No oracle is called by this graph scan. -/
abbrev Decision := Nat × Ids

def scan (g : Graph) : Decision :=
  if g.1 = [] then (0,[]) else
  if removable g = [] then
    if choose g = [] then (1,[]) else (3,choose g)
  else (2,removable g)

def decode (r : Decision) : RowSearch.Family.ScanResult Nat :=
  match r.1 with
  | 0 => .done
  | 1 => .reject
  | 2 => .remove (r.2.headD 0)
  | _ => .merge r.2

theorem scan_correct {W : Type w} (F : RowSearch.Family Nat W) (g : Graph) (ha : g.1 = F.active)
    (ht : F.TableCorrect (semantic g.2)) (combine : ∀ x ∈ F.active, (F.row x).Combination) :
    F.ScanCorrect (decode (scan g)) := by
  by_cases he : g.1 = []
  · simpa [scan,decode,he,RowSearch.Family.ScanCorrect] using ha.symm.trans he
  · by_cases hr : removable g = []
    · by_cases hc : choose g = []
      · have hn : ∀ D : Ids, D ≠ [] → ¬ F.Closed (semantic g.2) D := by
          intro D hD hcl
          obtain ⟨C,hC,_⟩ := candidate_inside F g ha hcl hD
          simp [choose_empty F g ha ht hc] at hC
        simpa [scan,decode,he,hr,hc,RowSearch.Family.ScanCorrect] using
          F.no_closed_unsat (semantic g.2) ht (fun h => he (ha.trans h)) hn
      · obtain ⟨hD,hmin⟩ := choose_minimal F g ha ht hc
        obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hc
        obtain ⟨C,hC,hs⟩ := hD.2 x hx
        have hn : C ≠ [] := by
          intro h
          have hh := (mem_removable g x).mpr ⟨ha.symm ▸ hD.1 hx,h ▸ hC⟩
          simp [hr] at hh
        obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ hn
        have cert := ht x (hD.1 hx)
        rw [hC] at cert
        have hxy := ((F.targets_iff x (hD.1 hx) y).mp (cert.1 hy)).2.symm
        have hres : (choose g) ⊆ F.active ∧ (∃ x ∈ choose g, ∃ y ∈ choose g, x ≠ y) ∧
            ∀ a : W, F.full a → ∀ x ∈ choose g, ∀ y ∈ choose g, (F.row x).sign a y = .eq :=
          ⟨hD.1,⟨x,hx,y,hs hy,hxy⟩,fun _ haf => F.minimal_closed_tied (semantic g.2) ht combine hD hc hmin haf⟩
        simpa [scan,decode,he,hr,hc,RowSearch.Family.ScanCorrect] using hres
    · have hmem : (removable g).headD 0 ∈ removable g := by
        cases h : removable g with
        | nil => exact (hr h).elim
        | cons a as => simp
      obtain ⟨hx,hT⟩ := (mem_removable _ _).mp hmem
      have hcert := ht _ (ha ▸ hx)
      rw [hT] at hcert
      have hres : (removable g).headD 0 ∈ F.active ∧ (F.row ((removable g).headD 0)).Certified [] :=
        ⟨ha ▸ hx,hcert⟩
      simpa [scan,decode,he,hr,RowSearch.Family.ScanCorrect] using hres

section Time

def encIds : Ids ↪ List Bool := encList encNat
def encAnswer : Answer ↪ List Bool := encProd encBool encIds
def encEntry : Entry ↪ List Bool := encProd encNat encAnswer
def encTable : Table ↪ List Bool := encList encEntry
def encGraph : Graph ↪ List Bool := encProd encIds encTable
def encState : State ↪ List Bool := encProd encGraph encIds
def encReachInput : ReachInput ↪ List Bool := encProd encGraph encNat

theorem lookup_time : ComputableInPolyTime (fun p : Table × Nat => lookup p.1 p.2)
    (encProd encTable encNat) encAnswer := by
  let e := encProd encTable encNat
  have ht := fst encTable encNat
  have hc := snd encTable encNat
  have hf : ComputableInPolyTime (fun p : Table × Nat => p.1.filter fun a => decide (a.1 = p.2)) e encTable := by
    apply filterWithInput ht
    exact decide_eq' (snd e encEntry).fst' (fst e encEntry).snd'
  have hd := hc.prod (const (false,([] : Ids)) : ComputableInPolyTime (fun _ : Table × Nat => (false,([] : Ids))) e encAnswer)
  exact (listHeadDWithInput hf hd).snd'

theorem edges_time : ComputableInPolyTime (fun p : Table × Nat => edges p.1 p.2)
    (encProd encTable encNat) encIds :=
  ite lookup_time.fst' lookup_time.snd' (const [])

theorem contains_time : ComputableInPolyTime (fun p : Ids × Nat => contains p.1 p.2)
    (encProd encIds encNat) encBool := by
  apply anyWithInput (fst encIds encNat)
  exact decide_eq' (snd (encProd encIds encNat) encNat) (fst (encProd encIds encNat) encNat).snd'

theorem expand_time : ComputableInPolyTime (fun s : State => expand s.1 s.2) encState encIds := by
  apply filterWithInput (fst encGraph encIds).fst'
  let e := encProd encState encNat
  have hD := (fst encState encNat).snd'
  have hy := snd encState encNat
  have h₁ := contains_time.comp (hD.prod hy)
  have h₂ : ComputableInPolyTime (fun p : State × Nat => p.1.2.any fun x => contains (edges p.1.1.2 x) p.2) e encBool := by
    apply anyWithInput hD
    have hT := (fst e encNat).fst'.fst'.snd'
    have hx := snd e encNat
    have hY := (fst e encNat).snd'
    exact contains_time.comp ((edges_time.comp (hT.prod hx)).prod hY)
  exact bool_or.comp (h₁.prod h₂)

theorem grow_time : ComputableInPolyTime grow encState encState := (fst encGraph encIds).prod expand_time

theorem start_time : ComputableInPolyTime start encReachInput encState := by
  have hg := fst encGraph encNat
  apply hg.prod
  apply filterWithInput hg.fst'
  exact decide_eq' (snd encReachInput encNat) (fst encReachInput encNat).snd'

theorem filter_length {U : Type} (e : U ↪ List Bool) (p : U → Bool) (xs : List U) :
    (encList e (xs.filter p)).length ≤ (encList e xs).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [list_cons_length]
    cases h : p a <;> simp only [List.filter_cons,h,Bool.false_eq_true,ite_false,ite_true,list_cons_length] <;> omega

def Bounded (p : ReachInput) (s : State) : Prop := s.1 = p.1 ∧
  (encIds s.2).length ≤ (encIds p.1.1).length

theorem start_bounded (p : ReachInput) : Bounded p (start p) :=
  ⟨rfl,filter_length _ _ _⟩

theorem grow_bounded (p : ReachInput) (s : State) (h : Bounded p s) : Bounded p (grow s) := by
  refine ⟨h.1,?_⟩
  change (encIds (expand s.1 s.2)).length ≤ _
  rw [h.1]
  exact filter_length _ _ _

theorem state_bound (p : ReachInput) (s : State) (h : Bounded p s) :
    (encState s).length ≤ 3*(encReachInput p).length+1 := by
  have hl : (encIds p.1.1).length ≤ (encGraph p.1).length := by
    simp only [encGraph,prod_length]
    omega
  have hh := h.2.trans hl
  simp only [encState,encReachInput,prod_length,h.1]
  omega

theorem state_bound_poly : PolyBounded (fun p : ReachInput => (encReachInput p).length)
    (fun p => 3*(encReachInput p).length+1) := by
  refine ⟨fun n => 3*n+1,?_,fun _ => le_rfl⟩
  exact ((Cslib.PolynomiallyBounded.const 3).mul Cslib.PolynomiallyBounded.id).add
    (Cslib.PolynomiallyBounded.const 1)

theorem reach_time : ComputableInPolyTime reach encReachInput encIds := by
  have hf := unary_succ.comp (length_list' (fst encGraph encNat).fst')
  have hi := (iterate_spec hf start_time grow_time
    (fun p _ s => Bounded p s) start_bounded
    (fun p _ s _ h => grow_bounded p s h)
    state_bound_poly (fun p _ s _ h => state_bound p s h)).1
  exact (snd encGraph encIds).comp hi

variable [Finite S] [∀ s t, Finite (A.Colour s t)]

noncomputable def encInput : Input A ↪ List Bool := encProd encNat (encProd encOrder encPacket)
noncomputable def encRequest : Request A ↪ List Bool := encProd encBlockKey (encProd encOrder encPacket)

theorem centres_time : ComputableInPolyTime (centres (A := A)) encInput encIds := by
  let e := encInput (A := A)
  have hp := snd encNat (encProd encOrder (encPacket (A := A)))
  have hr := StandardRowOrder.remaining_time.comp (hp.snd'.prod hp.fst')
  have hf : ComputableInPolyTime (fun q : Input A => (remaining q.2.2 q.2.1).filter fun k => decide (k.1 = q.1)) e encOrder := by
    apply filterWithInput hr
    exact decide_eq' (snd e encBlockKey).fst' (fst e encBlockKey).fst'
  exact (map (snd encNat encNat)).comp hf

theorem request_time : ComputableInPolyTime (fun p : Input A × Nat => request p.1 p.2)
    (encProd encInput encNat) encRequest := by
  have hq := fst (encInput (A := A)) encNat
  exact (hq.fst'.prod (snd encInput encNat)).prod hq.snd'

theorem tabulate_time (oracle : Request A → Answer) (h : ComputableInPolyTime oracle encRequest encAnswer) :
    ComputableInPolyTime (tabulate oracle) encInput encTable := by
  apply mapWithInput centres_time
  exact (snd (encInput (A := A)) encNat).prod (h.comp request_time)

theorem graph_time (oracle : Request A → Answer) (h : ComputableInPolyTime oracle encRequest encAnswer) :
    ComputableInPolyTime (graph oracle) encInput encGraph := centres_time.prod (tabulate_time oracle h)

def encCandidates : List Ids ↪ List Bool := encList encIds
def encDecision : Decision ↪ List Bool := encProd encNat encIds

theorem passing_time : ComputableInPolyTime (fun p : Graph × Ids => passing p.1 p.2)
    (encProd encGraph encIds) encBool := by
  let e := encProd encGraph encIds
  apply allWithInput (snd encGraph encIds)
  exact lookup_time.fst'.comp ((fst e encNat).fst'.snd'.prod (snd e encNat))

theorem candidates_time : ComputableInPolyTime candidates encGraph encCandidates := by
  have hm : ComputableInPolyTime (fun g : Graph => g.1.map fun x => reach (g,x)) encGraph encCandidates := by
    apply mapWithInput (fst encIds encTable)
    exact reach_time
  exact filterWithInput hm passing_time

theorem subsetB_time : ComputableInPolyTime (fun p : Ids × Ids => subsetB p.1 p.2)
    (encProd encIds encIds) encBool := by
  let e := encProd encIds encIds
  apply allWithInput (fst encIds encIds)
  exact contains_time.comp ((fst e encNat).snd'.prod (snd e encNat))

theorem minimalCandidates_time : ComputableInPolyTime minimalCandidates encCandidates encCandidates := by
  apply filterWithInput id'
  let e := encProd encCandidates encIds
  apply allWithInput (fst encCandidates encIds)
  have hD := (fst e encIds).snd'
  have hE := snd e encIds
  exact bool_or.comp ((bool_not.comp (subsetB_time.comp (hE.prod hD))).prod (subsetB_time.comp (hD.prod hE)))

theorem choose_time : ComputableInPolyTime choose encGraph encIds :=
  listHeadDWithInput (minimalCandidates_time.comp candidates_time) (const [])

theorem removable_time : ComputableInPolyTime removable encGraph encIds := by
  apply filterWithInput (fst encIds encTable)
  have ha := lookup_time.comp ((fst encGraph encNat).snd'.prod (snd encGraph encNat))
  exact bool_and.comp (ha.fst'.prod (decide_eq' ha.snd' (const [])))

theorem scan_time : ComputableInPolyTime scan encGraph encDecision := by
  have h₀ := decide_eq' (fst encIds encTable) (const [])
  have hr := decide_eq' removable_time (const [])
  have hc := decide_eq' choose_time (const [])
  have h2 : ComputableInPolyTime (fun g : Graph => (2,removable g)) encGraph encDecision :=
    (const (encOut := encNat) 2).prod removable_time
  have h3 : ComputableInPolyTime (fun g : Graph => (3,choose g)) encGraph encDecision :=
    (const (encOut := encNat) 3).prod choose_time
  have h : ComputableInPolyTime (fun g : Graph =>
    if decide (g.1 = []) then (0,[]) else
    if decide (removable g = []) then (if decide (choose g = []) then (1,[]) else (3,choose g))
    else (2,removable g)) encGraph encDecision :=
    ComputableInPolyTime.ite h₀ (const (0,[])) (ComputableInPolyTime.ite hr
      (ComputableInPolyTime.ite hc (const (1,[])) h3) h2)
  apply h.of_enc_eq
  intro g
  simp [scan]

end Time

end NspFormalization.StandardRowTable
