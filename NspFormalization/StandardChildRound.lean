import NspFormalization.StandardRowTable
import NspFormalization.ChildRound

namespace NspFormalization.StandardChildRound

open StandardIndexEncoding StandardRowQueries
open StandardRowState (BlockKey encBlockKey keys)
open StandardRowOrder (Order encOrder active remaining)
open StandardRowTable (Ids Answer Request Decision)
open StandardParentStateSize (prod_length)
open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open ComputableInPolyTime

universe v w
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

/-- A fixed child packet, recorded prefix, status and selected component.
    Status 0 runs, 1 rejects, 2 completes, 3 requests a global restart. -/
abbrev State (A : Palette.{0,v,0} S X) := Packet A × (Order × (Nat × Order))

def start (I : Packet A) : State A := (I,[],0,[])
def pending (s : State A) : Order := remaining s.1 s.2.1
def finish (s : State A) (tag : Nat) (C : Order) : State A := (s.1,s.2.1,tag,C)
def record (s : State A) (k : BlockKey) : State A := (s.1,s.2.1 ++ [k],0,[])

def rowInput (s : State A) : StandardRowTable.Input A := ((pending s).headD (0,0) |>.1,s.2.1,s.1)

def component (s : State A) (d : Nat) (C : Ids) : Order :=
  (pending s).filter fun k => decide (k.1 = d) && StandardRowTable.contains C k.2

theorem mem_component (s : State A) (d : Nat) (C : Ids) (k : BlockKey) :
    k ∈ component s d C ↔ k ∈ pending s ∧ k.1 = d ∧ k.2 ∈ C := by
  simp [component,List.mem_filter,Bool.and_eq_true]

def dispatch (s : State A) (r : Decision) : State A :=
  if r.1 = 2 then
    let k := ((rowInput s).1,r.2.headD 0)
    if k ∈ pending s then record s k else finish s 1 []
  else if r.1 = 3 then finish s 3 (component s (rowInput s).1 r.2)
  else finish s 1 []

def step (oracle : Request A → Answer) (s : State A) : State A :=
  if s.2.2.1 = 0 then
    if pending s = [] then finish s 2 []
    else dispatch s (StandardRowTable.scan (StandardRowTable.graph oracle (rowInput s)))
  else s

def run (oracle : Request A → Answer) (I : Packet A) : State A :=
  (step oracle)^[((occurrences I).length+1)] (start I)

theorem pending_record (s : State A) (k : BlockKey) :
    pending (record s k) = (pending s).filter fun l => decide (l ≠ k) :=
  StandardRowOrder.remaining_record _ _ _

theorem pending_decreases (s : State A) (k : BlockKey) (hk : k ∈ pending s) :
    (pending (record s k)).length < (pending s).length :=
  StandardRowOrder.remaining_decreases _ _ _ hk

theorem pending_subset (s : State A) : pending s ⊆ active s.1 :=
  fun _ hk => ((StandardRowOrder.mem_remaining _ _ _).mp hk).1

theorem rowInput_mem (s : State A) (h : pending s ≠ []) :
    (pending s).headD (0,0) ∈ pending s := by
  cases he : pending s with
  | nil => exact (h he).elim
  | cons k ks => simp

theorem centres_nonempty (s : State A) (h : pending s ≠ []) :
    StandardRowTable.centres (rowInput s) ≠ [] := by
  intro he
  have hm := rowInput_mem s h
  have hc : ((pending s).headD (0,0)).2 ∈ StandardRowTable.centres (rowInput s) := by
    apply (StandardRowTable.mem_centres _ _).mpr
    exact hm
  simp [he] at hc

theorem dispatch_packet (s : State A) (r : Decision) : (dispatch s r).1 = s.1 := by
  unfold dispatch
  split
  · dsimp only
    split <;> rfl
  · split <;> rfl

theorem step_packet (oracle : Request A → Answer) (s : State A) : (step oracle s).1 = s.1 := by
  unfold step
  split
  · split
    · rfl
    · exact dispatch_packet _ _
  · rfl

theorem step_terminal (oracle : Request A → Answer) (s : State A) (h : s.2.2.1 ≠ 0) :
    step oracle s = s := by simp [step,h]

theorem iterate_terminal (oracle : Request A → Answer) (s : State A) (h : s.2.2.1 ≠ 0) (n : Nat) :
    (step oracle)^[n] s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply,step_terminal _ _ h,ih]

/-- Either a step stops or it records an as yet unrecorded actual key. -/
theorem step_running (oracle : Request A → Answer) (s : State A)
    (h : s.2.2.1 = 0) (hr : (step oracle s).2.2.1 = 0) :
    ∃ k ∈ pending s, step oracle s = record s k := by
  let r := StandardRowTable.scan (StandardRowTable.graph oracle (rowInput s))
  by_cases hp : pending s = []
  · simp [step,h,hp,finish] at hr
  · have he : step oracle s = dispatch s r := by simp [step,h,hp,r]
    rw [he] at hr ⊢
    by_cases h2 : r.1 = 2
    · let k : BlockKey := ((rowInput s).1,r.2.headD 0)
      by_cases hk : k ∈ pending s
      · change ((rowInput s).1,r.2.headD 0) ∈ pending s at hk
        exact ⟨k,hk,by simp only [dispatch,h2,ite_true,hk]; rfl⟩
      · change ((rowInput s).1,r.2.headD 0) ∉ pending s at hk
        simp only [dispatch,h2,ite_true,hk,ite_false,finish] at hr
        omega
    · by_cases h3 : r.1 = 3 <;> simp [dispatch,h2,h3,finish] at hr

theorem iterate_finished (oracle : Request A → Answer) (s : State A) (n : Nat)
    (hn : (pending s).length < n) : ((step oracle)^[n] s).2.2.1 ≠ 0 := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    by_cases h : s.2.2.1 = 0
    · rw [Function.iterate_succ_apply]
      by_cases hr : (step oracle s).2.2.1 = 0
      · obtain ⟨k,hk,he⟩ := step_running oracle s h hr
        apply ih
        rw [he]
        have hd := pending_decreases s k hk
        omega
      · rw [iterate_terminal _ _ hr]
        exact hr
    · rw [iterate_terminal _ _ h]
      exact h

theorem run_finished (oracle : Request A → Answer) (I : Packet A) : (run oracle I).2.2.1 ≠ 0 := by
  apply iterate_finished
  exact Nat.lt_succ_of_le (StandardRowOrder.remaining_bound I [])

/-- Size and provenance of both lists in the native round state. -/
def Bounded (I : Packet A) (s : State A) : Prop :=
  s.1 = I ∧ s.2.1 ⊆ active I ∧ s.2.1.Nodup ∧
  s.2.1.length + (pending s).length ≤ (occurrences I).length ∧
  s.2.2.1 ≤ 3 ∧ s.2.2.2 ⊆ active I ∧ s.2.2.2.length ≤ (occurrences I).length

theorem start_bounded (I : Packet A) : Bounded I (start I) := by
  refine ⟨rfl,by simp [start],by simp [start],?_,by simp [start],by simp [start],by simp [start]⟩
  simpa [start,pending] using StandardRowOrder.remaining_bound I []

theorem finish_bounded (I : Packet A) (s : State A) (h : Bounded I s) (tag : Nat) (ht : tag ≤ 3)
    (C : Order) (hc : C ⊆ active I) (hl : C.length ≤ (occurrences I).length) :
    Bounded I (finish s tag C) := ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,ht,hc,hl⟩

theorem record_bounded (I : Packet A) (s : State A) (h : Bounded I s) (k : BlockKey)
    (hk : k ∈ pending s) : Bounded I (record s k) := by
  obtain ⟨hp,hs,hn,hl,_,_,_⟩ := h
  have hm := (StandardRowOrder.mem_remaining _ _ _).mp hk
  refine ⟨hp,?_,?_,?_,by simp [record],by simp [record],by simp [record]⟩
  · intro l hl'
    rcases List.mem_append.mp hl' with he | he
    · exact hs he
    · have he' : l = k := by simpa using he
      simpa [he',hp] using hm.1
  · simp only [record,List.nodup_append,List.nodup_singleton,true_and,hn,List.mem_singleton]
    intro a ha b hb
    exact fun he => hm.2 (hb ▸ he ▸ ha)
  · have hd := pending_decreases s k hk
    simp only [record,List.length_append,List.length_singleton]
    change s.2.1.length + 1 + (pending (record s k)).length ≤ _
    omega

theorem component_subset (I : Packet A) (s : State A) (h : s.1 = I) (d : Nat) (C : Ids) :
    component s d C ⊆ active I := fun _ hk => h ▸ pending_subset s ((mem_component _ _ _ _).mp hk).1

theorem component_bound (I : Packet A) (s : State A) (h : s.1 = I) (d : Nat) (C : Ids) :
    (component s d C).length ≤ (occurrences I).length := by
  exact (List.length_filter_le _ _).trans (h ▸ StandardRowOrder.remaining_bound s.1 s.2.1)

theorem dispatch_bounded (I : Packet A) (s : State A) (h : Bounded I s) (r : Decision) :
    Bounded I (dispatch s r) := by
  unfold dispatch
  split
  · dsimp only
    split
    · exact record_bounded I s h _ ‹_›
    · exact finish_bounded I s h 1 (by decide) [] (by simp) (by simp)
  · split
    · exact finish_bounded I s h 3 (by decide) _ (component_subset I s h.1 _ _) (component_bound I s h.1 _ _)
    · exact finish_bounded I s h 1 (by decide) [] (by simp) (by simp)

theorem step_bounded (oracle : Request A → Answer) (I : Packet A) (s : State A) (h : Bounded I s) :
    Bounded I (step oracle s) := by
  unfold step
  split
  · split
    · exact finish_bounded I s h 2 (by decide) [] (by simp) (by simp)
    · exact dispatch_bounded I s h _
  · exact h

theorem iterate_bounded (oracle : Request A → Answer) (I : Packet A) (s : State A) (h : Bounded I s) (n : Nat) :
    Bounded I ((step oracle)^[n] s) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact step_bounded oracle I _ ih

theorem run_bounded (oracle : Request A → Answer) (I : Packet A) : Bounded I (run oracle I) :=
  iterate_bounded oracle I _ (start_bounded I) _

/-- Actual per-display order readout. It does not enumerate numeric IDs. -/
def orderAt (O : Order) (d : Nat) : Ids := (O.filter fun k => decide (k.1 = d)).map Prod.snd

theorem mem_orderAt (O : Order) (d x : Nat) : x ∈ orderAt O d ↔ (d,x) ∈ O := by
  simp only [orderAt,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨e,y⟩,⟨h,rfl⟩,rfl⟩; exact h
  · intro h; exact ⟨(d,x),⟨h,rfl⟩,rfl⟩

theorem orderAt_append (O P : Order) (d : Nat) : orderAt (O++P) d = orderAt O d ++ orderAt P d := by
  simp [orderAt,List.filter_append,List.map_append]

theorem orderAt_single (k : BlockKey) (d : Nat) : orderAt [k] d = if k.1 = d then [k.2] else [] := by
  by_cases h : k.1 = d <;> simp [orderAt,h]

theorem orderAt_nodup (O : Order) (d : Nat) (h : O.Nodup) : (orderAt O d).Nodup := by
  induction O with
  | nil => simp [orderAt]
  | cons k ks ih =>
    rw [show k::ks = [k]++ks by rfl,orderAt_append,orderAt_single]
    obtain ⟨hk,hn⟩ := List.nodup_cons.mp h
    by_cases he : k.1 = d
    · simp only [he,ite_true,List.singleton_append,List.nodup_cons,mem_orderAt]
      exact ⟨fun hm => hk (by simpa [← he,Prod.eta] using hm),ih hn⟩
    · simpa [he] using ih hn

theorem centres_initial (I : Packet A) (d x : Nat) :
    x ∈ StandardRowTable.centres (d,[],I) ↔ (d,x) ∈ active I := by
  rw [StandardRowTable.mem_centres]
  simp [StandardRowOrder.mem_remaining]

theorem centres_subset (I : Packet A) (s : State A) (h : s.1 = I) (d : Nat) :
    StandardRowTable.centres (d,s.2.1,s.1) ⊆ StandardRowTable.centres (d,[],I) := by
  intro x hx
  apply (centres_initial I d x).mpr
  have hm := (StandardRowTable.mem_centres _ _).mp hx
  exact h ▸ pending_subset s hm

theorem target_list (s : State A) (d x : Nat) :
    StandardRowOrder.targets (pending s) (d,x) =
      RowSearch.drop x (StandardRowTable.centres (d,s.2.1,s.1)) := by
  unfold StandardRowOrder.targets RowSearch.drop StandardRowTable.centres pending
  rw [List.filter_map,List.filter_filter]
  congr 1
  apply List.filter_congr
  intro k _
  simp [Bool.and_comm]

theorem pending_empty_iff (s : State A) : pending s = [] ↔ ∀ k ∈ active s.1, k ∈ s.2.1 := by
  constructor
  · intro he k hk
    by_contra hn
    have hm := (StandardRowOrder.mem_remaining s.1 s.2.1 k).mpr ⟨hk,hn⟩
    change k ∈ pending s at hm
    simp [he] at hm
  · intro h
    by_contra hn
    obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil _ hn
    have hm := (StandardRowOrder.mem_remaining _ _ _).mp hk
    exact hm.2 (h k hm.1)

theorem done_guard (I : Packet A) (s : State A) (h : Bounded I s) (hp : pending s = []) :
    StandardRowOrder.guard I s.2.1 = true := by
  apply (StandardRowOrder.guard_iff _ _).mpr
  intro k
  exact ⟨fun hk => h.2.1 hk,fun hk => (pending_empty_iff s).mp hp k (h.1.symm ▸ hk)⟩

theorem step_done_pending (oracle : Request A → Answer) (s : State A)
    (h : (step oracle s).2.2.1 = 2) (hs : s.2.2.1 = 2 → pending s = []) : pending (step oracle s) = [] := by
  by_cases hr : s.2.2.1 = 0
  · by_cases hp : pending s = []
    · simp only [step,hr,ite_true,hp]
      exact hp
    · simp only [step,hr,ite_true,hp,ite_false] at h
      unfold dispatch at h
      split at h
      · dsimp only at h
        split at h <;> simp [record,finish] at h
      · split at h <;> simp [finish] at h
  · rw [step_terminal _ _ hr] at h ⊢
    exact hs h

theorem iterate_done_pending (oracle : Request A → Answer) (s : State A) (n : Nat)
    (hs : s.2.2.1 = 2 → pending s = []) :
    ((step oracle)^[n] s).2.2.1 = 2 → pending ((step oracle)^[n] s) = [] := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fun h => step_done_pending _ _ h ih

theorem run_done_guard (oracle : Request A → Answer) (I : Packet A)
    (h : (run oracle I).2.2.1 = 2) : StandardRowOrder.guard I (run oracle I).2.1 = true :=
  done_guard I _ (run_bounded oracle I)
    (iterate_done_pending oracle (start I) _ (by simp [start]) h)

/-- The selected component is encoded by actual occurrences of its keys.
    Membership, rather than multiplicity, is the relevant readout. -/
def mergeDisplay (C : Order) : Nat := (C.headD (0,0)).1
def mergeLabels (C : Order) : Ids := C.map Prod.snd

theorem component_labels (s : State A) (d : Nat) (C : Ids)
    (hc : C ⊆ StandardRowTable.centres (d,s.2.1,s.1)) (x : Nat) :
    x ∈ mergeLabels (component s d C) ↔ x ∈ C := by
  simp only [mergeLabels,List.mem_map]
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ((mem_component _ _ _ _).mp hk).2.2
  · intro hx
    exact ⟨(d,x),(mem_component _ _ _ _).mpr ⟨(StandardRowTable.mem_centres _ _).mp (hc hx),rfl,hx⟩,rfl⟩

theorem component_display (s : State A) (d : Nat) (C : Ids)
    (hc : C ⊆ StandardRowTable.centres (d,s.2.1,s.1)) (hne : C ≠ []) :
    mergeDisplay (component s d C) = d := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hne
  have hm := (component_labels s d C hc x).mpr hx
  cases he : component s d C with
  | nil => simp [he,mergeLabels] at hm
  | cons k ks =>
    have hk : k ∈ component s d C := he.symm ▸ List.mem_cons_self
    simpa [mergeDisplay,he] using ((mem_component _ _ _ _).mp hk).2.1

/-- An exact semantic certificate for the decision made at a single
    running prefix, using the fixed full witness space of this display. -/
theorem scan_step_correct {W : Type w} (F : RowSearch.Family Nat W) (oracle : Request A → Answer)
    (s : State A) (hs : s.2.2.1 = 0) (hn : pending s ≠ [])
    (ha : F.active = StandardRowTable.centres (rowInput s))
    (ho : ∀ c ∈ StandardRowTable.centres (rowInput s),
      match StandardRowTable.asOption (oracle (StandardRowTable.request (rowInput s) c)) with
      | none => ¬ ∃ a : W, (F.row c).Weak a
      | some C => (F.row c).Certified C)
    (combine : ∀ x ∈ F.active, (F.row x).Combination) :
    (∃ k ∈ pending s, k.1 = (rowInput s).1 ∧ step oracle s = record s k ∧ (F.row k.2).Certified []) ∨
    ((step oracle s).2.2.1 = 1 ∧ ¬ ∃ a : W, F.full a) ∨
    ((step oracle s).2.2.1 = 3 ∧
      mergeDisplay (step oracle s).2.2.2 = (rowInput s).1 ∧
      mergeLabels (step oracle s).2.2.2 ⊆ F.active ∧
      (∃ x ∈ mergeLabels (step oracle s).2.2.2, ∃ y ∈ mergeLabels (step oracle s).2.2.2, x ≠ y) ∧
      ∀ a : W, F.full a → ∀ x ∈ mergeLabels (step oracle s).2.2.2, ∀ y ∈ mergeLabels (step oracle s).2.2.2,
        (F.row x).sign a y = .eq) := by
  let q := rowInput s
  let g := StandardRowTable.graph oracle q
  have hga : g.1 = F.active := ha.symm
  have ht := StandardRowTable.table_correct F oracle q ha ho
  have hsc := StandardRowTable.scan_correct F g hga ht combine
  have hgne : g.1 ≠ [] := centres_nonempty s hn
  have he : step oracle s = dispatch s (StandardRowTable.scan g) := by simp [step,hs,hn,g,q]
  rw [he]
  by_cases hr : StandardRowTable.removable g = []
  · by_cases hc : StandardRowTable.choose g = []
    · have hno : ¬ ∃ a : W, F.full a := by
        simpa [StandardRowTable.scan,StandardRowTable.decode,hgne,hr,hc,RowSearch.Family.ScanCorrect] using hsc
      right; left
      exact ⟨by simp [StandardRowTable.scan,hgne,hr,hc,dispatch,finish],hno⟩
    · let C := StandardRowTable.choose g
      have hm : C ⊆ F.active ∧ (∃ x ∈ C, ∃ y ∈ C, x ≠ y) ∧
          ∀ a : W, F.full a → ∀ x ∈ C, ∀ y ∈ C, (F.row x).sign a y = .eq := by
        simpa [StandardRowTable.scan,StandardRowTable.decode,hgne,hr,hc,RowSearch.Family.ScanCorrect,C] using hsc
      have hsub : C ⊆ StandardRowTable.centres (q.1,s.2.1,s.1) := by
        intro x hx
        change x ∈ StandardRowTable.centres (rowInput s)
        rw [← ha]
        exact hm.1 hx
      have hread := component_labels s q.1 C hsub
      have hdisplay := component_display s q.1 C hsub hc
      have hout : dispatch s (StandardRowTable.scan g) = finish s 3 (component s q.1 C) := by
        simp [StandardRowTable.scan,hgne,hr,hc,dispatch,q,C]
      right; right
      rw [hout]
      change 3 = 3 ∧ mergeDisplay (component s q.1 C) = q.1 ∧ _
      refine ⟨rfl,hdisplay,fun x hx => hm.1 ((hread x).mp hx),?_,?_⟩
      · obtain ⟨x,hx,y,hy,hxy⟩ := hm.2.1
        exact ⟨x,(hread x).mpr hx,y,(hread y).mpr hy,hxy⟩
      · intro a ha' x hx y hy
        exact hm.2.2 a ha' x ((hread x).mp hx) y ((hread y).mp hy)
  · let c := (StandardRowTable.removable g).headD 0
    have hcert : c ∈ F.active ∧ (F.row c).Certified [] := by
      simpa [StandardRowTable.scan,StandardRowTable.decode,hgne,hr,RowSearch.Family.ScanCorrect,c] using hsc
    let k : BlockKey := (q.1,c)
    have hk : k ∈ pending s := by
      apply (StandardRowTable.mem_centres (rowInput s) c).mp
      exact ha ▸ hcert.1
    have hout : dispatch s (StandardRowTable.scan g) = record s k := by
      simp only [StandardRowTable.scan,hgne,ite_false,hr,dispatch,ite_true]
      change (if k ∈ pending s then record s k else finish s 1 []) = record s k
      simp [hk]
    exact Or.inl ⟨k,hk,rfl,hout,hcert.2⟩

/-- An accumulated prefix retains a witness for each recorded row against
    every later recorded block and every still pending block. -/
def StrictPrefix {W : Type w} (F : RowSearch.Family Nat W) (xs rest : Ids) : Prop :=
  ∀ x ∈ xs, ∃ a : W, (F.row x).base a ∧ ∀ y, RowSearch.Before xs x y ∨ y ∈ rest →
    (F.row x).rowList y a ∧ (F.row x).sign a y = .lt

theorem strictPrefix_mono {W : Type w} (F : RowSearch.Family Nat W) (xs rest rest' : Ids)
    (h : StrictPrefix F xs rest) (hs : rest' ⊆ rest) : StrictPrefix F xs rest' := by
  intro x hx
  obtain ⟨a,ha,hh⟩ := h x hx
  exact ⟨a,ha,fun y hy => hh y (hy.elim Or.inl (fun h => Or.inr (hs h)))⟩

theorem before_single (x y z : Nat) : ¬ RowSearch.Before [z] x y := by
  simp [RowSearch.Before.cons_iff]

theorem strictPrefix_append {W : Type w} (F : RowSearch.Family Nat W) (xs rest rest' : Ids) (x : Nat)
    (h : StrictPrefix F xs rest) (hn : x ∉ xs) (hx : x ∈ rest) (hsub : rest' ⊆ rest)
    (hnew : ∃ a : W, (F.row x).base a ∧ ∀ y ∈ rest', (F.row x).rowList y a ∧ (F.row x).sign a y = .lt) :
    StrictPrefix F (xs++[x]) rest' := by
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · obtain ⟨a,ha,hh⟩ := h z hz
    refine ⟨a,ha,fun y hy => hh y ?_⟩
    rcases hy with hy | hy
    · rcases RowSearch.Before.append_iff.mp hy with hy | hy | ⟨_,hy⟩
      · exact Or.inl hy
      · exact (before_single z y x hy).elim
      · have he : y = x := by simpa using hy
        exact Or.inr (he.symm ▸ hx)
    · exact Or.inr (hsub hy)
  · have he : z = x := by simpa using hz
    subst z
    obtain ⟨a,ha,hh⟩ := hnew
    refine ⟨a,ha,fun y hy => hh y ?_⟩
    rcases hy with hy | hy
    · rcases RowSearch.Before.append_iff.mp hy with hy | hy | ⟨hy,_⟩
      · exact (hn hy.members.1).elim
      · exact (before_single x y x hy).elim
      · exact (hn hy).elim
    · exact hy

theorem strictPrefix_complete {W : Type w} (F : RowSearch.Family Nat W) (xs : Ids)
    (h : StrictPrefix F xs []) : F.StrictRows xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    obtain ⟨a,ha,hh⟩ := hx
    refine ⟨⟨a,ha,fun y hy => hh y (Or.inl (.here hy))⟩,ih ?_⟩
    intro z hz
    obtain ⟨b,hb,hb'⟩ := h z (List.mem_cons_of_mem _ hz)
    exact ⟨b,hb,fun y hy => hb' y (hy.elim (fun h' => Or.inl (.later h')) Or.inr)⟩

variable {W : Type w} (G : RowSearch.Assembly Nat Nat W)

/-- The assembly's displays and initial active lists are precisely the
    concrete positive keys; duplicate occurrences need not be removed. -/
def Matches (I : Packet A) : Prop :=
  (∀ k ∈ active I, k.1 ∈ G.displays) ∧
  ∀ d ∈ G.displays, (G.family d).active = StandardRowTable.centres (d,[],I)

def PrefixOK (s : State A) : Prop := ∀ d ∈ G.displays,
  StrictPrefix (G.family d) (orderAt s.2.1 d) (StandardRowTable.centres (d,s.2.1,s.1))

theorem prefix_start (I : Packet A) : PrefixOK G (start I) := by
  intro d hd x hx
  simp [start,orderAt] at hx

theorem record_centres (s : State A) (k : BlockKey) (d y : Nat) :
    y ∈ StandardRowTable.centres (d,(record s k).2.1,(record s k).1) ↔
    y ∈ StandardRowTable.centres (d,s.2.1,s.1) ∧ (d,y) ≠ k := by
  rw [StandardRowTable.mem_centres,StandardRowTable.mem_centres]
  change (d,y) ∈ pending (record s k) ↔ _
  rw [pending_record,List.mem_filter]
  simp [pending]

theorem prefix_record (s : State A) (k : BlockKey) (hk : k ∈ pending s) (h : PrefixOK G s)
    (hnew : ∃ a : W, ((G.family k.1).row k.2).base a ∧
      ∀ y ∈ StandardRowTable.centres (k.1,s.2.1,s.1), y ≠ k.2 →
        ((G.family k.1).row k.2).rowList y a ∧ ((G.family k.1).row k.2).sign a y = .lt) :
    PrefixOK G (record s k) := by
  intro d hd
  have hsub : StandardRowTable.centres (d,(record s k).2.1,(record s k).1) ⊆
      StandardRowTable.centres (d,s.2.1,s.1) := fun y hy => ((record_centres s k d y).mp hy).1
  have he : orderAt (record s k).2.1 d = orderAt s.2.1 d ++ orderAt [k] d :=
    orderAt_append s.2.1 [k] d
  rw [he,orderAt_single]
  by_cases hd' : k.1 = d
  · subst d
    simp only [ite_true]
    refine strictPrefix_append _ _ _ _ _ (h k.1 hd) ?_ ?_ hsub ?_
    · intro hm
      have hh := (mem_orderAt _ _ _).mp hm
      exact ((StandardRowOrder.mem_remaining _ _ _).mp hk).2 (by simpa [Prod.eta] using hh)
    · apply (StandardRowTable.mem_centres _ _).mpr
      change (k.1,k.2) ∈ pending s
      simpa only [Prod.eta] using hk
    · obtain ⟨a,ha,hh⟩ := hnew
      refine ⟨a,ha,fun y hy => hh y (hsub hy) ?_⟩
      intro hy'
      subst y
      exact ((record_centres s k k.1 k.2).mp hy).2 (Prod.eta _)
  · simp only [hd',ite_false,List.append_nil]
    exact strictPrefix_mono _ _ _ _ (h d hd) hsub

theorem prefix_complete (I : Packet A) (s : State A) (hm : Matches G I) (hb : Bounded I s)
    (h : PrefixOK G s) (hp : pending s = []) : G.Valid (orderAt s.2.1) ∧
      ∀ d ∈ G.displays, (G.family d).StrictRows (orderAt s.2.1 d) := by
  refine ⟨?_,?_⟩
  · intro d hd
    refine ⟨orderAt_nodup _ _ hb.2.2.1,fun x => ?_⟩
    rw [mem_orderAt,hm.2 d hd,centres_initial]
    exact (StandardRowOrder.guard_iff I s.2.1).mp (done_guard I s hb hp) (d,x)
  · intro d hd
    have he : StandardRowTable.centres (d,s.2.1,s.1) = [] := by
      by_contra hn
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hn
      have hk := (StandardRowTable.mem_centres _ _).mp hx
      change (d,x) ∈ pending s at hk
      simp [hp] at hk
    exact strictPrefix_complete _ _ (he ▸ h d hd)

theorem selected_display (I : Packet A) (s : State A) (hm : Matches G I) (h : s.1 = I)
    (hp : pending s ≠ []) : (rowInput s).1 ∈ G.displays := by
  exact hm.1 _ (h ▸ pending_subset s (rowInput_mem s hp))

theorem restricted_subset (I : Packet A) (s : State A) (hm : Matches G I) (h : s.1 = I)
    (hp : pending s ≠ []) : StandardRowTable.centres (rowInput s) ⊆ (G.family (rowInput s).1).active := by
  rw [hm.2 _ (selected_display G I s hm h hp)]
  exact centres_subset I s h _

/-- Only legal selected centre requests have to have certified answers. -/
def AnswersCorrect (I : Packet A) (oracle : Request A → Answer) (hm : Matches G I) : Prop :=
  ∀ s (hb : Bounded I s) (hp : pending s ≠ []), ∀ c ∈ StandardRowTable.centres (rowInput s),
    let F := (G.family (rowInput s).1).restrict (StandardRowTable.centres (rowInput s))
      (restricted_subset G I s hm hb.1 hp)
    match StandardRowTable.asOption (oracle (StandardRowTable.request (rowInput s) c)) with
    | none => ¬ ∃ a : W, (F.row c).Weak a
    | some C => (F.row c).Certified C

/-- Correctness of the literal state, including the complete per-display
    strict rows needed by the assembly theorem. -/
def Correct (s : State A) : Prop :=
  match s.2.2.1 with
  | 0 => PrefixOK G s
  | 1 => ¬ ∃ a : W, G.Full a
  | 2 => G.Valid (orderAt s.2.1) ∧ ∀ d ∈ G.displays, (G.family d).StrictRows (orderAt s.2.1 d)
  | _ => mergeDisplay s.2.2.2 ∈ G.displays ∧ G.MergeCertificate (mergeDisplay s.2.2.2) (mergeLabels s.2.2.2)

theorem step_correct (I : Packet A) (oracle : Request A → Answer) (hm : Matches G I)
    (ho : AnswersCorrect G I oracle hm) (scope : G.Scoped)
    (combine : ∀ d ∈ G.displays, ∀ x ∈ (G.family d).active, ((G.family d).row x).Combination)
    (s : State A) (hb : Bounded I s) (h : Correct G s) : Correct G (step oracle s) := by
  by_cases hs : s.2.2.1 = 0
  · have hpre : PrefixOK G s := by simpa [Correct,hs] using h
    by_cases hp : pending s = []
    · simp only [step,hs,ite_true,hp]
      exact prefix_complete G I s hm hb hpre hp
    · let d := (rowInput s).1
      let F := G.family d
      have hd := selected_display G I s hm hb.1 hp
      have hsub := restricted_subset G I s hm hb.1 hp
      let R := F.restrict (StandardRowTable.centres (rowInput s)) hsub
      have hco : ∀ x ∈ R.active, (R.row x).Combination := fun x hx =>
        F.restrict_combination _ _ x hx (combine d hd x (hsub hx))
      have hsc := scan_step_correct R oracle s hs hp rfl (ho s hb hp) hco
      rcases hsc with ⟨k,hk,hkd,he,hcert⟩ | ⟨htag,hno⟩ | ⟨htag,hD,hC,hne,hmerge⟩
      · rw [he]
        change PrefixOK G (record s k)
        apply prefix_record G s k hk hpre
        obtain ⟨a,ha,hx⟩ := hcert.2.2
        change k.1 = d at hkd
        refine ⟨a,?_,?_⟩
        · rw [hkd]; exact ha.1
        · intro y hy hyn
          have ht : y ∈ (R.row k.2).targets := by
            change y ∈ RowSearch.drop k.2 (StandardRowTable.centres (rowInput s))
            apply (RowSearch.mem_drop _ _ _).mpr
            rw [hkd] at hy
            exact ⟨hy,hyn⟩
          have hh := ha.2 y ht
          have hne' : (R.row k.2).sign a y ≠ .eq := by
            intro he'
            have hz := (hx y ht).mp he'
            simp at hz
          have hlt : (R.row k.2).sign a y = .lt := by
            cases hsign : (R.row k.2).sign a y <;> simp_all
          rw [hkd]
          exact ⟨hh.1,hlt⟩
      · simp only [Correct,htag]
        rintro ⟨a,ha⟩
        exact hno ⟨a,(scope d hd a).mpr ha⟩
      · simp only [Correct,htag,hD]
        exact ⟨hd,fun x hx => hsub (hC hx),hne,fun a ha => hmerge a ((scope d hd a).mpr ha)⟩
  · rw [step_terminal _ _ hs]
    exact h

theorem run_correct (I : Packet A) (oracle : Request A → Answer) (hm : Matches G I)
    (ho : AnswersCorrect G I oracle hm) (scope : G.Scoped)
    (combine : ∀ d ∈ G.displays, ∀ x ∈ (G.family d).active, ((G.family d).row x).Combination) :
    Correct G (run oracle I) := by
  have hi (n : Nat) : Correct G ((step oracle)^[n] (start I)) := by
    induction n with
    | zero => exact prefix_start G I
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step_correct G I oracle hm ho scope combine _ (iterate_bounded oracle I _ (start_bounded I) n) ih
  exact hi _


/-- The selected component is a genuine merger of two distinct actual
    child blocks, so a restart strictly decreases the native class count. -/
theorem merge_legal_of_active (I : Packet A) (d x : Nat) (C : Ids)
    (hx : x ∈ C) (hk : (d,x) ∈ active I) : x ∈ StandardRowState.legal I d C := by
  obtain ⟨hkey,hd⟩ := (StandardRowOrder.mem_active I (d,x)).mp hk
  obtain ⟨a,ha,he⟩ := (StandardRowOrder.mem_keys I (d,x)).mp hkey
  exact (StandardRowState.legal_iff I d C x).mpr ⟨hx,hd,a,ha,congrArg Prod.fst he,congrArg Prod.snd he⟩

variable [DecidableEq S] in
theorem certified_merge_progress (I : Packet A) (s : State A) (n : Nat)
    (hm : Matches G I) (hv : valid (n+2) (I.1 ++ I.2) = true)
    (h : Correct G s) (htag : s.2.2.1 = 3) :
    StandardRowState.count (StandardRowState.merge I (mergeDisplay s.2.2.2) (mergeLabels s.2.2.2)) <
      StandardRowState.count I := by
  simp only [Correct,htag] at h
  let d := mergeDisplay s.2.2.2
  let C := mergeLabels s.2.2.2
  obtain ⟨x,hx,y,hy,hxy⟩ := h.2.2.1
  have hk (z : Nat) (hz : z ∈ C) : (d,z) ∈ active I :=
    (centres_initial I d z).mp (hm.2 d h.1 ▸ h.2.1 hz)
  exact StandardRowState.count_decreases n I d C hv x y hxy
    (merge_legal_of_active I d x C hx (hk x hx)) (merge_legal_of_active I d y C hy (hk y hy))

section Time

variable [Finite S] [∀ s t, Finite (A.Colour s t)]

noncomputable def encState : State A ↪ List Bool :=
  encProd encPacket (encProd encOrder (encProd encNat encOrder))

def encFinish : (Nat × Order) ↪ List Bool := encProd encNat encOrder

theorem start_time : ComputableInPolyTime (start (A := A)) encPacket encState :=
  id'.prod (const ([],0,[]))

theorem pending_time : ComputableInPolyTime (pending (A := A)) encState encOrder := by
  have hp := fst (encPacket (A := A)) (encProd encOrder encFinish)
  have ho := snd (encPacket (A := A)) (encProd encOrder encFinish)
  exact StandardRowOrder.remaining_time.comp (hp.prod ho.fst')

theorem finish_time : ComputableInPolyTime (fun p : State A × (Nat × Order) => finish p.1 p.2.1 p.2.2)
    (encProd encState encFinish) encState := by
  have hs := fst (encState (A := A)) encFinish
  exact hs.fst'.prod (hs.snd'.fst'.prod (snd encState encFinish))

theorem record_time : ComputableInPolyTime (fun p : State A × BlockKey => record p.1 p.2)
    (encProd encState encBlockKey) encState := by
  have hs := fst (encState (A := A)) encBlockKey
  have hk := snd (encState (A := A)) encBlockKey
  have ha := listAppend' hs.snd'.fst' ((cons encBlockKey).comp (hk.prod (const [])))
  exact hs.fst'.prod (ha.prod (const (encOut := encFinish) (0,[])))

theorem rowInput_time : ComputableInPolyTime (rowInput (A := A)) encState StandardRowTable.encInput := by
  have hs := snd (encPacket (A := A)) (encProd encOrder encFinish)
  have hp := fst (encPacket (A := A)) (encProd encOrder encFinish)
  have hd := (listHeadDWithInput (pending_time (A := A)) (const (0,0))).fst'
  exact hd.prod (hs.fst'.prod hp)

theorem member_time : ComputableInPolyTime (fun p : Order × BlockKey => decide (p.2 ∈ p.1))
    (encProd encOrder encBlockKey) encBool := by
  let e := encProd encOrder encBlockKey
  have ha : ComputableInPolyTime (fun p : Order × BlockKey => p.1.any fun k => decide (k = p.2)) e encBool := by
    apply anyWithInput (fst encOrder encBlockKey)
    exact decide_eq' (snd e encBlockKey) (fst e encBlockKey).snd'
  apply ha.of_enc_eq
  intro p
  have he : decide (p.2 ∈ p.1) = p.1.any (fun k => decide (k = p.2)) := by
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true]
  rw [he]

theorem component_time : ComputableInPolyTime (fun p : State A × (Nat × Ids) => component p.1 p.2.1 p.2.2)
    (encProd encState StandardRowTable.encDecision) encOrder := by
  let e := encProd (encState (A := A)) StandardRowTable.encDecision
  apply filterWithInput (pending_time.comp (fst encState StandardRowTable.encDecision))
  have hq := (fst e encBlockKey).snd'
  have hk := snd e encBlockKey
  exact bool_and.comp ((decide_eq' hk.fst' hq.fst').prod
    (StandardRowTable.contains_time.comp (hq.snd'.prod hk.snd')))

theorem dispatch_time : ComputableInPolyTime (fun p : State A × Decision => dispatch p.1 p.2)
    (encProd encState StandardRowTable.encDecision) encState := by
  let e := encProd (encState (A := A)) StandardRowTable.encDecision
  have hs := fst (encState (A := A)) StandardRowTable.encDecision
  have hr := snd (encState (A := A)) StandardRowTable.encDecision
  have hd := (rowInput_time.comp hs).fst'
  have hk := hd.prod (listHeadDWithInput hr.snd' (const 0))
  have hm := member_time.comp ((pending_time.comp hs).prod hk)
  have hrecord := record_time.comp (hs.prod hk)
  have hreject : ComputableInPolyTime (fun p : State A × Decision => finish p.1 1 []) e encState :=
    finish_time.comp (hs.prod (const (encOut := encFinish) (1,[])))
  have hC := component_time.comp (hs.prod (hd.prod hr.snd'))
  have hmerge : ComputableInPolyTime (fun p : State A × Decision => finish p.1 3 (component p.1 (rowInput p.1).1 p.2.2)) e encState :=
    finish_time.comp (hs.prod ((const (encOut := encNat) 3).prod hC))
  have h := ComputableInPolyTime.ite (decide_eq' hr.fst' (const 2))
    (ComputableInPolyTime.ite hm hrecord hreject)
    (ComputableInPolyTime.ite (decide_eq' hr.fst' (const 3)) hmerge hreject)
  apply h.of_enc_eq
  intro p
  simp [dispatch]

theorem step_time (oracle : Request A → Answer)
    (ho : ComputableInPolyTime oracle StandardRowTable.encRequest StandardRowTable.encAnswer) :
    ComputableInPolyTime (step oracle) encState encState := by
  have hs := snd (encPacket (A := A)) (encProd encOrder encFinish)
  have hscan := StandardRowTable.scan_time.comp ((StandardRowTable.graph_time oracle ho).comp rowInput_time)
  have hdispatch := dispatch_time.comp (id'.prod hscan)
  have hdone : ComputableInPolyTime (fun s : State A => finish s 2 []) encState encState :=
    finish_time.comp (id'.prod (const (encOut := encFinish) (2,[])))
  have h := ComputableInPolyTime.ite (decide_eq' hs.snd'.fst' (const 0))
    (ComputableInPolyTime.ite (decide_eq' pending_time (const [])) hdone hdispatch) id'
  apply h.of_enc_eq
  intro s
  simp [step,Function.comp_def]

theorem child_length_le (a : Name) : (encNat (child a)).length ≤ (encName a).length := by
  rcases a with ⟨i,l⟩
  cases l with
  | nil => change 0 ≤ _; omega
  | cons d t => cases t with
    | nil => change 0 ≤ _; omega
    | cons c t =>
      simp only [child,List.tail_cons,List.headD_cons,encName,prod_length,StandardParentStateSize.list_cons_length]
      omega

theorem key_size (I : Packet A) (k : BlockKey) (hk : k ∈ keys I) :
    (encBlockKey k).length ≤ 3*(encPacket I).length+1 := by
  obtain ⟨a,ha,he⟩ := (StandardRowOrder.mem_keys I k).mp hk
  rw [← he]
  have hd := StandardRowStateSize.display_length_le a.2
  have hc := child_length_le a.2
  rcases StandardParentStateSize.tag_name_raw_or_default I a ha with hz | hm
  · rw [hz]
    change 1 ≤ _
    omega
  · have hl := StandardRowStateSize.raw_name_length_le I a.2 hm
    rw [StandardRowOrder.blockKey,encBlockKey,prod_length]
    change 2*(encNat (display a.2)).length+1+(encNat (child a.2)).length ≤ _
    omega

theorem list_size (I : Packet A) (xs : Order) (hs : xs ⊆ active I)
    (hl : xs.length ≤ (occurrences I).length) :
    (encOrder xs).length ≤ (6*(encPacket I).length+3)*(2*(encPacket I).length) := by
  have hb := StandardRowStateSize.list_length_bound encBlockKey xs (3*(encPacket I).length+1)
    (fun k hk => key_size I k ((StandardRowOrder.mem_active I k).mp (hs hk)).1)
  have hn := hl.trans (StandardRowStateSize.occurrence_bound I)
  calc
    (encOrder xs).length ≤ (2*(3*(encPacket I).length+1)+1)*xs.length := hb
    _ = (6*(encPacket I).length+3)*xs.length := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hn

theorem status_size (n : Nat) (h : n ≤ 3) : (encNat n).length ≤ 2 := by
  have he : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases he with rfl | rfl | rfl | rfl <;> decide

def bound (n : Nat) : Nat := 2*n+3*(6*n+3)*(2*n)+8

theorem state_size (I : Packet A) (s : State A) (h : Bounded I s) :
    (encState s).length ≤ bound (encPacket I).length := by
  obtain ⟨hp,hs,_,hl,ht,hC,hCl⟩ := h
  have ho := list_size I s.2.1 hs (by omega)
  have hc := list_size I s.2.2.2 hC hCl
  have ht' := status_size _ ht
  simp only [encState,prod_length,hp,bound]
  change 2*(encPacket I).length+1+(2*(encOrder s.2.1).length+1+
    (2*(encNat s.2.2.1).length+1+(encOrder s.2.2.2).length)) ≤ _
  have he : 3*(6*(encPacket I).length+3)*(2*(encPacket I).length) =
      3*((6*(encPacket I).length+3)*(2*(encPacket I).length)) := by ring
  rw [he]
  omega

theorem bound_poly : Cslib.PolynomiallyBounded bound := by
  exact (((Cslib.PolynomiallyBounded.const 2).mul Cslib.PolynomiallyBounded.id).add
    (((Cslib.PolynomiallyBounded.const 3).mul
      (((Cslib.PolynomiallyBounded.const 6).mul Cslib.PolynomiallyBounded.id).add
        (Cslib.PolynomiallyBounded.const 3))).mul
      ((Cslib.PolynomiallyBounded.const 2).mul Cslib.PolynomiallyBounded.id))).add
    (Cslib.PolynomiallyBounded.const 8)

theorem mergeDisplay_time : ComputableInPolyTime mergeDisplay encOrder encNat :=
  (listHeadDWithInput id' (const (encOut := encBlockKey) (0,0))).fst'

theorem mergeLabels_time : ComputableInPolyTime mergeLabels encOrder StandardRowTable.encIds :=
  map (snd encNat encNat)

theorem run_time (oracle : Request A → Answer)
    (ho : ComputableInPolyTime oracle StandardRowTable.encRequest StandardRowTable.encAnswer) :
    ComputableInPolyTime (run oracle) encPacket encState := by
  have hf := unary_succ.comp (length_list' (occurrences_time (A := A)))
  have hb : PolyBounded (fun I : Packet A => (encPacket I).length)
      (fun I => bound (encPacket I).length) := ⟨bound,bound_poly,fun _ => le_rfl⟩
  exact (iterate_spec hf start_time (step_time oracle ho)
    (fun I _ s => Bounded I s) start_bounded
    (fun I _ s _ h => step_bounded oracle I s h) hb (fun I _ s _ h => state_size I s h)).1

end Time

end NspFormalization.StandardChildRound
