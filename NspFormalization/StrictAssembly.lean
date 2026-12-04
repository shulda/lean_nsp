import NspFormalization.ChildOrder

namespace NspFormalization.RowSearch

universe b w d

/-- The order on positions of a trial list, before interpretation by a witness. -/
inductive Before {B : Type b} : List B → B → B → Prop where
  | here {x y : B} {xs : List B} : y ∈ xs → Before (x::xs) x y
  | later {x y z : B} {xs : List B} : Before xs x y → Before (z::xs) x y

namespace Before
variable {B : Type b} {xs : List B} {x y : B}

theorem members (h : Before xs x y) : x ∈ xs ∧ y ∈ xs := by
  induction h with
  | here h => exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ h⟩
  | later _ ih => exact ⟨List.mem_cons_of_mem _ ih.1,List.mem_cons_of_mem _ ih.2⟩

theorem cons_iff {a : B} : Before (a::xs) x y ↔ (x = a ∧ y ∈ xs) ∨ Before xs x y := by
  constructor
  · intro h; cases h with
    | here h => exact Or.inl ⟨rfl,h⟩
    | later h => exact Or.inr h
  · rintro (⟨rfl,h⟩ | h)
    · exact .here h
    · exact .later h

theorem total (hx : x ∈ xs) (hy : y ∈ xs) (hne : x ≠ y) : Before xs x y ∨ Before xs y x := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with hxa | hxt
    · subst a
      exact Or.inl (.here ((List.mem_cons.mp hy).resolve_left (Ne.symm hne)))
    · rcases List.mem_cons.mp hy with hya | hyt
      · subst a
        exact Or.inr (.here hxt)
      · exact (ih hxt hyt).elim (fun h => Or.inl (.later h)) (fun h => Or.inr (.later h))

theorem asymmetric (hn : xs.Nodup) (h : Before xs x y) : ¬ Before xs y x := by
  intro h'
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    obtain ⟨ha,hn'⟩ := List.nodup_cons.mp hn
    rcases cons_iff.mp h with ⟨hxa,hy⟩ | ht
    · subst a
      rcases cons_iff.mp h' with ⟨_,hx⟩ | ht'
      · exact ha hx
      · exact ha ht'.members.2
    · rcases cons_iff.mp h' with ⟨hya,_⟩ | ht'
      · subst a
        exact ha ht.members.2
      · exact ih hn' ht ht'

@[simp] theorem not_nil : ¬ Before ([] : List B) x y := by intro h; cases h

theorem append_iff {as bs : List B} : Before (as++bs) x y ↔
    Before as x y ∨ Before bs x y ∨ (x ∈ as ∧ y ∈ bs) := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.cons_append,cons_iff,List.mem_append,List.mem_cons,ih]
    tauto

theorem reverse_iff : Before xs.reverse x y ↔ Before xs y x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.reverse_cons,append_iff,ih,cons_iff,not_nil,List.not_mem_nil,and_false,or_false,false_or,List.mem_reverse,List.mem_singleton]
    tauto

variable [DecidableEq B]

theorem of_drop {a : B} (h : Before (drop a xs) x y) : Before xs x y := by
  induction xs with
  | nil => cases h
  | cons z zs ih =>
    by_cases hz : z = a
    · have h' : Before (drop a zs) x y := by simpa [drop,hz] using h
      exact .later (ih h')
    · have h' : Before (z::drop a zs) x y := by simpa [drop,hz] using h
      rcases cons_iff.mp h' with ⟨rfl,hy⟩ | h'
      · exact .here (drop_subset a zs hy)
      · exact .later (ih h')

end Before

namespace Family
variable {B : Type b} {W : Type w} (F : Family B W)

theorem reverse_strict {a : W} {x y : B} (h : (F.row x).sign a y = .lt) : (F.row y).sign a x = .gt := by
  have hxy : F.le a x y := (F.sign_weak x a y).mp (by rw [h]; decide)
  by_contra hn
  have hyx := (F.sign_weak y a x).mp hn
  have he := (F.sign_tie x a y).mpr ⟨hxy,hyx⟩
  rw [h] at he
  contradiction

theorem strictRows_at {xs : List B} (h : F.StrictRows xs) (hn : xs.Nodup) (x : B) (hx : x ∈ xs) :
    ∃ a : W, (F.row x).base a ∧ ∀ y, Before xs x y → (F.row x).rowList y a ∧ (F.row x).sign a y = .lt := by
  induction xs with
  | nil => simp at hx
  | cons z zs ih =>
    obtain ⟨hnz,hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨hhead,htail⟩ := h
    rcases List.mem_cons.mp hx with hxz | hxt
    · subst z
      obtain ⟨a,ha,hr⟩ := hhead
      exact ⟨a,ha,fun y hy => (Before.cons_iff.mp hy).elim (fun h => hr y h.2) (fun h => (hnz h.members.1).elim)⟩
    · obtain ⟨a,ha,hr⟩ := ih htail hn' hxt
      refine ⟨a,ha,fun y hy => ?_⟩
      rcases Before.cons_iff.mp hy with ⟨he,_⟩ | hyt
      · subst z
        exact (hnz hxt).elim
      · exact hr y hyt

end Family

/-- A fixed set of displays and the common base witness space. Source lists
    on a pair of blocks comprise all constraints in both directions. -/
structure Assembly (D : Type d) (B : Type b) (W : Type w) where
  displays : List D
  family : D → Family B W
  base : W → Prop
  base_eq : ∀ d ∈ displays, ∀ x ∈ (family d).active, ((family d).row x).base = base
  lists_symm : ∀ d ∈ displays, ∀ x ∈ (family d).active, ∀ y ∈ (family d).active, ∀ a,
    ((family d).row x).rowList y a ↔ ((family d).row y).rowList x a

namespace Assembly
variable {D : Type d} {B : Type b} {W : Type w} (A : Assembly D B W)

abbrev Orders (D : Type d) (B : Type b) := D → List B

def Valid (o : Orders D B) : Prop := ∀ d ∈ A.displays,
  (o d).Nodup ∧ ∀ x, x ∈ o d ↔ x ∈ (A.family d).active

def Realizes (a : W) (o : Orders D B) : Prop := ∀ d ∈ A.displays, ∀ x y, Before (o d) x y → ((A.family d).row x).sign a y = .lt

def Full (a : W) : Prop := A.base a ∧ ∀ d ∈ A.displays, ∀ x ∈ (A.family d).active, ∀ y ∈ (A.family d).active,
  x ≠ y → ((A.family d).row x).rowList y a

/-- The intermediate instance only restores source lists for pairs whose
    orientation agrees with the proposed order. -/
def J (o : Orders D B) (a : W) : Prop := A.base a ∧
  (∀ d ∈ A.displays, ∀ x ∈ (A.family d).active, ∀ y ∈ (A.family d).active,
    x ≠ y → ((A.family d).row x).sign a y ≠ .eq) ∧
  ∀ d ∈ A.displays, ∀ x y, Before (o d) x y → ((A.family d).row x).sign a y = .lt → ((A.family d).row x).rowList y a

/-- Exact placement interface for a base query. -/
def BasePlacement : Prop := ∀ o : Orders D B, A.Valid o → (∃ a, A.base a) → ∃ a, A.base a ∧ A.Realizes a o

/-- Exact placement interface for a strict row query. The centre has its
    listed targets later in the prescribed orders; no other lists are added. -/
def RowPlacement : Prop := ∀ o : Orders D B, A.Valid o → ∀ d ∈ A.displays, ∀ x ∈ (A.family d).active,
  ∀ targets : List B, (∀ y ∈ targets, Before (o d) x y) →
  (∃ a, A.base a ∧ ∀ y ∈ targets, ((A.family d).row x).rowList y a ∧ ((A.family d).row x).sign a y = .lt) →
  ∃ a, A.base a ∧ A.Realizes a o ∧ ∀ y ∈ targets, ((A.family d).row x).rowList y a

def Attains (o : Orders D B) (d : D) (xs : List B) : Prop := ∃ a, A.J o a ∧
  ∀ x y, Before xs x y → ((A.family d).row x).sign a y = .lt

def First (o : Orders D B) (d : D) (x : B) : Prop := ∃ a, A.J o a ∧
  ∀ y ∈ (A.family d).active, y ≠ x → ((A.family d).row x).sign a y = .lt

/-- The first-element rule, used only inside the intermediate instance J. -/
def PrependRule (o : Orders D B) : Prop := ∀ d ∈ A.displays, ∀ x ∈ (A.family d).active,
  ∀ xs : List B, xs ⊆ (A.family d).active → x ∉ xs → A.First o d x → A.Attains o d xs → A.Attains o d (x::xs)

/-- The product rule, also used only inside J. -/
def ProductRule (o : Orders D B) : Prop := (∀ d ∈ A.displays, A.Attains o d (o d)) → ∃ a, A.J o a ∧ A.Realizes a o

theorem J_of_realized (trial placed : Orders D B) (hp : A.Valid placed) {a : W} (ha : A.base a)
    (hr : A.Realizes a placed) (hlist : ∀ d ∈ A.displays, ∀ x y,
      Before (trial d) x y → Before (placed d) x y → ((A.family d).row x).rowList y a)
    (ht : A.Valid trial) : A.J trial a := by
  refine ⟨ha,?_,?_⟩
  · intro d hd x hx y hy hn
    rcases Before.total ((hp d hd).2 x |>.mpr hx) ((hp d hd).2 y |>.mpr hy) hn with h | h
    · rw [hr d hd x y h]; decide
    · rw [(A.family d).reverse_strict (hr d hd y x h)]; decide
  · intro d hd x y h hs
    have ⟨hx,hy⟩ := h.members
    have hne : x ≠ y := by intro he; subst y; exact h.asymmetric (ht d hd).1 h
    rcases Before.total ((hp d hd).2 x |>.mpr ((ht d hd).2 x |>.mp hx))
      ((hp d hd).2 y |>.mpr ((ht d hd).2 y |>.mp hy)) hne with hh | hh
    · exact hlist d hd x y h hh
    · rw [(A.family d).reverse_strict (hr d hd y x hh)] at hs
      contradiction

theorem full_of_J (o : Orders D B) (hv : A.Valid o) {a : W} (hj : A.J o a) (hr : A.Realizes a o) : A.Full a := by
  refine ⟨hj.1,?_⟩
  intro d hd x hx y hy hn
  rcases Before.total ((hv d hd).2 x |>.mpr hx) ((hv d hd).2 y |>.mpr hy) hn with h | h
  · exact hj.2.2 d hd x y h (hr d hd x y h)
  · exact (A.lists_symm d hd y hy x hx a).mp (hj.2.2 d hd y x h (hr d hd y x h))


def reverseOrders (o : Orders D B) : Orders D B := fun d => (o d).reverse

theorem reverse_valid (o : Orders D B) (h : A.Valid o) : A.Valid (reverseOrders o) := by
  intro d hd
  exact ⟨List.nodup_reverse.mpr (h d hd).1,fun x => by simpa [reverseOrders] using (h d hd).2 x⟩

variable [DecidableEq D] [DecidableEq B]

/-- Put one chosen centre first; reverse the remaining trial blocks in
    that display, and reverse all other displays. -/
def firstOrders (o : Orders D B) (d : D) (x : B) : Orders D B := fun e =>
  if e = d then x::(drop x (o e)).reverse else (o e).reverse

theorem first_valid (o : Orders D B) (h : A.Valid o) (d : D) (hd : d ∈ A.displays)
    (x : B) (hx : x ∈ (A.family d).active) : A.Valid (firstOrders o d x) := by
  intro e he
  by_cases hed : e = d
  · subst e
    have hn : (drop x (o d)).Nodup := (h d hd).1.filter _
    refine ⟨?_,?_⟩
    · simp [firstOrders,List.nodup_cons,List.nodup_reverse,mem_drop,hn]
    · intro y
      simp only [firstOrders,↓reduceIte,List.mem_cons,List.mem_reverse,mem_drop]
      by_cases hy : y = x
      · simp [hy,hx]
      · simpa [hy] using (h d hd).2 y
  · simpa [firstOrders,hed,reverseOrders] using A.reverse_valid o h e he

theorem first_before (o : Orders D B) (h : A.Valid o) (d : D) (hd : d ∈ A.displays)
    (x y : B) (hy : y ∈ (A.family d).active) (hne : y ≠ x) : Before (firstOrders o d x d) x y := by
  simp only [firstOrders,↓reduceIte]
  exact .here (List.mem_reverse.mpr ((mem_drop x y (o d)).mpr ⟨((h d hd).2 y).mpr hy,hne⟩))

theorem first_forward (o : Orders D B) (h : A.Valid o) (d e : D) (he : e ∈ A.displays) (x y z : B)
    (htrial : Before (o e) y z) (hplaced : Before (firstOrders o d x e) y z) : e = d ∧ y = x := by
  by_cases hed : e = d
  · subst e
    refine ⟨rfl,?_⟩
    simp only [firstOrders,↓reduceIte] at hplaced
    rcases Before.cons_iff.mp hplaced with ⟨hxy,_⟩ | hback
    · exact hxy
    · exact (htrial.asymmetric (h d he).1 (Before.of_drop (Before.reverse_iff.mp hback))).elim
  · simp only [firstOrders,hed,ite_false] at hplaced
    exact (htrial.asymmetric (h e he).1 (Before.reverse_iff.mp hplaced)).elim

omit [DecidableEq D] [DecidableEq B] in
theorem reverse_has_J (o : Orders D B) (h : A.Valid o) (place : A.BasePlacement) (hne : ∃ a, A.base a) : ∃ a, A.J o a := by
  obtain ⟨a,ha,hr⟩ := place (reverseOrders o) (A.reverse_valid o h) hne
  refine ⟨a,A.J_of_realized o (reverseOrders o) (A.reverse_valid o h) ha hr ?_ h⟩
  intro d hd x y hf hb
  exact (hf.asymmetric (h d hd).1 (Before.reverse_iff.mp hb)).elim

/-- Placing one strict row with the centre first supplies a first-element
    witness of J; it requires no preparatory splice against a second witness. -/
theorem strict_row_first (o : Orders D B) (h : A.Valid o) (place : A.RowPlacement)
    (hs : ∀ d ∈ A.displays, (A.family d).StrictRows (o d)) (d : D) (hd : d ∈ A.displays)
    (x : B) (hx : x ∈ (A.family d).active) : A.First o d x := by
  classical
  let targets := (o d).filter fun y => decide (Before (o d) x y)
  have htarget (y : B) : y ∈ targets ↔ Before (o d) x y := by
    constructor
    · intro hy
      exact of_decide_eq_true (List.mem_filter.mp hy).2
    · intro hy
      exact List.mem_filter.mpr ⟨hy.members.2,decide_eq_true hy⟩
  obtain ⟨a,ha,hr⟩ := (A.family d).strictRows_at (hs d hd) (h d hd).1 x (((h d hd).2 x).mpr hx)
  have hbase : A.base a := by rwa [A.base_eq d hd x hx] at ha
  let placed := firstOrders o d x
  have hv := A.first_valid o h d hd x hx
  have hbefore : ∀ y ∈ targets, Before (placed d) x y := by
    intro y hy
    have hf := (htarget y).mp hy
    have hn : y ≠ x := by intro he; subst y; exact hf.asymmetric (h d hd).1 hf
    exact A.first_before o h d hd x y (((h d hd).2 y).mp hf.members.2) hn
  obtain ⟨z,hz,hreal,hrows⟩ := place placed hv d hd x hx targets hbefore
    ⟨a,hbase,fun y hy => hr y ((htarget y).mp hy)⟩
  refine ⟨z,A.J_of_realized o placed hv hz hreal ?_ h,?_⟩
  · intro e he y t hf hp
    obtain ⟨hed,hy⟩ := A.first_forward o h d e he x y t hf hp
    subst e; subst y
    exact hrows t ((htarget t).mpr hf)
  · intro y hy hn
    exact hreal d hd x y (A.first_before o h d hd x y hy hn)

omit [DecidableEq D] [DecidableEq B] in
theorem prepend_all (o : Orders D B) (rule : A.PrependRule o) (hJ : ∃ a, A.J o a)
    (d : D) (hd : d ∈ A.displays) (xs : List B) (hn : xs.Nodup) (hsub : xs ⊆ (A.family d).active)
    (hf : ∀ x ∈ (A.family d).active, A.First o d x) : A.Attains o d xs := by
  induction xs with
  | nil => obtain ⟨a,ha⟩ := hJ; exact ⟨a,ha,by simp⟩
  | cons x xs ih =>
    obtain ⟨hxn,hn'⟩ := List.nodup_cons.mp hn
    have hx := hsub (List.mem_cons_self (a:=x) (l:=xs))
    have ht : xs ⊆ (A.family d).active := fun _ h => hsub (List.mem_cons_of_mem _ h)
    exact rule d hd x hx xs ht hxn (hf x hx) (ih hn' ht)

/-- Assemble the strict rows by reverse placement, first-element prepending
    inside J, and the product rule. Base feasibility is required even if
    every display is empty. -/
theorem assemble (o : Orders D B) (h : A.Valid o) (hb : ∃ a, A.base a)
    (bp : A.BasePlacement) (rp : A.RowPlacement) (prepend : A.PrependRule o) (product : A.ProductRule o)
    (hs : ∀ d ∈ A.displays, (A.family d).StrictRows (o d)) : ∃ a, A.Full a ∧ A.Realizes a o := by
  have hJ := A.reverse_has_J o h bp hb
  have hd : ∀ d ∈ A.displays, A.Attains o d (o d) := by
    intro d hd
    exact A.prepend_all o prepend hJ d hd (o d) (h d hd).1 (fun x hx => ((h d hd).2 x).mp hx)
      (fun x hx => A.strict_row_first o h rp hs d hd x hx)
  obtain ⟨a,ha,hr⟩ := product hd
  exact ⟨a,A.full_of_J o h ha hr,hr⟩

end Assembly
end NspFormalization.RowSearch
