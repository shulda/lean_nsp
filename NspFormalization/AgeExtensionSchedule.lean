import NspFormalization.Compactness
import Mathlib.Data.Fintype.Sigma

namespace NspFormalization.AgeExtensionSchedule

universe u v w k
variable {S : Type u}

structure Language (S : Type u) where
  Colour : S → S → Type w
  identity : (s : S) → Colour s s
  converse : (s t : S) → Colour s t → Colour t s

structure Model (L : Language.{u,w} S) where
  Point : S → Type v
  colour : (s t : S) → Point s → Point t → L.Colour s t
  identity_iff : ∀ s (x y : Point s), colour s s x y = L.identity s ↔ x = y
  converse : ∀ s t (x : Point s) (y : Point t),
    colour t s y x = L.converse s t (colour s t x y)

variable {L : Language.{u,w} S}

def Model.palette (M : Model.{u,v,w} L) : Palette S M.Point where
  Colour := L.Colour
  colour := M.colour
  identity := L.identity
  identity_iff := M.identity_iff
  converse := L.converse
  colour_converse := M.converse

structure Emb (M N : Model.{u,v,w} L) where
  map : ∀ s, M.Point s → N.Point s
  injective : ∀ s, Function.Injective (map s)
  preserves : ∀ s t x y, N.colour s t (map s x) (map t y) = M.colour s t x y

namespace Emb
variable {M N P Q : Model.{u,v,w} L}

@[ext] theorem ext {f g : Emb M N} (h : ∀ s x, f.map s x = g.map s x) : f = g := by
  cases f; cases g
  congr
  funext s x
  exact h s x

def id (M : Model.{u,v,w} L) : Emb M M := ⟨fun _ x => x, fun _ _ _ h => h, fun _ _ _ _ => rfl⟩

def trans (f : Emb M N) (g : Emb N P) : Emb M P where
  map s x := g.map s (f.map s x)
  injective s := (g.injective s).comp (f.injective s)
  preserves s t x y := (g.preserves s t _ _).trans (f.preserves s t x y)

@[simp] theorem id_map (s : S) (x : M.Point s) : (id M).map s x = x := rfl
@[simp] theorem trans_map (f : Emb M N) (g : Emb N P) (s : S) (x : M.Point s) :
    (f.trans g).map s x = g.map s (f.map s x) := rfl
@[simp] theorem id_trans (f : Emb M N) : (id M).trans f = f := ext (fun _ _ => rfl)
@[simp] theorem trans_id (f : Emb M N) : f.trans (id N) = f := ext (fun _ _ => rfl)
theorem trans_assoc (f : Emb M N) (g : Emb N P) (h : Emb P Q) :
    (f.trans g).trans h = f.trans (g.trans h) := ext (fun _ _ => rfl)

def total (f : Emb M N) : Sigma M.Point → Sigma N.Point := fun x => ⟨x.1, f.map x.1 x.2⟩

theorem total_injective : Function.Injective (total : Emb M N → _) := by
  intro f g h
  apply ext
  intro s x
  have e := congrFun h ⟨s,x⟩
  exact eq_of_heq (Sigma.mk.inj_iff.mp e).2

theorem finite (hM : FiniteFamily M.Point) (hN : FiniteFamily N.Point) : Finite (Emb M N) := by
  classical
  let := hM.to_finite
  let := hN.to_finite
  let := Fintype.ofFinite (Sigma M.Point)
  let := Fintype.ofFinite (Sigma N.Point)
  let : Finite (Sigma M.Point → Sigma N.Point) := Finite.of_fintype _
  exact Finite.of_injective total total_injective

end Emb

structure Iso (M N : Model.{u,v,w} L) where
  emb : Emb M N
  onto : ∀ s, Function.Surjective (emb.map s)

variable {K : Type k}

/-- The index type enumerates representatives of finite diagrams; multiple
    isomorphic representatives are permitted. -/
structure Age (L : Language.{u,w} S) (K : Type k) where
  model : K → Model.{u,v,w} L
  finite : ∀ a, FiniteFamily (model a).Point
  inhabited : Nonempty K
  joint : ∀ a b, ∃ c, Nonempty (Emb (model a) (model c) × Emb (model b) (model c))
  amalgam : ∀ a b c (f : Emb (model a) (model b)) (g : Emb (model a) (model c)),
    ∃ d, ∃ i : Emb (model b) (model d), ∃ j : Emb (model c) (model d), f.trans i = g.trans j

namespace Age
variable (A : Age.{u,v,w,k} L K)

def Hereditary : Prop := ∀ M : Model.{u,v,w} L, FiniteFamily M.Point →
  (∃ a, Nonempty (Emb M (A.model a))) → ∃ a, Nonempty (Iso M (A.model a))

abbrev Request := Σ a : K, Σ b : K, Emb (A.model a) (A.model b)

instance requestCountable [Countable K] : Countable A.Request := by
  let (a b : K) : Finite (Emb (A.model a) (A.model b)) := Emb.finite (A.finite a) (A.finite b)
  infer_instance

instance requestNonempty : Nonempty A.Request := by
  obtain ⟨a⟩ := A.inhabited
  exact ⟨⟨a,a,Emb.id _⟩⟩

abbrev Pending (c : K) := Σ r : A.Request, Emb (A.model r.1) (A.model c)

def fulfilled {c d : K} (i : Emb (A.model c) (A.model d)) (p : A.Pending c) : Prop :=
  ∃ j : Emb (A.model p.1.2.1) (A.model d), p.2.trans i = p.1.2.2.trans j

theorem fulfilled_trans {c d e : K} (i : Emb (A.model c) (A.model d)) (h : Emb (A.model d) (A.model e))
    {p : A.Pending c} (hp : A.fulfilled i p) : A.fulfilled (i.trans h) p := by
  obtain ⟨j,hj⟩ := hp
  exact ⟨j.trans h, by rw [← Emb.trans_assoc, hj, Emb.trans_assoc]⟩

/-- A finite collection of demands over the same base has a common extension,
    using ordinary amalgamation (not disjoint amalgamation). -/
theorem extend_batch (c : K) (ps : List (A.Pending c)) :
    ∃ d, ∃ i : Emb (A.model c) (A.model d), ∀ p ∈ ps, A.fulfilled i p := by
  induction ps with
  | nil => exact ⟨c,Emb.id _,by simp⟩
  | cons p ps ih =>
    obtain ⟨d,i,hi⟩ := ih
    obtain ⟨e,h,j,hj⟩ := A.amalgam p.1.1 d p.1.2.1 (p.2.trans i) p.1.2.2
    refine ⟨e,i.trans h,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with he | hm
    · subst q
      exact ⟨j,by rw [← Emb.trans_assoc, hj]⟩
    · exact A.fulfilled_trans i h (hi q hm)

noncomputable def pendingFor (c : K) (r : A.Request) : List (A.Pending c) := by
  classical
  letI := Emb.finite (A.finite r.1) (A.finite c)
  letI := Fintype.ofFinite (Emb (A.model r.1) (A.model c))
  exact Finset.univ.toList.map (fun f => ⟨r,f⟩)

theorem mem_pendingFor (c : K) (r : A.Request) (f : Emb (A.model r.1) (A.model c)) :
    (⟨r,f⟩ : A.Pending c) ∈ A.pendingFor c r := by
  classical
  unfold pendingFor
  exact List.mem_map.mpr ⟨f,by simp,rfl⟩

end Age

/-- A countable nonempty type can be enumerated with repetitions. -/
theorem exists_enumeration (T : Type k) [Countable T] [Nonempty T] :
    ∃ e : Nat → T, Function.Surjective e := by
  classical
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat T
  let e (n : Nat) : T := if h : ∃ t, f t = n then Classical.choose h else Classical.choice inferInstance
  refine ⟨e,?_⟩
  intro t
  refine ⟨f t,?_⟩
  unfold e
  rw [dite_eq_left ⟨t,rfl⟩]
  exact hf (Classical.choose_spec (show ∃ x, f x = f t from ⟨t,rfl⟩))

namespace Age
variable (A : Age.{u,v,w,k} L K)

structure Schedule where
  objects : Nat → K
  objects_onto : Function.Surjective objects
  requests : Nat → A.Request
  requests_onto : Function.Surjective requests

noncomputable def schedule [Countable K] : A.Schedule := by
  letI := A.inhabited
  let a := Classical.choose (exists_enumeration K)
  let b := Classical.choose (exists_enumeration A.Request)
  exact ⟨a,Classical.choose_spec (exists_enumeration K),b,Classical.choose_spec (exists_enumeration A.Request)⟩

structure Advance (E : A.Schedule) (n : Nat) (c : K) where
  next : K
  link : Emb (A.model c) (A.model next)
  includes : Nonempty (Emb (A.model (E.objects n)) (A.model next))
  serves : ∀ m ≤ n, ∀ f : Emb (A.model (E.requests m).1) (A.model c),
    A.fulfilled link ⟨E.requests m,f⟩

theorem exists_advance (E : A.Schedule) (n : Nat) (c : K) : Nonempty (A.Advance E n c) := by
  let ps := (List.range (n+1)).flatMap (fun m => A.pendingFor c (E.requests m))
  obtain ⟨d,i,hi⟩ := A.extend_batch c ps
  obtain ⟨e,⟨h,j⟩⟩ := A.joint d (E.objects n)
  refine ⟨⟨e,i.trans h,⟨j⟩,?_⟩⟩
  intro m hm f
  apply A.fulfilled_trans i h
  apply hi
  exact List.mem_flatMap.mpr ⟨m,List.mem_range.mpr (by omega),A.mem_pendingFor _ _ _⟩

noncomputable def advance (E : A.Schedule) (n : Nat) (c : K) : A.Advance E n c :=
  Classical.choice (A.exists_advance E n c)

noncomputable def stage (E : A.Schedule) : Nat → K
  | 0 => E.objects 0
  | n+1 => (A.advance E n (stage E n)).next

noncomputable def step (E : A.Schedule) (n : Nat) :
    Emb (A.model (A.stage E n)) (A.model (A.stage E (n+1))) :=
  (A.advance E n (A.stage E n)).link

noncomputable def along (E : A.Schedule) {i j : Nat} (h : i ≤ j) :
    Emb (A.model (A.stage E i)) (A.model (A.stage E j)) :=
  Nat.leRecOn h (fun {k} f => f.trans (A.step E k)) (Emb.id _)

@[simp] theorem along_refl (E : A.Schedule) (i : Nat) : A.along E (Nat.le_refl i) = Emb.id _ := by
  exact Nat.leRecOn_self _

theorem along_succ (E : A.Schedule) {i j : Nat} (h : i ≤ j) :
    A.along E (Nat.le.step h) = (A.along E h).trans (A.step E j) := by
  unfold along
  rw [Nat.leRecOn_succ h]

theorem along_trans (E : A.Schedule) {i j k : Nat} (h : i ≤ j) (g : j ≤ k) :
    (A.along E h).trans (A.along E g) = A.along E (Nat.le_trans h g) := by
  induction k, g using Nat.le_induction with
  | base => simp
  | succ k g ih =>
    rw [A.along_succ E g,← Emb.trans_assoc,ih,← A.along_succ E (Nat.le_trans h g)]

/-- Every embedding into an earlier stage is eventually extended along any
    requested embedding of finite diagrams. -/
theorem eventual_extension (E : A.Schedule) {a b : K} (g : Emb (A.model a) (A.model b))
    (i : Nat) (f : Emb (A.model a) (A.model (A.stage E i))) :
    ∃ j, ∃ h : i ≤ j, ∃ e : Emb (A.model b) (A.model (A.stage E j)),
      f.trans (A.along E h) = g.trans e := by
  obtain ⟨m,hm⟩ := E.requests_onto (⟨a,b,g⟩ : A.Request)
  let n := max i m
  have hin : i ≤ n := Nat.le_max_left _ _
  have hmn : m ≤ n := Nat.le_max_right _ _
  have hs := (A.advance E n (A.stage E n)).serves m hmn
  rw [hm] at hs
  obtain ⟨e,he⟩ := hs (f.trans (A.along E hin))
  refine ⟨n+1,Nat.le.step hin,e,?_⟩
  rw [A.along_succ E hin,← Emb.trans_assoc]
  exact he

theorem eventual_inclusion (E : A.Schedule) (a : K) :
    ∃ i, Nonempty (Emb (A.model a) (A.model (A.stage E i))) := by
  obtain ⟨n,hn⟩ := E.objects_onto a
  exact ⟨n+1,hn ▸ (A.advance E n (A.stage E n)).includes⟩


variable (E : A.Schedule)

abbrev Rep (s : S) := Σ n : Nat, (A.model (A.stage E n)).Point s

noncomputable def atStage {s : S} (p : A.Rep E s) {n : Nat} (h : p.1 ≤ n) :
    (A.model (A.stage E n)).Point s := (A.along E h).map s p.2

theorem atStage_trans {s : S} (p : A.Rep E s) {n m : Nat} (h : p.1 ≤ n) (g : n ≤ m) :
    (A.along E g).map s (A.atStage E p h) = A.atStage E p (Nat.le_trans h g) :=
  congrArg (fun f => f.map s p.2) (A.along_trans E h g)

@[simp] theorem atStage_self {s : S} (p : A.Rep E s) : A.atStage E p (Nat.le_refl p.1) = p.2 := by
  simp [atStage]

def Equivalent {s : S} (p q : A.Rep E s) : Prop :=
  ∃ n, ∃ hp : p.1 ≤ n, ∃ hq : q.1 ≤ n, A.atStage E p hp = A.atStage E q hq

theorem equivalent_at {s : S} {p q : A.Rep E s} (h : A.Equivalent E p q)
    {n : Nat} (hp : p.1 ≤ n) (hq : q.1 ≤ n) : A.atStage E p hp = A.atStage E q hq := by
  obtain ⟨m,hm,hm',he⟩ := h
  let k := max m n
  have hmk : m ≤ k := Nat.le_max_left _ _
  have hnk : n ≤ k := Nat.le_max_right _ _
  have h1 := congrArg ((A.along E hmk).map s) he
  rw [A.atStage_trans E p hm hmk,A.atStage_trans E q hm' hmk] at h1
  apply (A.along E hnk).injective s
  rw [A.atStage_trans E p hp hnk,A.atStage_trans E q hq hnk]
  exact h1

theorem equivalent_iff_at {s : S} {p q : A.Rep E s} {n : Nat} (hp : p.1 ≤ n) (hq : q.1 ≤ n) :
    A.Equivalent E p q ↔ A.atStage E p hp = A.atStage E q hq :=
  ⟨fun h => A.equivalent_at E h hp hq,fun h => ⟨n,hp,hq,h⟩⟩

def repSetoid (s : S) : Setoid (A.Rep E s) where
  r := A.Equivalent E
  iseqv := by
    constructor
    · intro p
      exact ⟨p.1,Nat.le_refl _,Nat.le_refl _,rfl⟩
    · rintro p q ⟨n,hp,hq,h⟩
      exact ⟨n,hq,hp,h.symm⟩
    · intro p q r hpq hqr
      let n := max p.1 (max q.1 r.1)
      have hp : p.1 ≤ n := by omega
      have hq : q.1 ≤ n := by omega
      have hr : r.1 ≤ n := by omega
      exact ⟨n,hp,hr,(A.equivalent_at E hpq hp hq).trans (A.equivalent_at E hqr hq hr)⟩

abbrev LimitPoint (s : S) := Quotient (A.repSetoid E s)

def ofRep {s : S} (p : A.Rep E s) : A.LimitPoint E s := Quotient.mk _ p

theorem mk_eq_iff {s : S} {p q : A.Rep E s} :
    A.ofRep E p = A.ofRep E q ↔ A.Equivalent E p q := ⟨Quotient.exact, fun h => @Quotient.sound _ (A.repSetoid E s) p q h⟩

noncomputable def rawColour {s t : S} (p : A.Rep E s) (q : A.Rep E t) : L.Colour s t :=
  (A.model (A.stage E (max p.1 q.1))).colour s t
    (A.atStage E p (Nat.le_max_left _ _)) (A.atStage E q (Nat.le_max_right _ _))

theorem rawColour_at {s t : S} (p : A.Rep E s) (q : A.Rep E t) {n : Nat}
    (hp : p.1 ≤ n) (hq : q.1 ≤ n) :
    A.rawColour E p q = (A.model (A.stage E n)).colour s t (A.atStage E p hp) (A.atStage E q hq) := by
  let k := max p.1 q.1
  have hkn : k ≤ n := Nat.max_le.mpr ⟨hp,hq⟩
  have h := (A.along E hkn).preserves s t (A.atStage E p (Nat.le_max_left _ _))
    (A.atStage E q (Nat.le_max_right _ _))
  rw [A.atStage_trans E p (Nat.le_max_left _ _) hkn,A.atStage_trans E q (Nat.le_max_right _ _) hkn] at h
  exact h.symm

theorem rawColour_congr {s t : S} {p p' : A.Rep E s} {q q' : A.Rep E t}
    (hp : A.Equivalent E p p') (hq : A.Equivalent E q q') : A.rawColour E p q = A.rawColour E p' q' := by
  let n := max (max p.1 p'.1) (max q.1 q'.1)
  have hp1 : p.1 ≤ n := by omega
  have hp2 : p'.1 ≤ n := by omega
  have hq1 : q.1 ≤ n := by omega
  have hq2 : q'.1 ≤ n := by omega
  rw [A.rawColour_at E p q hp1 hq1,A.rawColour_at E p' q' hp2 hq2,
    A.equivalent_at E hp hp1 hp2,A.equivalent_at E hq hq1 hq2]

noncomputable def limitColour (s t : S) (x : A.LimitPoint E s) (y : A.LimitPoint E t) : L.Colour s t :=
  Quotient.liftOn₂ x y (fun p q => A.rawColour E p q) (fun _ _ _ _ h g => A.rawColour_congr E h g)

@[simp] theorem limitColour_mk {s t : S} (p : A.Rep E s) (q : A.Rep E t) :
    A.limitColour E s t (A.ofRep E p) (A.ofRep E q) = A.rawColour E p q := rfl

/-- The direct limit of the chain, with the original typed colour language.
    No condition about triangle completeness is used. -/
noncomputable def limit : Model.{u,v,w} L where
  Point := A.LimitPoint E
  colour := A.limitColour E
  identity_iff := by
    intro s x y
    induction x, y using Quotient.inductionOn₂ with
    | _ p q =>
      change A.rawColour E p q = L.identity s ↔ A.ofRep E p = A.ofRep E q
      rw [A.rawColour_at E p q (Nat.le_max_left _ _) (Nat.le_max_right _ _),
        (A.model _).identity_iff,A.mk_eq_iff E,
        A.equivalent_iff_at E (Nat.le_max_left _ _) (Nat.le_max_right _ _)]
  converse := by
    intro s t x y
    induction x, y using Quotient.inductionOn₂ with
    | _ p q =>
      change A.rawColour E q p = L.converse s t (A.rawColour E p q)
      rw [A.rawColour_at E p q (Nat.le_max_left _ _) (Nat.le_max_right _ _),
        A.rawColour_at E q p (Nat.le_max_right _ _) (Nat.le_max_left _ _)]
      exact (A.model _).converse _ _ _ _

noncomputable def stageEmb (n : Nat) : Emb (A.model (A.stage E n)) (A.limit E) where
  map s x := A.ofRep E ⟨n,x⟩
  injective := by
    intro s x y h
    have he := (A.mk_eq_iff E).mp h
    exact (by simpa using A.equivalent_at E he (Nat.le_refl n) (Nat.le_refl n))
  preserves := by
    intro s t x y
    change A.rawColour E (⟨n,x⟩ : A.Rep E s) (⟨n,y⟩ : A.Rep E t) = _
    rw [A.rawColour_at E _ _ (Nat.le_refl n) (Nat.le_refl n)]
    simp

@[simp] theorem stageEmb_map (n : Nat) (s : S) (x : (A.model (A.stage E n)).Point s) :
    (A.stageEmb E n).map s x = A.ofRep E ⟨n,x⟩ := rfl

theorem stageEmb_coherent {n m : Nat} (h : n ≤ m) :
    (A.along E h).trans (A.stageEmb E m) = A.stageEmb E n := by
  apply Emb.ext
  intro s x
  apply (A.mk_eq_iff E).mpr
  refine ⟨m,Nat.le_refl m,h,?_⟩
  simp [atStage]

theorem mk_surjective (s : S) : Function.Surjective (A.ofRep E (s := s)) := Quotient.mk_surjective

theorem countable_limit : Countable (Sigma (A.limit E).Point) := by
  let (n : Nat) : Finite (Sigma (A.model (A.stage E n)).Point) := (A.finite (A.stage E n)).to_finite
  let f : (Σ n : Nat, Sigma (A.model (A.stage E n)).Point) → Sigma (A.limit E).Point :=
    fun p => ⟨p.2.1,A.ofRep E ⟨p.1,p.2.2⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨s,x⟩
    obtain ⟨⟨n,y⟩,hy⟩ := A.mk_surjective E s x
    exact ⟨⟨n,⟨s,y⟩⟩,by simp [f,hy]⟩
  exact hf.countable

end Age

private theorem list_bound {T : Type*} (xs : List T) (f : T → Nat) : ∃ n : Nat, ∀ x ∈ xs, f x ≤ n := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons a xs ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨max (f a) n,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · subst x
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (hn x h) (Nat.le_max_right _ _)

namespace Age
variable (A : Age.{u,v,w,k} L K) (E : A.Schedule)

/-- An embedding from a finite model into the direct limit factors through a
    single stage. Finiteness is on all the sorted points together. -/
theorem factor_finite {M : Model.{u,v,w} L} (hM : FiniteFamily M.Point) (f : Emb M (A.limit E)) :
    ∃ n, ∃ g : Emb M (A.model (A.stage E n)), g.trans (A.stageEmb E n) = f := by
  classical
  let rep (s : S) (x : M.Point s) : A.Rep E s := Classical.choose (A.mk_surjective E s (f.map s x))
  have hrep (s : S) (x : M.Point s) : A.ofRep E (rep s x) = f.map s x :=
    Classical.choose_spec (A.mk_surjective E s (f.map s x))
  obtain ⟨xs,hxs⟩ := hM
  obtain ⟨n,hn⟩ := list_bound xs (fun x => (rep x.1 x.2).1)
  have hle (s : S) (x : M.Point s) : (rep s x).1 ≤ n := hn ⟨s,x⟩ (hxs ⟨s,x⟩)
  let g (s : S) (x : M.Point s) : (A.model (A.stage E n)).Point s := A.atStage E (rep s x) (hle s x)
  have hg (s : S) (x : M.Point s) : (A.stageEmb E n).map s (g s x) = f.map s x := by
    rw [← hrep s x]
    apply (A.mk_eq_iff E).mpr
    exact ⟨n,Nat.le_refl n,hle s x,by simp [g]⟩
  let e : Emb M (A.model (A.stage E n)) := {
    map := g
    injective := by
      intro s x y h
      apply f.injective s
      rw [← hg s x,← hg s y,h]
    preserves := by
      intro s t x y
      rw [← (A.stageEmb E n).preserves s t (g s x) (g t y),hg s x,hg t y,f.preserves]
  }
  exact ⟨n,e,Emb.ext hg⟩

theorem embeds_limit (a : K) : Nonempty (Emb (A.model a) (A.limit E)) := by
  obtain ⟨i,⟨f⟩⟩ := A.eventual_inclusion E a
  exact ⟨f.trans (A.stageEmb E i)⟩

/-- The limit has exactly the given age (under hereditary closure up to iso). -/
theorem age_exact (hher : A.Hereditary) (M : Model.{u,v,w} L) (hM : FiniteFamily M.Point) :
    Nonempty (Emb M (A.limit E)) ↔ ∃ a, Nonempty (Iso M (A.model a)) := by
  constructor
  · rintro ⟨f⟩
    obtain ⟨i,g,_⟩ := A.factor_finite E hM f
    exact hher M hM ⟨A.stage E i,⟨g⟩⟩
  · rintro ⟨a,⟨g⟩⟩
    obtain ⟨f⟩ := A.embeds_limit E a
    exact ⟨g.emb.trans f⟩

/-- The finite extension property for the enumerated representatives. -/
theorem extension {a b : K} (g : Emb (A.model a) (A.model b)) (f : Emb (A.model a) (A.limit E)) :
    ∃ e : Emb (A.model b) (A.limit E), f = g.trans e := by
  obtain ⟨i,h,he⟩ := A.factor_finite E (A.finite a) f
  obtain ⟨j,hij,q,hq⟩ := A.eventual_extension E g i h
  refine ⟨q.trans (A.stageEmb E j),?_⟩
  rw [← he,← Emb.trans_assoc,← hq,Emb.trans_assoc,A.stageEmb_coherent E hij]

end Age

namespace Iso
variable {M N : Model.{u,v,w} L}

noncomputable def backMap (e : Iso M N) (s : S) (y : N.Point s) : M.Point s :=
  Classical.choose (e.onto s y)

@[simp] theorem forward_back (e : Iso M N) (s : S) (y : N.Point s) :
    e.emb.map s (e.backMap s y) = y := Classical.choose_spec (e.onto s y)

@[simp] theorem back_forward (e : Iso M N) (s : S) (x : M.Point s) :
    e.backMap s (e.emb.map s x) = x := e.emb.injective s (e.forward_back s _)

noncomputable def inverse (e : Iso M N) : Emb N M where
  map := e.backMap
  injective := by
    intro s x y h
    rw [← e.forward_back s x,← e.forward_back s y,h]
  preserves := by
    intro s t x y
    rw [← e.emb.preserves s t (e.backMap s x) (e.backMap t y),e.forward_back,e.forward_back]

@[simp] theorem inverse_forward (e : Iso M N) (s : S) (x : M.Point s) :
    e.inverse.map s (e.emb.map s x) = x := e.back_forward s x

@[simp] theorem forward_inverse (e : Iso M N) (s : S) (y : N.Point s) :
    e.emb.map s (e.inverse.map s y) = y := e.forward_back s y

noncomputable def symm (e : Iso M N) : Iso N M := ⟨e.inverse,fun s x => ⟨e.emb.map s x,e.inverse_forward s x⟩⟩

end Iso

namespace Model

/-- The extension property is quantified over the actual finite age, not just
    over a distinguished presentation of its representatives. -/
def FiniteExtension (M : Model.{u,v,w} L) : Prop :=
  ∀ (U V : Model.{u,v,w} L), FiniteFamily U.Point → FiniteFamily V.Point →
    Nonempty (Emb V M) → ∀ (f : Emb U M) (g : Emb U V), ∃ e : Emb V M, f = g.trans e

/-- A sorted finite or infinite induced substructure given by an injection. -/
def induced (M : Model.{u,v,w} L) (Y : S → Type v) (f : ∀ s, Y s → M.Point s)
    (hf : ∀ s, Function.Injective (f s)) : Model.{u,v,w} L where
  Point := Y
  colour s t x y := M.colour s t (f s x) (f t y)
  identity_iff s x y := (M.identity_iff s (f s x) (f s y)).trans ⟨fun h => hf s h,congrArg (f s)⟩
  converse s t x y := M.converse s t (f s x) (f t y)

def inducedEmb (M : Model.{u,v,w} L) (Y : S → Type v) (f : ∀ s, Y s → M.Point s)
    (hf : ∀ s, Function.Injective (f s)) : Emb (M.induced Y f hf) M := ⟨f,hf,fun _ _ _ _ => rfl⟩

end Model

def Language.ofPalette {X : S → Type v} (P : Palette.{u,v,w} S X) : Language.{u,w} S :=
  ⟨P.Colour,P.identity,P.converse⟩

def Model.ofPalette {X : S → Type v} (P : Palette.{u,v,w} S X) : Model.{u,v,w} (Language.ofPalette P) :=
  ⟨X,P.colour,P.identity_iff,P.colour_converse⟩

namespace Age
variable (A : Age.{u,v,w,k} L K) (E : A.Schedule)

theorem finite_extension (hher : A.Hereditary) : (A.limit E).FiniteExtension := by
  intro U V hU hV hVemb f g
  obtain ⟨a,⟨i⟩⟩ := (A.age_exact E hher U hU).mp ⟨f⟩
  obtain ⟨b,⟨j⟩⟩ := (A.age_exact E hher V hV).mp hVemb
  obtain ⟨q,hq⟩ := A.extension E (i.inverse.trans (g.trans j.emb)) (i.inverse.trans f)
  refine ⟨j.emb.trans q,Emb.ext ?_⟩
  intro s x
  have h := congrArg (fun e => e.map s (i.emb.map s x)) hq
  simpa only [Emb.trans_map,Iso.inverse_forward] using h

/-- Construction of a countable actual model of the specified age, with its
    full finite extension property. Homogeneity is a separate back-and-forth. -/
theorem exists_limit [Countable K] (hher : A.Hereditary) :
    ∃ M : Model.{u,v,w} L, Countable (Sigma M.Point) ∧ M.FiniteExtension ∧
      ∀ B : Model.{u,v,w} L, FiniteFamily B.Point →
        (Nonempty (Emb B M) ↔ ∃ a, Nonempty (Iso B (A.model a))) := by
  let E := A.schedule
  exact ⟨A.limit E,A.countable_limit E,A.finite_extension E hher,A.age_exact E hher⟩

end Age
end NspFormalization.AgeExtensionSchedule
