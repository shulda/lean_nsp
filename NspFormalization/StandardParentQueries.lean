import NspFormalization.StandardIndexedCertificate
import NspFormalization.ParentRelaxation

namespace NspFormalization.StandardParentQueries

open Cslib.Logic.PL Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open ComputableInPolyTime StandardIndexEncoding

universe v p
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

/-- The first coordinate of the annotation list is a provisional block name,
    not an order index. All remaining coordinates are protected annotations.
    Input and background lists are kept separately. -/
abbrev Packet (A : Palette.{0,v,0} S X) := Input A × Input A

def block (a : Name) : Nat := a.2.headD 0

def strip (a : Name) : Name := (a.1,a.2.tail)

def stripTag (a : Tag S) : Tag S := (a.1,strip a.2)

def stripC (c : InConstraint A) : InConstraint A := c.relabel strip

def occurrences (I : Packet A) : List (Tag S) := tags (I.1 ++ I.2)

/-- Fixed finite readout of parent equality, with no equality requirement on
    inactive sorts. -/
noncomputable def eqMask {P : Type p} (R : ParentSearch.Scope A P)
    (s t : S) (z : A.Colour s t) : Bool := by
  classical
  exact if hs : R.active s = true then
    if ht : R.active t = true then decide (R.equalList s t hs ht z) else false
  else false

theorem eqMask_iff {P : Type p} (R : ParentSearch.Scope A P)
    (s t : S) (hs : R.active s = true) (ht : R.active t = true) (x : X s) (y : X t) :
    eqMask R s t (A.colour s t x y) = true ↔ R.value s hs x = R.value t ht y := by
  simpa [eqMask,hs,ht] using (R.reads s t hs ht x y).symm

variable {P : Type p} (R : ParentSearch.Scope A P)

noncomputable def relaxRel (r : StandardNetwork.Rel A) : StandardNetwork.Rel A :=
  match r with
  | .inl s => .inl s
  | .inr ⟨s,t,L⟩ => .inr ⟨s,t,fun z => L z || eqMask R s t z⟩

noncomputable def chooseRel (b : Bool) (r : StandardNetwork.Rel A) : StandardNetwork.Rel A :=
  if b then relaxRel R r else r

noncomputable def relaxC (c : InConstraint A) : InConstraint A :=
  ⟨chooseRel R (!(decide (block (c.scope.headD (0,[])) = block (c.scope.tail.headD (0,[]))))) c.rel,
    c.scope.map strip⟩

noncomputable def eqRel (same : Bool) (s t : S) : StandardNetwork.Rel A :=
  .inr ⟨s,t,fun z => if same then eqMask R s t z else !(eqMask R s t z)⟩

noncomputable def testC (same : Bool) (a b : Tag S) : InConstraint A :=
  ⟨eqRel R same a.1 b.1,[strip a.2,strip b.2]⟩

def imposed (a b : Tag S) : Bool := R.active a.1 && R.active b.1 && decide (block a.2 = block b.2)

noncomputable def pairQuery (a b : Tag S) : List (InConstraint A) :=
  if imposed R a b then [testC R true a b] else []

noncomputable def equalities (I : Packet A) : Input A :=
  (occurrences I).flatMap fun a => (occurrences I).flatMap fun b => pairQuery R a b

noncomputable def original (I : Packet A) : Input A := (I.1 ++ I.2).map stripC

noncomputable def relaxed (I : Packet A) : Input A :=
  I.1.map (relaxC R) ++ I.2.map stripC ++ equalities R I

noncomputable def separated (I : Packet A) (a b : Tag S) : Input A :=
  testC R false a b :: relaxed R I

/-- Keep the arity and sort slots unchanged, including on malformed syntax. -/
theorem chooseRel_arity (b : Bool) (r : StandardNetwork.Rel A) :
    StandardNetwork.arity A (chooseRel R b r) = StandardNetwork.arity A r := by
  cases b <;> cases r <;> rfl

theorem chooseRel_slots (b : Bool) (r : StandardNetwork.Rel A) :
    StandardCertificateTime.slots (chooseRel R b r) = StandardCertificateTime.slots r := by
  cases b <;> cases r <;> rfl

@[simp] theorem stripC_tags (c : InConstraint A) : tagsC (stripC c) = (tagsC c).map stripTag := by
  rcases c with ⟨r,l⟩
  cases l with
  | nil => simp [stripC,Constraint.relabel,tagsC,stripTag,strip]
  | cons a rest =>
    cases rest <;> simp [stripC,Constraint.relabel,tagsC,stripTag,strip]

@[simp] theorem relaxC_tags (c : InConstraint A) : tagsC (relaxC R c) = (tagsC c).map stripTag := by
  rcases c with ⟨r,l⟩
  cases l with
  | nil => simp [relaxC,tagsC,chooseRel_slots,stripTag,strip]
  | cons a rest =>
    cases rest <;> simp [relaxC,tagsC,chooseRel_slots,stripTag,strip]

@[simp] theorem testC_tags (b : Bool) (a c : Tag S) :
    tagsC (testC R b a c) = [stripTag a,stripTag c] := by
  rfl

section Correctness

theorem tags_append (F G : Input A) : tags (F ++ G) = tags F ++ tags G := by
  simp [tags,List.flatMap_append]

theorem tags_stripMap (F : Input A) : tags (F.map stripC) = (tags F).map stripTag := by
  simp [tags,List.flatMap_map,List.map_flatMap]

theorem tags_relaxMap (F : Input A) : tags (F.map (relaxC R)) = (tags F).map stripTag := by
  simp [tags,List.flatMap_map,List.map_flatMap]

theorem tags_original (I : Packet A) : tags (original I) = (occurrences I).map stripTag :=
  tags_stripMap _

theorem equalities_mem (I : Packet A) (c : InConstraint A) : c ∈ equalities R I ↔
    ∃ a ∈ occurrences I, ∃ b ∈ occurrences I, imposed R a b = true ∧ c = testC R true a b := by
  simp only [equalities,List.mem_flatMap]
  constructor
  · rintro ⟨a,ha,b,hb,hc⟩
    by_cases h : imposed R a b = true
    · exact ⟨a,ha,b,hb,h,by simpa [pairQuery,h] using hc⟩
    · simp [pairQuery,h] at hc
  · rintro ⟨a,ha,b,hb,h,rfl⟩
    exact ⟨a,ha,b,hb,by simp [pairQuery,h]⟩

theorem tags_equalities_subset (I : Packet A) (p : Tag S) (hp : p ∈ tags (equalities R I)) :
    p ∈ (occurrences I).map stripTag := by
  obtain ⟨c,hc,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨a,ha,b,hb,_,rfl⟩ := (equalities_mem R I c).mp hc
  rw [testC_tags] at hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl
  · exact List.mem_map.mpr ⟨a,ha,rfl⟩
  · exact List.mem_map.mpr ⟨b,hb,rfl⟩

theorem tags_relaxed (I : Packet A) :
    tags (relaxed R I) = (occurrences I).map stripTag ++ tags (equalities R I) := by
  simp only [relaxed,tags_append,tags_relaxMap,tags_stripMap,occurrences,List.map_append]

theorem mem_tags_relaxed (I : Packet A) (p : Tag S) :
    p ∈ tags (relaxed R I) ↔ p ∈ tags (original I) := by
  rw [tags_relaxed,tags_original,List.mem_append]
  exact ⟨fun h => h.elim id (tags_equalities_subset R I p),Or.inl⟩

theorem mem_tags_separated (I : Packet A) (a b p : Tag S)
    (ha : a ∈ occurrences I) (hb : b ∈ occurrences I) :
    p ∈ tags (separated R I a b) ↔ p ∈ tags (original I) := by
  change p ∈ tagsC (testC R false a b) ++ tags (relaxed R I) ↔ _
  rw [testC_tags,List.mem_append,mem_tags_relaxed,tags_original]
  simp only [List.mem_cons,List.mem_nil_iff,or_false]
  constructor
  · rintro ((rfl | rfl) | h)
    · exact List.mem_map.mpr ⟨a,ha,rfl⟩
    · exact List.mem_map.mpr ⟨b,hb,rfl⟩
    · exact h
  · exact Or.inr

theorem stripC_arity (c : InConstraint A) :
    (stripC c).scope.length = StandardNetwork.arity A (stripC c).rel ↔
      c.scope.length = StandardNetwork.arity A c.rel := by
  simp [stripC,Constraint.relabel]

theorem relaxC_arity (c : InConstraint A) :
    (relaxC R c).scope.length = StandardNetwork.arity A (relaxC R c).rel ↔
      c.scope.length = StandardNetwork.arity A c.rel := by
  simp [relaxC,chooseRel_arity]

theorem original_wf (I : Packet A) (h : (I.1 ++ I.2).WellFormed (StandardNetwork.arity A)) :
    (original I).WellFormed (StandardNetwork.arity A) := by
  intro c hc
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
  exact (stripC_arity e).mpr (h e he)

theorem relaxed_wf (I : Packet A) (h : (I.1 ++ I.2).WellFormed (StandardNetwork.arity A)) :
    (relaxed R I).WellFormed (StandardNetwork.arity A) := by
  intro c hc
  simp only [relaxed,List.mem_append,List.mem_map] at hc
  rcases hc with ((⟨e,he,rfl⟩ | ⟨e,he,rfl⟩) | he)
  · exact (relaxC_arity R e).mpr (h e (List.mem_append_left _ he))
  · exact (stripC_arity e).mpr (h e (List.mem_append_right _ he))
  · obtain ⟨a,_,b,_,_,rfl⟩ := (equalities_mem R I c).mp he
    rfl

theorem separated_wf (I : Packet A) (a b : Tag S)
    (h : (I.1 ++ I.2).WellFormed (StandardNetwork.arity A)) :
    (separated R I a b).WellFormed (StandardNetwork.arity A) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · rfl
  · exact relaxed_wf R I h c hc

theorem valid_of_tags [DecidableEq S] (d : Nat) (I : Packet A) (F : Input A)
    (h : valid (d+1) (I.1 ++ I.2) = true)
    (hw : F.WellFormed (StandardNetwork.arity A))
    (ht : ∀ p, p ∈ tags F → p ∈ (occurrences I).map stripTag) : valid d F = true := by
  obtain ⟨_,hl,hc⟩ := (valid_iff (d+1) (I.1 ++ I.2)).mp h
  apply (valid_iff d F).mpr
  refine ⟨hw,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (ht p hp)
    change q.2.2.tail.length = d
    rw [List.length_tail,hl q hq]
    omega
  · intro p hp q hq he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (ht p hp)
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (ht q hq)
    exact congrArg stripTag (hc a ha b hb he)

theorem original_valid [DecidableEq S] (d : Nat) (I : Packet A)
    (h : valid (d+1) (I.1 ++ I.2) = true) : valid d (original I) = true :=
  valid_of_tags d I _ h (original_wf I ((valid_iff _ _).mp h).1)
    (fun _p hp => tags_original I ▸ hp)

theorem relaxed_valid [DecidableEq S] (d : Nat) (I : Packet A)
    (h : valid (d+1) (I.1 ++ I.2) = true) : valid d (relaxed R I) = true :=
  valid_of_tags d I _ h (relaxed_wf R I ((valid_iff _ _).mp h).1)
    (fun p hp => tags_original I ▸ (mem_tags_relaxed R I p).mp hp)

theorem separated_valid [DecidableEq S] (d : Nat) (I : Packet A) (a b : Tag S)
    (ha : a ∈ occurrences I) (hb : b ∈ occurrences I)
    (h : valid (d+1) (I.1 ++ I.2) = true) : valid d (separated R I a b) = true :=
  valid_of_tags d I _ h (separated_wf R I a b ((valid_iff _ _).mp h).1)
    (fun p hp => tags_original I ▸ (mem_tags_separated R I a b p ha hb).mp hp)

/-- A sorted assignment indexed by the protected names. This representation
    is used only for the semantic proof of the native query compiler. -/
abbrev Values (X : S → Type v) := (s : S) → Name → X s

def Holds (g : Values X) (c : InConstraint A) : Prop :=
  match c.rel,c.scope with
  | .inl _,[_] => True
  | .inr ⟨s,t,L⟩,[a,b] => L (A.colour s t (g s a) (g t b)) = true
  | _,_ => False

def All (g : Values X) (F : Input A) : Prop := ∀ c ∈ F, Holds g c

def Annotated {d : Nat} (M : StandardIndexedCertificate.Mask A d) (g : Values X) (F : Input A) : Prop :=
  ∀ a ∈ tags F, ∀ b ∈ tags F,
    M a.1 b.1 (compareIndices d a.2.2 b.2.2) (A.colour a.1 b.1 (g a.1 a.2) (g b.1 b.2))

theorem fineSat_iff [∀ s, Nonempty (X s)] {d : Nat} (M : StandardIndexedCertificate.Mask A d)
    (F : Input A) (hw : F.WellFormed (StandardNetwork.arity A)) :
    StandardIndexedCertificate.FineSat M F ↔ ∃ g : Values X, Annotated M g F ∧ All g F := by
  classical
  constructor
  · rintro ⟨w,hm,hl⟩
    let g : Values X := fun s a => if h : (s,a) ∈ tags F then
      w s (StandardIndexedCertificate.varOf F s a h) else Classical.choice inferInstance
    have hg (s : S) (a : Name) (h : (s,a) ∈ tags F) :
        g s a = w s (StandardIndexedCertificate.varOf F s a h) := by simp [g,h]
    refine ⟨g,?_,?_⟩
    · rintro ⟨s,a⟩ ha ⟨t,b⟩ hb
      change M s t (compareIndices d a.2 b.2) (A.colour s t (g s a) (g t b))
      rw [hg s a ha,hg t b hb]
      exact hm s t (StandardIndexedCertificate.varOf F s a ha) (StandardIndexedCertificate.varOf F t b hb)
    · intro c hc
      have h := hw c hc
      rcases c with ⟨r,l⟩
      cases r with
      | inl s =>
        cases l with
        | nil => simp [StandardNetwork.arity] at h
        | cons a rest => cases rest <;> simp_all [Holds,StandardNetwork.arity]
      | inr r =>
        rcases r with ⟨s,t,L⟩
        cases l with
        | nil => simp [StandardNetwork.arity] at h
        | cons a rest =>
          cases rest with
          | nil => simp [StandardNetwork.arity] at h
          | cons b rest =>
            cases rest with
            | cons c rest => simp [StandardNetwork.arity] at h
            | nil =>
              change L (A.colour s t (g s a) (g t b)) = true
              rw [hg s a (StandardIndexedCertificate.left_mem hc),hg t b (StandardIndexedCertificate.right_mem hc)]
              exact hl s t L a b hc
  · rintro ⟨g,hm,hl⟩
    refine ⟨fun s a => g s a.down.val,?_,?_⟩
    · intro s t a b
      exact hm (s,a.down.val) a.down.property (t,b.down.val) b.down.property
    · intro s t L a b h
      exact hl _ h

theorem annotated_relaxed {d : Nat} (M : StandardIndexedCertificate.Mask A d) (g : Values X) (I : Packet A) :
    Annotated M g (relaxed R I) ↔ Annotated M g (original I) := by
  simp only [Annotated,mem_tags_relaxed]

theorem annotated_separated {d : Nat} (M : StandardIndexedCertificate.Mask A d) (g : Values X)
    (I : Packet A) (a b : Tag S) (ha : a ∈ occurrences I) (hb : b ∈ occurrences I) :
    Annotated M g (separated R I a b) ↔ Annotated M g (original I) := by
  simp only [Annotated,mem_tags_separated R I a b _ ha hb]

variable (g : Values X)

def Respects (I : Packet A) : Prop :=
  ∀ a ∈ occurrences I, ∀ b ∈ occurrences I, (ha : R.active a.1 = true) → (hb : R.active b.1 = true) →
    block a.2 = block b.2 → R.value a.1 ha (g a.1 (strip a.2)) = R.value b.1 hb (g b.1 (strip b.2))

def Exact (I : Packet A) : Prop :=
  ∀ a ∈ occurrences I, ∀ b ∈ occurrences I, (ha : R.active a.1 = true) → (hb : R.active b.1 = true) →
    (block a.2 = block b.2 ↔ R.value a.1 ha (g a.1 (strip a.2)) = R.value b.1 hb (g b.1 (strip b.2)))

theorem testC_true (a b : Tag S) (ha : R.active a.1 = true) (hb : R.active b.1 = true) :
    Holds g (testC R true a b) ↔ R.value a.1 ha (g a.1 (strip a.2)) = R.value b.1 hb (g b.1 (strip b.2)) := by
  exact eqMask_iff R a.1 b.1 ha hb _ _

theorem testC_false (a b : Tag S) (ha : R.active a.1 = true) (hb : R.active b.1 = true) :
    Holds g (testC R false a b) ↔ R.value a.1 ha (g a.1 (strip a.2)) ≠ R.value b.1 hb (g b.1 (strip b.2)) := by
  change (!(eqMask R a.1 b.1 (A.colour a.1 b.1 (g a.1 (strip a.2)) (g b.1 (strip b.2))))) = true ↔ _
  rw [Bool.not_eq_true']
  have he := eqMask_iff R a.1 b.1 ha hb (g a.1 (strip a.2)) (g b.1 (strip b.2))
  constructor
  · intro hn h
    have ht := he.mpr h
    rw [ht] at hn
    contradiction
  · intro hn
    apply Bool.eq_false_of_not_eq_true
    exact fun h => hn (he.mp h)

theorem imposed_iff (a b : Tag S) : imposed R a b = true ↔
    R.active a.1 = true ∧ R.active b.1 = true ∧ block a.2 = block b.2 := by
  simp [imposed,Bool.and_eq_true,and_assoc]

theorem equalities_iff (I : Packet A) : All g (equalities R I) ↔ Respects R g I := by
  constructor
  · intro h a ha b hb sa sb he
    apply (testC_true R g a b sa sb).mp
    exact h _ ((equalities_mem R I _).mpr ⟨a,ha,b,hb,(imposed_iff R a b).mpr ⟨sa,sb,he⟩,rfl⟩)
  · intro h c hc
    obtain ⟨a,ha,b,hb,hi,rfl⟩ := (equalities_mem R I c).mp hc
    obtain ⟨sa,sb,he⟩ := (imposed_iff R a b).mp hi
    exact (testC_true R g a b sa sb).mpr (h a ha b hb sa sb he)

theorem all_relaxed_iff (I : Packet A) : All g (relaxed R I) ↔
    (∀ c ∈ I.1, Holds g (relaxC R c)) ∧ (∀ c ∈ I.2, Holds g (stripC c)) ∧ Respects R g I := by
  have h (F G : Input A) : All g (F ++ G) ↔ All g F ∧ All g G := by
    simp only [All,List.mem_append]; aesop
  have hm (F : Input A) (f : InConstraint A → InConstraint A) : All g (F.map f) ↔ ∀ c ∈ F, Holds g (f c) := by
    simp only [All,List.mem_map]; aesop
  rw [relaxed,h,h,hm,hm,equalities_iff]
  tauto

theorem all_original_iff (I : Packet A) : All g (original I) ↔
    (∀ c ∈ I.1, Holds g (stripC c)) ∧ (∀ c ∈ I.2, Holds g (stripC c)) := by
  simp only [original,All,List.mem_map,List.mem_append]
  aesop

theorem relaxC_of_original (c : InConstraint A) (h : Holds g (stripC c)) : Holds g (relaxC R c) := by
  rcases c with ⟨r,l⟩
  cases r with
  | inl s => simpa [stripC,Constraint.relabel,relaxC,chooseRel,relaxRel,Holds] using h
  | inr r =>
    rcases r with ⟨s,t,L⟩
    cases l with
    | nil => exact False.elim h
    | cons a rest =>
      cases rest with
      | nil => exact False.elim h
      | cons b rest =>
        cases rest with
        | cons e rest => exact False.elim h
        | nil =>
          by_cases he : block a = block b
          · simpa [relaxC,stripC,Constraint.relabel,chooseRel,Holds,he] using h
          · simpa [relaxC,stripC,Constraint.relabel,chooseRel,relaxRel,Holds,he,Bool.or_eq_true] using Or.inl (b := eqMask R s t (A.colour s t (g s (strip a)) (g t (strip b))) = true) h

theorem relaxC_restore (I : Packet A) (he : Exact R g I) (c : InConstraint A) (hc : c ∈ I.1)
    (h : Holds g (relaxC R c)) : Holds g (stripC c) := by
  rcases c with ⟨r,l⟩
  cases r with
  | inl s => simpa [stripC,Constraint.relabel,relaxC,chooseRel,relaxRel,Holds] using h
  | inr r =>
    rcases r with ⟨s,t,L⟩
    cases l with
    | nil => simp [relaxC,chooseRel,Holds] at h
    | cons a rest =>
      cases rest with
      | nil =>
        by_cases hab : block a = block (0,[]) <;> simp [relaxC,chooseRel,relaxRel,Holds,hab] at h
      | cons b rest =>
        cases rest with
        | cons e rest => simp [relaxC,chooseRel,relaxRel,Holds] at h
        | nil =>
          by_cases hsame : block a = block b
          · simpa [relaxC,stripC,Constraint.relabel,chooseRel,Holds,hsame] using h
          · have hh : L (A.colour s t (g s (strip a)) (g t (strip b))) = true ∨
                  eqMask R s t (A.colour s t (g s (strip a)) (g t (strip b))) = true := by
              simpa [relaxC,chooseRel,relaxRel,Holds,hsame,Bool.or_eq_true] using h
            rcases hh with hL | hE
            · exact hL
            · by_cases sa : R.active s = true
              · by_cases sb : R.active t = true
                · have ha : (s,a) ∈ occurrences I := List.mem_flatMap.mpr ⟨_,List.mem_append_left _ hc,by simp [tagsC,StandardCertificateTime.slots]⟩
                  have hb : (t,b) ∈ occurrences I := List.mem_flatMap.mpr ⟨_,List.mem_append_left _ hc,by simp [tagsC,StandardCertificateTime.slots]⟩
                  exact False.elim (hsame ((he (s,a) ha (t,b) hb sa sb).mpr ((eqMask_iff R s t sa sb _ _).mp hE)))
                · simp [eqMask,sa,sb] at hE
              · simp [eqMask,sa] at hE

theorem original_to_relaxed (I : Packet A) (h : All g (original I)) (hr : Respects R g I) : All g (relaxed R I) := by
  obtain ⟨h₁,h₂⟩ := (all_original_iff g I).mp h
  exact (all_relaxed_iff R g I).mpr ⟨fun c hc => relaxC_of_original R g c (h₁ c hc),h₂,hr⟩

theorem relaxed_exact_to_original (I : Packet A) (h : All g (relaxed R I)) (he : Exact R g I) : All g (original I) := by
  obtain ⟨h₁,h₂,_⟩ := (all_relaxed_iff R g I).mp h
  exact (all_original_iff g I).mpr ⟨fun c hc => relaxC_restore R g I he c hc (h₁ c hc),h₂⟩

theorem separated_iff (I : Packet A) (a b : Tag S) (ha : R.active a.1 = true) (hb : R.active b.1 = true) :
    All g (separated R I a b) ↔ All g (relaxed R I) ∧
      R.value a.1 ha (g a.1 (strip a.2)) ≠ R.value b.1 hb (g b.1 (strip b.2)) := by
  simp only [separated,All,List.mem_cons]
  constructor
  · intro h
    exact ⟨fun c hc => h c (Or.inr hc),(testC_false R g a b ha hb).mp (h _ (Or.inl rfl))⟩
  · rintro ⟨h,hn⟩ c (rfl | hc)
    · exact (testC_false R g a b ha hb).mpr hn
    · exact h c hc

section Native
variable [DecidableEq S] [∀ s, Nonempty (X s)] {d : Nat} (M : StandardIndexedCertificate.Mask A d)

theorem native_iff (F : Input A) (hv : valid d F = true) :
    F ∈ StandardIndexedCertificate.problem M ↔
      Nonempty (Sigma X) ∧ ∃ w : Values X, Annotated M w F ∧ All w F := by
  change (Nonempty (Sigma X) ∧ valid d F = true ∧ StandardIndexedCertificate.FineSat M F) ↔ _
  rw [fineSat_iff M F ((valid_iff _ _).mp hv).1]
  simp [hv]

theorem relaxed_native_iff (I : Packet A) (hI : valid (d+1) (I.1 ++ I.2) = true) :
    relaxed R I ∈ StandardIndexedCertificate.problem M ↔
      Nonempty (Sigma X) ∧ ∃ w : Values X, Annotated M w (original I) ∧
        (∀ c ∈ I.1, Holds w (relaxC R c)) ∧ (∀ c ∈ I.2, Holds w (stripC c)) ∧ Respects R w I := by
  rw [native_iff M _ (relaxed_valid R d I hI)]
  simp only [annotated_relaxed,all_relaxed_iff]

theorem separated_native_iff (I : Packet A) (a b : Tag S) (ha : a ∈ occurrences I) (hb : b ∈ occurrences I)
    (sa : R.active a.1 = true) (sb : R.active b.1 = true)
    (hI : valid (d+1) (I.1 ++ I.2) = true) :
    separated R I a b ∈ StandardIndexedCertificate.problem M ↔
      Nonempty (Sigma X) ∧ ∃ w : Values X, Annotated M w (original I) ∧ All w (relaxed R I) ∧
        R.value a.1 sa (w a.1 (strip a.2)) ≠ R.value b.1 sb (w b.1 (strip b.2)) := by
  rw [native_iff M _ (separated_valid R d I a b ha hb hI)]
  simp only [annotated_separated R M _ I a b ha hb,separated_iff R _ I a b sa sb]

theorem native_relaxation_sound (I : Packet A) (hI : valid (d+1) (I.1 ++ I.2) = true)
    (hf : ∀ w : Values X, Annotated M w (original I) → All w (original I) → Respects R w I)
    (h : original I ∈ StandardIndexedCertificate.problem M) : relaxed R I ∈ StandardIndexedCertificate.problem M := by
  obtain ⟨hp,w,hm,hl⟩ := (native_iff M _ (original_valid d I hI)).mp h
  exact (native_iff M _ (relaxed_valid R d I hI)).mpr
    ⟨hp,w,(annotated_relaxed R M w I).mpr hm,original_to_relaxed R w I hl (hf w hm hl)⟩

theorem native_of_exact (I : Packet A) (hI : valid (d+1) (I.1 ++ I.2) = true)
    (hp : Nonempty (Sigma X)) (w : Values X) (hm : Annotated M w (relaxed R I))
    (hl : All w (relaxed R I)) (he : Exact R w I) : original I ∈ StandardIndexedCertificate.problem M :=
  (native_iff M _ (original_valid d I hI)).mpr
    ⟨hp,w,(annotated_relaxed R M w I).mp hm,relaxed_exact_to_original R w I hl he⟩

end Native

end Correctness

section Time
variable [Finite S] [∀ s t, Finite (A.Colour s t)]

noncomputable def encPacket : Packet A ↪ List Bool := encProd (encInput A) (encInput A)

theorem block_time : ComputableInPolyTime block encName encNat :=
  listHeadDWithInput (snd encNat (encList encNat)) (const 0)

theorem strip_time : ComputableInPolyTime strip encName encName :=
  (fst encNat (encList encNat)).prod ((listTail encNat).comp (snd encNat (encList encNat)))

theorem stripC_time : ComputableInPolyTime (stripC (A := A)) (encInC A) (encInC A) := by
  unfold stripC Constraint.relabel
  exact encConstraint_mk_polyTime (encConstraint_rel_polyTime id')
    ((map strip_time).comp (encConstraint_scope_polyTime id'))

theorem relaxC_time : ComputableInPolyTime (relaxC R) (encInC A) (encInC A) := by
  have h₀ := block_time.comp (name0_time (A := A))
  have h₁ := block_time.comp (name1_time (A := A))
  have hb : ComputableInPolyTime
      (fun c : InConstraint A => !(decide (block (c.scope.headD (0,[])) = block (c.scope.tail.headD (0,[])))))
      (encInC A) encBool := by
    exact bool_not.comp (decide_eq' h₀ h₁)
  unfold relaxC
  exact encConstraint_mk_polyTime
    ((of_finite (fun q : Bool × StandardNetwork.Rel A => chooseRel R q.1 q.2)).comp
      (hb.prod (encConstraint_rel_polyTime id')))
    ((map strip_time).comp (encConstraint_scope_polyTime id'))

theorem occurrences_time : ComputableInPolyTime (occurrences (A := A)) (encPacket (A := A)) (encList (encTag A)) :=
  tags_time.comp (listAppend' (fst (encInput A) (encInput A)) (snd (encInput A) (encInput A)))

theorem testC_time (b : Bool) : ComputableInPolyTime (fun q : Tag S × Tag S => testC R b q.1 q.2)
    (encProd (encTag A) (encTag A)) (encInC A) := by
  have h₁ := fst (encTag A) (encTag A)
  have h₂ := snd (encTag A) (encTag A)
  unfold testC
  exact encConstraint_mk_polyTime ((of_finite (fun q : S × S => eqRel R b q.1 q.2)).comp
    (h₁.fst'.prod h₂.fst')) ((cons encName).comp ((strip_time.comp h₁.snd').prod
      ((cons encName).comp ((strip_time.comp h₂.snd').prod (const [])))))

theorem imposed_time : ComputableInPolyTime (fun q : Tag S × Tag S => imposed R q.1 q.2)
    (encProd (encTag A) (encTag A)) encBool := by
  have h₁ := fst (encTag A) (encTag A)
  have h₂ := snd (encTag A) (encTag A)
  have hb : ComputableInPolyTime (fun q : Tag S × Tag S => decide (block q.1.2 = block q.2.2))
      (encProd (encTag A) (encTag A)) encBool := by
    exact decide_eq' (block_time.comp h₁.snd') (block_time.comp h₂.snd')
  unfold imposed
  exact bool_and.comp ((bool_and.comp (((of_finite R.active).comp h₁.fst').prod
    ((of_finite R.active).comp h₂.fst'))).prod hb)

theorem pairQuery_time : ComputableInPolyTime (fun q : Tag S × Tag S => pairQuery R q.1 q.2)
    (encProd (encTag A) (encTag A)) (encList (encInC A)) := by
  unfold pairQuery
  exact ite (imposed_time R) ((cons (encInC A)).comp ((testC_time R true).prod (const []))) (const [])

theorem equalities_time : ComputableInPolyTime (equalities R) (encPacket (A := A)) (encInput A) := by
  have ht := (flatten (encInC A)).comp (pairs_time (pairQuery_time R))
  unfold equalities
  change ComputableInPolyTime (fun I : Packet A => (occurrences I).flatMap fun a => (occurrences I).flatMap fun b => pairQuery R a b) (encPacket (A := A)) (encList (encInC A))
  simpa only [equalities,Function.comp_def,List.flatten_eq_flatMap,List.flatMap_assoc,List.flatMap_map,id_eq] using
    ht.comp (occurrences_time (A := A))

theorem original_time : ComputableInPolyTime (original (A := A)) (encPacket (A := A)) (encInput A) :=
  (map stripC_time).comp (listAppend' (fst (encInput A) (encInput A)) (snd (encInput A) (encInput A)))

theorem relaxed_time : ComputableInPolyTime (relaxed R) (encPacket (A := A)) (encInput A) :=
  listAppend' (listAppend' ((map (relaxC_time R)).comp (fst (encInput A) (encInput A)))
    ((map stripC_time).comp (snd (encInput A) (encInput A)))) (equalities_time R)

theorem separated_time : ComputableInPolyTime (fun q : Packet A × (Tag S × Tag S) => separated R q.1 q.2.1 q.2.2)
    (encProd (encPacket (A := A)) (encProd (encTag A) (encTag A))) (encInput A) :=
  (cons (encInC A)).comp (((testC_time R false).comp (snd _ _)).prod ((relaxed_time R).comp (fst _ _)))

end Time
end NspFormalization.StandardParentQueries
