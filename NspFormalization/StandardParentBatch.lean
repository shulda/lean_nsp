import NspFormalization.StandardDisplayPacket

namespace NspFormalization.StandardParentBatch

open StandardIndexEncoding StandardParentQueries StandardParentPartitionState
open StandardIndexedCertificate (Mask problem)
open Cslib.Logic.PL hiding occurrences

universe v p

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {P : Type p} (R : ParentSearch.Scope A P)

abbrev Tests (S : Type) := List (Tag S × Tag S)

/-- Keep one representative for each class by retaining its last occurrence. -/
def representatives : List (Tag S) → List (Tag S)
  | [] => []
  | a :: as =>
    if as.any (fun b => decide (block a.2 = block b.2)) then representatives as
    else a :: representatives as

theorem representatives_subset (as : List (Tag S)) : representatives as ⊆ as := by
  induction as with
  | nil => simp [representatives]
  | cons a as ih =>
    intro x hx
    by_cases h : as.any (fun b => decide (block a.2 = block b.2)) = true
    · exact List.mem_cons_of_mem _ (ih (by simpa [representatives, h] using hx))
    · have hmem : x ∈ a :: representatives as := by simpa [representatives, h] using hx
      rcases List.mem_cons.mp hmem with he | he
      · exact List.mem_cons.mpr (Or.inl he)
      · exact List.mem_cons_of_mem _ (ih he)

theorem representative_exists (as : List (Tag S)) {x : Tag S} (hx : x ∈ as) :
    ∃ a ∈ representatives as, block x.2 = block a.2 := by
  induction as generalizing x with
  | nil => simp at hx
  | cons a as ih =>
    by_cases h : as.any (fun b => decide (block a.2 = block b.2)) = true
    · rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨b,hb,he⟩ := List.any_eq_true.mp h
        obtain ⟨c,hc,hbc⟩ := ih hb
        exact ⟨c,by simpa [representatives,h] using hc,(of_decide_eq_true he).trans hbc⟩
      · simpa [representatives,h] using ih hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨x,by simp [representatives,h],rfl⟩
      · obtain ⟨b,hb,he⟩ := ih hx
        exact ⟨b,by simp [representatives,h,hb],he⟩

theorem representatives_length (as : List (Tag S)) :
    (representatives as).length =
      ParentSearch.classCount (fun a b : Tag S => decide (block a.2 = block b.2)) as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    by_cases h : as.any (fun b => decide (block a.2 = block b.2)) = true <;>
      simp [representatives, ParentSearch.classCount, h, ih, Nat.add_comm]

/-- Every pair of distinct provisional blocks is tested once. -/
def tests (I : Packet A) : Tests S :=
  let L := representatives (selected R I)
  L.flatMap fun a => (L.filter fun b => block a.2 < block b.2).map fun b => (a,b)

theorem mem_tests (I : Packet A) (q : Tag S × Tag S) :
    q ∈ tests R I ↔ q.1 ∈ representatives (selected R I) ∧
                    q.2 ∈ representatives (selected R I) ∧ block q.1.2 < block q.2.2 := by
  rcases q with ⟨a,b⟩
  simp [tests,List.mem_flatMap]

def ValidTests (I : Packet A) (E : Tests S) : Prop :=
  ∀ q ∈ E, q.1 ∈ selected R I ∧ q.2 ∈ selected R I

theorem tests_valid (I : Packet A) : ValidTests R I (tests R I) := by
  intro q hq
  obtain ⟨ha,hb,_⟩ := (mem_tests R I q).mp hq
  exact ⟨representatives_subset _ ha, representatives_subset _ hb⟩

theorem tests_length (I : Packet A) : (tests R I).length ≤ (count R I)^2 := by
  let L := representatives (selected R I)
  have size (ys : List (Tag S)) :
      (ys.flatMap (fun a => (L.filter fun b => block a.2 < block b.2).map fun b => (a,b))).length ≤
        ys.length * L.length := by
    induction ys with
    | nil => simp
    | cons a ys ih =>
      have hf := List.length_filter_le (fun b : Tag S => decide (block a.2 < block b.2)) L
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.succ_mul]
      omega
  simpa only [tests,pow_two,representatives_length,count,L] using size L

noncomputable def extra (E : Tests S) : Input A := E.map fun q => testC R false q.1 q.2

noncomputable def query (I : Packet A) (E : Tests S) : Input A := relaxed R I ++ extra R E

noncomputable def compile (component : S → Nat) (I : Packet A) (E : Tests S) : Packet A :=
  StandardDisplayPacket.compile R component I (extra R E)

theorem tags_extra {I : Packet A} {E : Tests S} (hE : ValidTests R I E) :
    ∀ a ∈ tags (extra R E), a ∈ tags (original I) := by
  intro a ha
  obtain ⟨c,hc,ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
  rw [testC_tags] at ha
  obtain ⟨hf,hs⟩ := hE q hq
  rw [tags_original]
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha
  rcases ha with rfl | rfl
  · exact List.mem_map.mpr ⟨q.1,((selected_iff R I q.1).mp hf).1,rfl⟩
  · exact List.mem_map.mpr ⟨q.2,((selected_iff R I q.2).mp hs).1,rfl⟩

variable [DecidableEq S] {d : Nat}

theorem query_valid {I : Packet A} {E : Tests S} (hE : ValidTests R I E)
    (hv : valid (d+1) (I.1 ++ I.2) = true) : valid d (query R I E) = true := by
  apply valid_of_tags d I _ hv
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact relaxed_wf R I ((valid_iff _ _).mp hv).1 c hc
    · obtain ⟨q,_,rfl⟩ := List.mem_map.mp hc
      rfl
  · intro a ha
    rw [query, tags_append] at ha
    rw [← tags_original I]
    exact (List.mem_append.mp ha).elim ((mem_tags_relaxed R I a).mp) (tags_extra R hE a)

theorem compile_valid (component : S → Nat) {I : Packet A} {E : Tests S}
    (hE : ValidTests R I E) (hv : valid (d+1) (I.1 ++ I.2) = true) :
    valid (d+1) ((compile R component I E).1 ++ (compile R component I E).2) = true :=
  StandardDisplayPacket.compile_valid R component d I (extra R E) (query_valid R hE hv)

def Separates (g : Values X) (E : Tests S) : Prop :=
  ∀ q ∈ E, ∀ (h₁ : R.active q.1.1 = true) (h₂ : R.active q.2.1 = true),
    parent R g q.1 h₁ ≠ parent R g q.2 h₂

omit [DecidableEq S] in
theorem all_extra {I : Packet A} {E : Tests S} (hE : ValidTests R I E) (g : Values X) :
    All g (extra R E) ↔ Separates R g E := by
  constructor
  · intro h q hq sa sb
    exact (testC_false R g q.1 q.2 sa sb).mp (h _ (List.mem_map.mpr ⟨q,hq,rfl⟩))
  · intro h c hc
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
    obtain ⟨ha,hb⟩ := hE q hq
    have sa := ((selected_iff R I q.1).mp ha).2
    have sb := ((selected_iff R I q.2).mp hb).2
    exact (testC_false R g q.1 q.2 sa sb).mpr (h q hq sa sb)

variable [∀ s, Nonempty (X s)] (M : Mask A d)

theorem query_correct {I : Packet A} {E : Tests S} (hE : ValidTests R I E)
    (hv : valid (d+1) (I.1 ++ I.2) = true) :
    query R I E ∈ problem M ↔
      Nonempty (Sigma X) ∧ ∃ g : Values X, Witness R M I g ∧ Separates R g E := by
  rw [native_iff M _ (query_valid R hE hv)]
  have he (a : Tag S) : a ∈ tags (query R I E) ↔ a ∈ tags (original I) := by
    rw [query,tags_append,List.mem_append,mem_tags_relaxed]
    exact ⟨fun h => h.elim id (tags_extra R hE a), Or.inl⟩
  have ha (g : Values X) : Annotated M g (query R I E) ↔ Annotated M g (original I) := by
    simp only [Annotated,he]
  have hl (g : Values X) : All g (query R I E) ↔ All g (relaxed R I) ∧ Separates R g E := by
    simp only [All,query,List.mem_append,or_imp,forall_and]
    exact and_congr_right (fun _ => all_extra R hE g)
  simp only [ha, hl, Witness, and_assoc]

/-- All feasible separations are witnessed simultaneously by the least
partition, so each batch query can be read on that same witness. -/
theorem query_least {I : Packet A} {E : Tests S} (hE : ValidTests R I E)
    (hv : valid (d+1) (I.1 ++ I.2) = true) (hp : Nonempty (Sigma X))
    {w : Values X} (hw : Least R M I w) :
    query R I E ∈ problem M ↔ Separates R w E := by
  rw [query_correct R M hE hv]
  constructor
  · rintro ⟨_,g,hg,hs⟩ q hq ha hb he
    obtain ⟨h₁,h₂⟩ := hE q hq
    exact hs q hq ha hb ((hw.2 q.1 h₁ q.2 h₂ ha hb).mp he g hg)
  · intro hs
    exact ⟨hp,w,hw.1,hs⟩

end NspFormalization.StandardParentBatch
