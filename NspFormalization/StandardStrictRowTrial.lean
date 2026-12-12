import NspFormalization.StandardStrictRows
import NspFormalization.ChildOrder

namespace NspFormalization.RowSearch.Family

universe b w

variable {B : Type b} {W : Type w} (F : Family B W) [DecidableEq B]

abbrev StrictOracle (B : Type b) := B → List B → Bool

def StrictOracleCorrect (oracle : StrictOracle B) : Prop :=
  ∀ x ∈ F.active, ∀ T ⊆ (F.row x).targets, oracle x T = true ↔ F.StrictPass x T

theorem drop_targets {D : List B} (hD : D ⊆ F.active) {x : B} (hx : x ∈ D) :
    drop x D ⊆ (F.row x).targets := by
  intro y hy
  obtain ⟨hyD,hne⟩ := (mem_drop x y D).mp hy
  exact (F.targets_iff x (hD hx) y).mpr ⟨hD hyD,hne⟩

inductive StrictSearch (B : Type b) where
  | order (xs : List B)
  | pivot (x : B) (D : List B)
  | exhausted

structure StrictSearchResult (B : Type b) where
  outcome : StrictSearch B
  calls : Nat
  scans : Nat

/-- Each iteration removes either a passing centre or a pivot. If a
    pivot deletion leads to an empty remainder, that pivot is minimal
    in every full witness. The counter charges at most the length of
    the current working set for a scan. -/
def searchStrict (oracle : StrictOracle B) : Nat → List B → StrictSearchResult B
  | 0, _ => ⟨.exhausted,0,0⟩
  | _+1, [] => ⟨.order [],0,0⟩
  | fuel+1, x::xs =>
    let D := x::xs
    match D.find? (fun y => oracle y (drop y D)) with
    | some y =>
      let r := searchStrict oracle fuel (drop y D)
      ⟨match r.outcome with
        | .order ys => .order (y::ys)
        | rest => rest,
        D.length + r.calls,1 + r.scans⟩
    | none =>
      let r := searchStrict oracle fuel (drop x D)
      ⟨match r.outcome with
        | .order _ => .pivot x D
        | rest => rest,
        D.length + r.calls,1 + r.scans⟩

def StrictSearchCorrect (D : List B) (r : StrictSearchResult B) : Prop :=
  match r.outcome with
  | .order xs => xs.Nodup ∧ (∀ x, x ∈ xs ↔ x ∈ D) ∧ F.StrictRows xs ∧
      ∀ E : List B, E ⊆ D → ¬ F.Stalled E
  | .pivot x E => x ∈ E ∧ E ⊆ D ∧ F.Stalled E ∧
      ∀ T : List B, T ⊆ drop x E → ¬ F.Stalled T
  | .exhausted => False

private theorem oracle_pass_drops (oracle : StrictOracle B) (hc : F.StrictOracleCorrect oracle)
    {D : List B} (hD : D ⊆ F.active) {x : B} (hx : x ∈ D)
    (ht : oracle x (drop x D) = true) {E : List B} (hE : E ⊆ D) (hs : F.Stalled E) :
    E ⊆ drop x D := by
  intro y hy
  refine (mem_drop x y D).mpr ⟨hE hy,?_⟩
  intro he
  subst y
  exact hs.2.2 x hy (F.strictPass_mono (drop_mono x hE)
    ((hc x (hD hx) _ (F.drop_targets hD hx)).mp ht))

theorem searchStrict_correct (oracle : StrictOracle B) (hc : F.StrictOracleCorrect oracle)
    (fuel : Nat) (D : List B) (hD : D ⊆ F.active) (hf : D.length < fuel) :
    F.StrictSearchCorrect D (searchStrict oracle fuel D) := by
  induction fuel generalizing D with
  | zero => omega
  | succ fuel ih =>
    cases D with
    | nil =>
      simp only [searchStrict,StrictSearchCorrect,List.nodup_nil,List.not_mem_nil,iff_self,
        implies_true,StrictRows,true_and]
      intro E hs hstall
      obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil E hstall.1
      simpa using hs hy
    | cons x xs =>
      let D := x::xs
      let p := fun y => oracle y (drop y D)
      have hx : x ∈ D := List.mem_cons_self
      cases he : D.find? p with
      | none =>
        have he' : (x::xs).find? (fun t => oracle t (drop t (x::xs))) = none := he
        have hs : F.Stalled D := by
          refine ⟨List.cons_ne_nil _ _, hD, ?_⟩
          intro y hy hp
          have ht := (hc y (hD hy) _ (F.drop_targets hD hy)).mpr hp
          exact (List.find?_eq_none.mp he y hy) (show p y = true from ht)
        have hlength := drop_decreases D x hx
        have hf' : (drop x D).length < fuel := by change D.length < fuel+1 at hf; omega
        have hrec := ih (drop x D) (fun _ hy => hD (drop_subset _ _ hy)) hf'
        cases hr : (searchStrict oracle fuel (drop x D)).outcome with
        | exhausted => simp [StrictSearchCorrect,hr] at hrec
        | order ys =>
          have hh : ys.Nodup ∧ (∀ t, t ∈ ys ↔ t ∈ drop x D) ∧ F.StrictRows ys ∧
              ∀ T : List B, T ⊆ drop x D → ¬ F.Stalled T := by
            simpa [StrictSearchCorrect,hr] using hrec
          have hn := hh.2.2.2
          change F.StrictSearchCorrect D (searchStrict oracle (fuel+1) D)
          dsimp only [D] at hr
          simp only [D,searchStrict,he',StrictSearchCorrect,hr]
          exact ⟨hx,fun _ h => h,hs,hn⟩
        | pivot y E =>
          have hh : y ∈ E ∧ E ⊆ drop x D ∧ F.Stalled E ∧
              ∀ T : List B, T ⊆ drop y E → ¬ F.Stalled T := by
            simpa [StrictSearchCorrect,hr] using hrec
          change F.StrictSearchCorrect D (searchStrict oracle (fuel+1) D)
          dsimp only [D] at hr
          simp only [D,searchStrict,he',StrictSearchCorrect,hr]
          exact ⟨hh.1,fun t ht => drop_subset _ _ (hh.2.1 ht),hh.2.2.1,hh.2.2.2⟩
      | some y =>
        have he' : (x::xs).find? (fun t => oracle t (drop t (x::xs))) = some y := he
        have hy : y ∈ D := List.mem_of_find?_eq_some he
        have hp : p y = true := List.find?_some (p := p) he
        have hlength := drop_decreases D y hy
        have hf' : (drop y D).length < fuel := by change D.length < fuel+1 at hf; omega
        have hrec := ih (drop y D) (fun _ ht => hD (drop_subset _ _ ht)) hf'
        cases hr : (searchStrict oracle fuel (drop y D)).outcome with
        | exhausted => simp [StrictSearchCorrect,hr] at hrec
        | order ys =>
          have hh : ys.Nodup ∧ (∀ x, x ∈ ys ↔ x ∈ drop y D) ∧ F.StrictRows ys ∧
              ∀ E : List B, E ⊆ drop y D → ¬ F.Stalled E := by
            simpa [StrictSearchCorrect,hr] using hrec
          change F.StrictSearchCorrect D (searchStrict oracle (fuel+1) D)
          dsimp only [D] at hr
          simp only [D,searchStrict,he',StrictSearchCorrect,hr]
          refine ⟨List.nodup_cons.mpr ⟨fun hm => ((mem_drop y y D).mp ((hh.2.1 y).mp hm)).2 rfl,
            hh.1⟩, ?_, ?_, ?_⟩
          · intro t
            rw [List.mem_cons,hh.2.1,mem_drop]
            constructor
            · rintro (rfl | h); exacts [hy,h.1]
            · intro ht
              by_cases e : t = y
              · exact Or.inl e
              · exact Or.inr ⟨ht,e⟩
          · obtain ⟨_,g,hg⟩ := (hc y (hD hy) (drop y D) (F.drop_targets hD hy)).mp hp
            exact ⟨⟨g,hg.1,fun t ht => hg.2.2 t ((hh.2.1 t).mp ht)⟩,hh.2.2.1⟩
          · intro E hE hs
            exact hh.2.2.2 E (F.oracle_pass_drops oracle hc hD hy hp hE hs) hs
        | pivot z E =>
          have hh : z ∈ E ∧ E ⊆ drop y D ∧ F.Stalled E ∧
              ∀ T : List B, T ⊆ drop z E → ¬ F.Stalled T := by
            simpa [StrictSearchCorrect,hr] using hrec
          change F.StrictSearchCorrect D (searchStrict oracle (fuel+1) D)
          dsimp only [D] at hr
          simp only [D,searchStrict,he',StrictSearchCorrect,hr]
          exact ⟨hh.1,fun t ht => drop_subset _ _ (hh.2.1 ht),hh.2.2.1,hh.2.2.2⟩

theorem searchStrict_bounds (oracle : StrictOracle B) (fuel : Nat) (D : List B) :
    (searchStrict oracle fuel D).calls ≤ fuel * D.length ∧
    (searchStrict oracle fuel D).scans ≤ fuel := by
  induction fuel generalizing D with
  | zero => simp [searchStrict]
  | succ fuel ih =>
    cases D with
    | nil => simp [searchStrict]
    | cons x xs =>
      let D := x::xs
      let p := fun y => oracle y (drop y D)
      have bound (y : B) : (searchStrict oracle fuel (drop y D)).calls ≤ fuel * D.length :=
        (ih (drop y D)).1.trans (Nat.mul_le_mul_left _ (List.length_filter_le _ _))
      have scans (y : B) := (ih (drop y D)).2
      change (searchStrict oracle (fuel+1) D).calls ≤ (fuel+1)*D.length ∧
        (searchStrict oracle (fuel+1) D).scans ≤ fuel+1
      cases he : D.find? p with
      | none =>
        have he' : (x::xs).find? (fun t => oracle t (drop t (x::xs))) = none := he
        have h := bound x
        have hs := scans x
        dsimp only [D] at h hs
        simp only [D,searchStrict,he',Nat.succ_mul]
        omega
      | some y =>
        have he' : (x::xs).find? (fun t => oracle t (drop t (x::xs))) = some y := he
        have h := bound y
        have hs := scans y
        dsimp only [D] at h hs
        simp only [D,searchStrict,he',Nat.succ_mul]
        omega

/-- Return the successful prefix and the first target whose addition
    makes the query fail. The prefix is stored in reverse order. -/
def firstFailedPrefix (oracle : StrictOracle B) (x : B) : List B → List B → Option (List B × B)
  | _, [] => none
  | checked, y::ys =>
    if oracle x (y::checked) then firstFailedPrefix oracle x (y::checked) ys else some (checked,y)

namespace StrictSearchCorrect

omit [DecidableEq B] in
theorem firstFailedPrefix_spec (oracle : StrictOracle B) (hc : F.StrictOracleCorrect oracle)
    {x : B} (hx : x ∈ F.active) (C R : List B)
    (hT : ∀ t, t ∈ C ∨ t ∈ R → t ∈ (F.row x).targets)
    (ht : F.StrictPass x C) (hf : ¬ F.StrictPass x (C ++ R)) :
    ∃ S y, firstFailedPrefix oracle x C R = some (S,y) ∧
      S ⊆ C ++ R ∧ y ∈ R ∧ F.StrictPass x S ∧ ¬ F.StrictPass x (y::S) := by
  induction R generalizing C with
  | nil => exact (hf (by simpa using ht)).elim
  | cons y ys ih =>
    have hsub : y::C ⊆ (F.row x).targets := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | hm
      · exact hT _ (Or.inr List.mem_cons_self)
      · exact hT t (Or.inl hm)
    cases he : oracle x (y::C) with
    | false =>
      refine ⟨C,y,by simp [firstFailedPrefix,he],fun t hm => List.mem_append.mpr (Or.inl hm),
        List.mem_cons_self,ht,?_⟩
      intro hp
      have hh := (hc x hx (y::C) hsub).mpr hp
      simp [he] at hh
    | true =>
      have inc : ∀ t, t ∈ y::C ∨ t ∈ ys → t ∈ C ∨ t ∈ y::ys := by
        intro t h
        simp only [List.mem_cons] at h ⊢
        tauto
      obtain ⟨S,u,hr,hsm,hum,hpass,hfail⟩ := ih (y::C)
        (fun t h => hT t (inc t h)) ((hc x hx (y::C) hsub).mp he) (by
          intro h
          apply hf
          apply F.strictPass_mono _ h
          intro t hm
          apply List.mem_append.mpr
          have ht' := List.mem_append.mp hm
          simp only [List.mem_cons] at ht' ⊢
          tauto)
      refine ⟨S,u,by simp [firstFailedPrefix,he,hr], ?_, List.mem_cons_of_mem _ hum,hpass,hfail⟩
      intro t hh
      exact List.mem_append.mpr (inc t (List.mem_append.mp (hsm hh)))

end StrictSearchCorrect

/-- Only strict row tests are used by this fixed-partition controller. -/
def strictTrial (oracle : StrictOracle B) (D : List B) : TrialResult B :=
  let r := searchStrict oracle (D.length+1) D
  match r.outcome with
  | .order xs => ⟨.order xs,r.calls,r.scans⟩
  | .pivot x E =>
    let T := drop x E
    let out := match firstFailedPrefix oracle x [] T with
      | some (_,y) => TrialOutcome.merge [x,y]
      | none => .reject
    ⟨out,r.calls + T.length,r.scans⟩
  | .exhausted => ⟨.reject,r.calls,r.scans⟩

theorem strictTrial_correct (oracle : StrictOracle B) (hc : F.StrictOracleCorrect oracle)
    (place : F.StrictPlacement) (combine : ∀ x ∈ F.active, (F.row x).Combination)
    (hbase : ∀ x ∈ F.active, ∃ g, (F.row x).base g) (D : List B) (hD : D ⊆ F.active) :
    F.TrialCorrect D (strictTrial oracle D) := by
  let r := searchStrict oracle (D.length+1) D
  have hr : F.StrictSearchCorrect D r := F.searchStrict_correct oracle hc _ D hD (by omega)
  cases he : r.outcome with
  | exhausted => simp [StrictSearchCorrect,he] at hr
  | order xs =>
    have h : xs.Nodup ∧ (∀ x, x ∈ xs ↔ x ∈ D) ∧ F.StrictRows xs ∧
        ∀ E : List B, E ⊆ D → ¬ F.Stalled E := by
      simpa [StrictSearchCorrect,he] using hr
    dsimp only [r] at he
    simpa [strictTrial,he,TrialCorrect] using And.intro h.1 (And.intro h.2.1 h.2.2.1)
  | pivot x E =>
    have h : x ∈ E ∧ E ⊆ D ∧ F.Stalled E ∧
        ∀ T : List B, T ⊆ drop x E → ¬ F.Stalled T := by
      simpa [StrictSearchCorrect,he] using hr
    obtain ⟨hx,hED,hE,hno⟩ := h
    have hxA := hE.2.1 hx
    obtain ⟨g,hg⟩ := hbase x hxA
    obtain ⟨S,y,he',hS,hy,hpass,hfail⟩ :=
      StrictSearchCorrect.firstFailedPrefix_spec F oracle hc hxA [] (drop x E)
        (by intro t ht; exact F.drop_targets hE.2.1 hx (ht.resolve_left (by simp))) (F.strictPass_nil x g hg)
        (by simpa using hE.2.2 x hx)
    simp only [List.nil_append] at hS
    obtain ⟨hyE,hyx⟩ := (mem_drop x y E).mp hy
    dsimp only [r] at he
    simp only [strictTrial,he,he',TrialCorrect]
    refine ⟨?_,⟨x,by simp,y,by simp,Ne.symm hyx⟩,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hED hx
      · have : t = y := List.mem_singleton.mp ht
        exact this.symm ▸ hED hyE
    · intro a ha s hs t ht
      have hxy := F.failed_extension_ties place combine hE.2.1 hx hS hy hpass hfail ha
        (F.pivot_minimum place combine hE x hno ha)
      have horder := (F.sign_tie x a y).mp hxy
      have ht' : t = x ∨ t = y := by simpa using ht
      have hs' : s = x ∨ s = y := by simpa using hs
      rcases hs' with hsx | hsy <;> rcases ht' with htx | hty
      · rw [hsx,htx]
        exact (F.sign_tie x a x).mpr ⟨F.le_refl _ _,F.le_refl _ _⟩
      · rw [hsx,hty]
        exact hxy
      · rw [hsy,htx]
        exact (F.sign_tie y a x).mpr ⟨horder.2,horder.1⟩
      · rw [hsy,hty]
        exact (F.sign_tie y a y).mpr ⟨F.le_refl _ _,F.le_refl _ _⟩

private theorem searchStrict_pivot_length (oracle : StrictOracle B) (fuel : Nat)
    (D : List B) (y : B) (U : List B)
    (hres : (searchStrict oracle fuel D).outcome = .pivot y U) :
    U.length ≤ D.length := by
  induction fuel generalizing D y U with
  | zero => simp [searchStrict] at hres
  | succ fuel ih =>
    cases D with
    | nil => simp [searchStrict] at hres
    | cons x xs =>
      cases h : (x::xs).find? (fun v => oracle v (drop v (x::xs))) with
      | none =>
        have hs : (drop x (x::xs)).length ≤ (x::xs).length := List.length_filter_le _ _
        cases hh : (searchStrict oracle fuel (drop x (x::xs))).outcome with
        | exhausted => simp [searchStrict,h,hh] at hres
        | order ws =>
          simp [searchStrict,h,hh] at hres
          rw [← hres.2]
        | pivot v V =>
          simp [searchStrict,h,hh] at hres
          exact hres.2 ▸ (ih _ _ _ hh).trans hs
      | some v =>
        have hs : (drop v (x::xs)).length ≤ (x::xs).length := List.length_filter_le _ _
        cases hh : (searchStrict oracle fuel (drop v (x::xs))).outcome with
        | exhausted => simp [searchStrict,h,hh] at hres
        | order ws => simp [searchStrict,h,hh] at hres
        | pivot w V =>
          simp [searchStrict,h,hh] at hres
          exact hres.2 ▸ (ih _ _ _ hh).trans hs

theorem strictTrial_calls (oracle : StrictOracle B) (D : List B) :
    (strictTrial oracle D).calls ≤ (D.length+1)*D.length + D.length := by
  have hr := (searchStrict_bounds oracle (D.length+1) D).1
  cases he : (searchStrict oracle (D.length+1) D).outcome with
  | exhausted =>
    simp only [strictTrial,he]
    omega
  | order xs =>
    simp only [strictTrial,he]
    omega
  | pivot x E =>
    have hs : (drop x E).length ≤ D.length :=
      (List.length_filter_le _ _).trans (searchStrict_pivot_length oracle _ _ _ _ he)
    simpa [strictTrial,he] using Nat.add_le_add hr hs

end NspFormalization.RowSearch.Family
