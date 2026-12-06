import NspFormalization.RankMenuGeometry

namespace NspFormalization.RankMenuGadget
open CutGeometry RankTransversal RankOrdered RankSigns RankMenuGeometry
open BooleanCode (NotAllEqual)
universe v

abbrev Slot := Bool × Fin 3

def next (i : Fin 3) : Fin 3 := i + 1

def positiveOrder (k : Fin 3) (a : Slot) : Fin 6 :=
  if a.2 = k then (if a.1 then 0 else 5)
  else if a.2 = next k then (if a.1 then 2 else 1)
  else (if a.1 then 4 else 3)

def negativeOrder (k : Fin 3) (a : Slot) : Fin 6 :=
  ⟨5 - (positiveOrder k a).val, by omega⟩

theorem positive_injective (k : Fin 3) : Function.Injective (positiveOrder k) := by
  have h : ∀ k : Fin 3, ∀ a b : Slot, positiveOrder k a = positiveOrder k b → a = b := by decide
  exact h k

theorem negative_injective (k : Fin 3) : Function.Injective (negativeOrder k) := by
  have h : ∀ k : Fin 3, ∀ a b : Slot, negativeOrder k a = negativeOrder k b → a = b := by decide
  exact h k

theorem positive_cross (k i : Fin 3) : positiveOrder k (true,i) < positiveOrder k (false,next i) := by
  have h : ∀ k i : Fin 3, positiveOrder k (true,i) < positiveOrder k (false,next i) := by decide
  exact h k i

theorem negative_cross (k i : Fin 3) : negativeOrder k (false,next i) < negativeOrder k (true,i) := by
  have h : ∀ k i : Fin 3, negativeOrder k (false,next i) < negativeOrder k (true,i) := by decide
  exact h k i

theorem positive_test (k i : Fin 3) : positiveOrder k (true,i) < positiveOrder k (false,i) ↔ i = k := by
  have h : ∀ k i : Fin 3, positiveOrder k (true,i) < positiveOrder k (false,i) ↔ i = k := by decide
  exact h k i

theorem negative_test (k i : Fin 3) : negativeOrder k (false,i) < negativeOrder k (true,i) ↔ i = k := by
  have h : ∀ k i : Fin 3, negativeOrder k (false,i) < negativeOrder k (true,i) ↔ i = k := by decide
  exact h k i

/-- Local completeness: each nonconstant bit triple has both private
    layouts, with forward tests only at a terminal of the required state. -/
theorem layouts (b : Fin 3 → Bool) (hb : NotAllEqual b) :
    ∃ P N : Slot → Fin 6, Function.Injective P ∧ Function.Injective N ∧
      (∀ i, P (true,i) < P (false,next i)) ∧
      (∀ i, N (false,next i) < N (true,i)) ∧
      (∀ i, P (true,i) < P (false,i) → b i = true) ∧
      (∀ i, N (false,i) < N (true,i) → b i = false) := by
  obtain ⟨i,j,hij⟩ := hb
  have both : (∃ i, b i = true) ∧ (∃ j, b j = false) := by
    cases hi : b i <;> cases hj : b j <;> simp_all
    · exact ⟨⟨j,hj⟩,⟨i,hi⟩⟩
    · exact ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  obtain ⟨⟨p,hp⟩,⟨n,hn⟩⟩ := both
  refine ⟨positiveOrder p,negativeOrder n,positive_injective p,negative_injective n,
    positive_cross p,negative_cross n,?_,?_⟩
  · intro i hi; rw [(positive_test p i).mp hi]; exact hp
  · intro i hi; rw [(negative_test n i).mp hi]; exact hn

section Cycles
variable {Q : Type v} [LinearOrder Q]

theorem positive_sound (t e : Fin 3 → Bool) (b z : Fin 3 → Q)
    (link : ∀ i, e i = true → t i = true)
    (cross : ∀ i, b i < z (next i))
    (test : ∀ i, e i = false → z i < b i) : ∃ i, t i = true := by
  by_contra hn
  have hf (i : Fin 3) : e i = false := by
    cases h : e i
    · rfl
    · exact (hn ⟨i,link i h⟩).elim
  have step (i : Fin 3) : z i < z (next i) := (test i (hf i)).trans (cross i)
  have h₀ : z 0 < z 1 := step 0
  have h₁ : z 1 < z 2 := step 1
  have h₂ : z 2 < z 0 := step 2
  exact lt_irrefl _ (h₀.trans (h₁.trans h₂))

theorem negative_sound (t e : Fin 3 → Bool) (b z : Fin 3 → Q)
    (link : ∀ i, e i = false → t i = false)
    (cross : ∀ i, z (next i) < b i)
    (test : ∀ i, e i = true → b i < z i) : ∃ i, t i = false := by
  by_contra hn
  have ht (i : Fin 3) : e i = true := by
    cases h : e i
    · exact (hn ⟨i,link i h⟩).elim
    · rfl
  have step (i : Fin 3) : z (next i) < z i := (cross i).trans (test i (ht i))
  have h₀ : z 1 < z 0 := step 0
  have h₁ : z 2 < z 1 := step 1
  have h₂ : z 0 < z 2 := step 2
  exact lt_irrefl _ (h₂.trans (h₁.trans h₀))
end Cycles

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {s : S}
variable {E F : Setoid (X s)} {h : Adjacent (A := A) E F} {o : X s}

section Chart
variable (D : Data h o)
variable (hn : ∀ J : S → Type v, TriangleNormal A J)
variable (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
include hn hh

/-- A finite ordered chart with one shared exterior anchor. Only the
    increasing labels must be supplied. -/
theorem realize_chart {I : Type v} [Finite I] [Nonempty I] [LinearOrder I]
    (state : I → A.Colour s s) (f : I → I → A.Colour s s)
    (stateReal : ∀ i, ∃ a b : X s, A.colour s s a b = state i)
    (hf : ∀ i j, i < j → D.Forward (f i j))
    (hm : ∀ i j, i < j → Menu (state i) (state j) (f i j)) :
    ∃ x : I → X s, ∃ y : X s, (∀ i, A.colour s s (x i) y = state i) ∧
      (∀ i j, i < j → A.colour s s (x i) (x j) = f i j ∧ F.r (x i) (x j) ∧ ¬ E.r (x i) (x j)) := by
  classical
  let d (i j : I) := if i < j then f i j else if j < i then A.converse s s (f j i) else A.identity s
  have real (i j : I) (hij : i < j) : ∃ a b : X s, A.colour s s a b = f i j := by
    obtain ⟨a,b,hab,_,_⟩ := D.forward_rank (hf i j hij)
    exact ⟨a,b,hab⟩
  have hdiag (i : I) : d i i = A.identity s := by simp [d]
  have hfor (i j : I) (hij : i < j) : d i j = f i j := by simp [d,hij]
  have conv (i j : I) : d j i = A.converse s s (d i j) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [d,hij,not_lt_of_ge hij.le]
    · obtain ⟨a,_,_⟩ := stateReal i
      have he := (A.identity_iff s a a).mpr rfl
      rw [hdiag,← he,← A.colour_converse]
    · simp [d,hji,not_lt_of_ge hji.le,DiagramGlue.converse_twice (real j i hji)]
  have pairs (i j : I) : ∃ a b : X s, A.colour s s a b = d i j := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [hfor _ _ hij]; exact real i j hij
    · obtain ⟨a,_,_⟩ := stateReal i
      exact ⟨a,a,((A.identity_iff _ _ _).mpr rfl).trans (hdiag _).symm⟩
    · obtain ⟨a,b,hab⟩ := real j i hji
      exact ⟨b,a,(A.colour_converse _ _ _ _).trans ((congrArg (A.converse s s) hab).trans (by simp [d,hji,not_lt_of_ge hji.le]))⟩
  have inc {i j k : I} (hij : i < j) (hjk : j < k) : Triangle A s s s (d i j) (d j k) (d i k) := by
    rw [hfor _ _ hij,hfor _ _ hjk,hfor _ _ (hij.trans hjk)]
    exact uniform_triangle D hh (D.forward_rank (hf _ _ hij)) (D.forward_rank (hf _ _ hjk))
      (D.forward_rank (hf _ _ (hij.trans hjk))) ⟨fun _ => hf _ _ hjk,fun _ => hf _ _ hij⟩
      ⟨fun _ => hf _ _ (hij.trans hjk),fun _ => hf _ _ hij⟩
  have tr (i j k : I) : Triangle A s s s (d i j) (d j k) (d i k) := by
    by_cases hij : i = j
    · subst j
      obtain ⟨a,b,hab⟩ := pairs i k
      exact ⟨a,a,b,((A.identity_iff _ _ _).mpr rfl).trans (hdiag _).symm,hab,hab⟩
    by_cases hjk : j = k
    · subst k
      obtain ⟨a,b,hab⟩ := pairs i j
      exact ⟨a,b,b,hab,((A.identity_iff _ _ _).mpr rfl).trans (hdiag _).symm,hab⟩
    by_cases hik : i = k
    · subst k
      obtain ⟨a,b,hab⟩ := pairs i j
      exact ⟨a,b,a,hab,(A.colour_converse _ _ _ _).trans ((congrArg (A.converse s s) hab).trans (conv i j).symm),
        ((A.identity_iff _ _ _).mpr rfl).trans (hdiag _).symm⟩
    rcases lt_or_gt_of_ne hij with hij | hji
    · rcases lt_or_gt_of_ne hjk with hjk | hkj
      · exact inc hij hjk
      · rcases lt_or_gt_of_ne hik with hik | hki
        · simpa only [← conv] using (inc hik hkj).swap23
        · simpa only [← conv] using ((inc hki hij).swap12).swap23
    · rcases lt_or_gt_of_ne hik with hik | hki
      · simpa only [← conv] using (inc hji hik).swap12
      · rcases lt_or_gt_of_ne hjk with hjk | hkj
        · simpa only [← conv] using ((inc hjk hki).swap23).swap12
        · simpa only [← conv] using (((inc hkj hji).swap12).swap23).swap12
  have sep (i j : I) : d i j = A.identity s ↔ i = j := by
    refine ⟨?_,fun he => he ▸ hdiag i⟩
    intro he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij|hji
    · exact rank_ne_id (D.forward_rank (hf _ _ hij)) ((hfor _ _ hij).symm.trans he)
    · have hconv := conv i j
      obtain ⟨a,b,hab⟩ := pairs i j
      have hab' : a = b := (A.identity_iff _ _ _).mp (hab.trans he)
      have hc : A.colour s s b a = d j i := (A.colour_converse _ _ _ _).trans ((congrArg (A.converse s s) hab).trans hconv.symm)
      exact rank_ne_id (D.forward_rank (hf _ _ hji)) ((hfor _ _ hji).symm.trans (hc.symm.trans ((A.identity_iff _ _ _).mpr hab'.symm)))
  let B := StandardSortFactors.selfPalette A s
  let J : Unit → Type v := fun _ => I
  let lab : Labels B J := fun _ _ i j => d i j
  let : Fintype I := Fintype.ofFinite I
  have hJ : FiniteFamily J := ⟨Finset.univ.toList.map (fun i : I => ⟨(),i⟩),by rintro ⟨⟨⟩,i⟩; simp⟩
  have hadm : Admissible B lab := ⟨by rintro ⟨⟩ i; exact hdiag i,
    by rintro ⟨⟩ ⟨⟩ i j; exact conv i j,by rintro ⟨⟩ ⟨⟩ ⟨⟩ i j k; exact tr i j k⟩
  have hsep : Separates B lab := by rintro ⟨⟩ i j; exact sep i j
  obtain ⟨g,hg⟩ := StandardSortFactors.self_normal hn J lab hJ hadm hsep
  let x := g ()
  have hx (i j : I) : A.colour s s (x i) (x j) = d i j := hg () () i j
  have menu (i j : I) : Menu (state i) (state j) (d i j) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [hfor _ _ hij]; exact hm _ _ hij
    · obtain ⟨a,b,hab⟩ := stateReal i
      exact ⟨a,a,b,((A.identity_iff _ _ _).mpr rfl).trans (hdiag _).symm,hab,hab⟩
    · have ht := (hm j i hji).swap12
      rw [← hfor _ _ hji,← conv j i] at ht
      exact ht
  have htri (i j : I) : Triangle A s s s (A.converse s s (state i)) (A.colour s s (x i) (x j)) (A.converse s s (state j)) := by
    rw [hx]
    exact (menu i j).swap23.swap12
  obtain ⟨y,hy⟩ := extend_spokes hn hh x (fun i => A.converse s s (state i)) htri
  refine ⟨x,y,?_,?_⟩
  · intro i
    rw [A.colour_converse,hy,DiagramGlue.converse_twice (stateReal i)]
  · intro i j hij
    have hc := (hx i j).trans (hfor _ _ hij)
    exact ⟨hc,rank_edge h (D.forward_rank (hf _ _ hij)) hc⟩

/-- It suffices to choose one permitted forward label independently
    on each increasing pair of row positions. -/
theorem realize_choices {I : Type v} [Finite I] [Nonempty I] [LinearOrder I]
    (state : I → A.Colour s s) (want : I → I → A.Colour s s → Prop)
    (stateReal : ∀ i, ∃ a b : X s, A.colour s s a b = state i)
    (hc : ∀ i j, i < j → ∃ p, D.Forward p ∧ Menu (state i) (state j) p ∧ want i j p) :
    ∃ x : I → X s, ∃ y : X s, (∀ i, A.colour s s (x i) y = state i) ∧
      (∀ i j, i < j → want i j (A.colour s s (x i) (x j)) ∧ F.r (x i) (x j) ∧ ¬ E.r (x i) (x j)) := by
  classical
  let f (i j : I) := if h : i < j then Classical.choose (hc i j h) else A.identity s
  have spec (i j : I) (hij : i < j) : D.Forward (f i j) ∧ Menu (state i) (state j) (f i j) ∧ want i j (f i j) := by
    simpa [f,hij] using Classical.choose_spec (hc i j hij)
  obtain ⟨x,y,hxy,hrow⟩ := realize_chart D hn hh state f stateReal
    (fun i j h => (spec i j h).1) (fun i j h => (spec i j h).2.1)
  refine ⟨x,y,hxy,?_⟩
  intro i j hij
  obtain ⟨he,hF,hE⟩ := hrow i j hij
  exact ⟨he ▸ (spec i j hij).2.2,hF,hE⟩

end Chart

def state (p q : A.Colour s s) (b : Bool) : A.Colour s s := if b then p else q

section Actual
variable (D : Data h o)

/-- The two admitted mixed signs and the repeated states provide a
    forward label for every ordered pair of Boolean states. -/
theorem default_forward (p q r a b : A.Colour s s)
    (hr : D.Forward r) (ha : D.Forward a) (hb : RankColour E F b) (hback : ¬ D.Forward b)
    (hpp : Menu p p r) (hqq : Menu q q r) (hm : Menu p q a) (hm' : Menu p q b) :
    ∀ i j : Bool, ∃ c, D.Forward c ∧ Menu (state p q i) (state p q j) c := by
  intro i j
  cases i <;> cases j
  · exact ⟨r,hr,hqq⟩
  · exact ⟨A.converse s s b,(converse_forward D hb).mpr hback,hm'.swap12⟩
  · exact ⟨a,ha,hm⟩
  · exact ⟨r,hr,hpp⟩


private theorem forward_lt {x y : Point h.upper o}
    (hf : D.Forward (A.colour s s x.val y.val)) :
    @LT.lt _ D.ownerOrder.toLT (Quotient.mk (lowerCut h.upper o E) x) (Quotient.mk (lowerCut h.upper o E) y) :=
  (D.owner_lt x y).mpr ⟨(rank_edge h (D.forward_rank hf) rfl).2,hf⟩

private theorem backward_lt {x y : Point h.upper o} {b : A.Colour s s}
    (hb : RankColour E F b) (hn : ¬ D.Forward b) (hc : A.colour s s x.val y.val = b) :
    @LT.lt _ D.ownerOrder.toLT (Quotient.mk (lowerCut h.upper o E) y) (Quotient.mk (lowerCut h.upper o E) x) := by
  apply forward_lt D
  rw [A.colour_converse,hc]
  exact (converse_forward D hb).mpr hn

/-- Soundness of the actual two-cycle gadgets. All points belong to the
    same upper class; no distinctness of the three terminals is assumed. -/
theorem actual_sound (p q r b : A.Colour s s) (y : X s)
    (hb : RankColour E F b) (hback : ¬ D.Forward b)
    (missing : ¬ Menu p q r)
    (t e₁ e₂ : Fin 3 → Bool)
    (x z₁ b₁ z₂ b₂ : Fin 3 → Point h.upper o)
    (hx : ∀ i, A.colour s s (x i).val y = state p q (t i))
    (hz₁ : ∀ i, A.colour s s (z₁ i).val y = state p q (e₁ i))
    (hz₂ : ∀ i, A.colour s s (z₂ i).val y = state p q (e₂ i))
    (hb₁ : ∀ i, A.colour s s (b₁ i).val y = p)
    (hb₂ : ∀ i, A.colour s s (b₂ i).val y = q)
    (link₁ : ∀ i, A.colour s s (z₁ i).val (x i).val = r)
    (link₂ : ∀ i, A.colour s s (x i).val (z₂ i).val = r)
    (cross₁ : ∀ i, D.Forward (A.colour s s (b₁ i).val (z₁ (next i)).val))
    (cross₂ : ∀ i, D.Forward (A.colour s s (z₂ (next i)).val (b₂ i).val))
    (test₁ : ∀ i, A.colour s s (b₁ i).val (z₁ i).val = r ∨ A.colour s s (b₁ i).val (z₁ i).val = b)
    (test₂ : ∀ i, A.colour s s (z₂ i).val (b₂ i).val = r ∨ A.colour s s (z₂ i).val (b₂ i).val = b) :
    NotAllEqual t := by
  let : LinearOrder (Quotient (lowerCut h.upper o E)) := D.ownerOrder
  let Q (a : Point h.upper o) := Quotient.mk (lowerCut h.upper o E) a
  have hl₁ (i : Fin 3) (he : e₁ i = true) : t i = true := by
    cases ht : t i
    · exact (missing ⟨(z₁ i).val,(x i).val,y,link₁ i,by simpa [state,ht] using hx i,by simpa [state,he] using hz₁ i⟩).elim
    · rfl
  have hl₂ (i : Fin 3) (he : e₂ i = false) : t i = false := by
    cases ht : t i
    · rfl
    · exact (missing ⟨(x i).val,(z₂ i).val,y,link₂ i,by simpa [state,he] using hz₂ i,by simpa [state,ht] using hx i⟩).elim
  have ht₁ (i : Fin 3) (he : e₁ i = false) : Q (z₁ i) < Q (b₁ i) := by
    rcases test₁ i with hc|hc
    · exact (missing ⟨(b₁ i).val,(z₁ i).val,y,hc,by simpa [state,he] using hz₁ i,hb₁ i⟩).elim
    · exact backward_lt D hb hback hc
  have ht₂ (i : Fin 3) (he : e₂ i = true) : Q (b₂ i) < Q (z₂ i) := by
    rcases test₂ i with hc|hc
    · exact (missing ⟨(z₂ i).val,(b₂ i).val,y,hc,hb₂ i,by simpa [state,he] using hz₂ i⟩).elim
    · exact backward_lt D hb hback hc
  obtain ⟨i,hi⟩ := positive_sound t e₁ (fun i => Q (b₁ i)) (fun i => Q (z₁ i)) hl₁
    (fun i => forward_lt D (cross₁ i)) ht₁
  obtain ⟨j,hj⟩ := negative_sound t e₂ (fun i => Q (b₂ i)) (fun i => Q (z₂ i)) hl₂
    (fun i => forward_lt D (cross₂ i)) ht₂
  exact ⟨i,j,by simp [hi,hj]⟩
end Actual
end NspFormalization.RankMenuGadget
