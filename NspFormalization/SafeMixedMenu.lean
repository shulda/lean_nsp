import NspFormalization.SafeGadgetLayout
import NspFormalization.ReversalMoves

namespace NspFormalization.SafeMixedMenu
open CutGeometry RankTransversal RankOrdered RankSigns
open RankMenuGadget (Slot next positive_sound negative_sound)
open RankMenuReduction (Row rep privateRow Link Test Cross PositiveSat rowBit)
open BooleanCode (NotAllEqual)
universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {s t : S}
variable {E F : Setoid (X s)} {h : Adjacent (A := A) E F} {o : X s}

abbrev Menu (p q : A.Colour s t) (r : A.Colour s s) := ReversalMoves.Menu p q r

def state (p q : A.Colour s t) (b : Bool) : A.Colour s t := if b then p else q

section Chart
variable (D : Data h o)
variable (hn : ∀ J : S → Type v, TriangleNormal A J)
variable (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
include hn hh

/-- A finite ordered chart with one shared exterior anchor. Only the
    increasing labels must be supplied. -/
theorem realize_chart {I : Type v} [Finite I] [Nonempty I] [LinearOrder I]
    (state : I → A.Colour s t) (f : I → I → A.Colour s s)
    (stateReal : ∀ i, ∃ (a : X s) (b : X t), A.colour s t a b = state i)
    (hf : ∀ i j, i < j → D.Forward (f i j))
    (hm : ∀ i j, i < j → Menu (state i) (state j) (f i j)) :
    ∃ x : I → X s, ∃ y : X t, (∀ i, A.colour s t (x i) y = state i) ∧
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
  have ht (i j : I) : Menu (state i) (state j) (A.colour s s (x i) (x j)) := by
    rw [hx]; exact menu i j
  obtain ⟨y,hy⟩ := ReversalMoves.attach hn hh x state ht
  refine ⟨x,y,hy,?_⟩
  · intro i j hij
    have hc := (hx i j).trans (hfor _ _ hij)
    exact ⟨hc,rank_edge h (D.forward_rank (hf _ _ hij)) hc⟩

/-- It suffices to choose one permitted forward label independently
    on each increasing pair of row positions. -/
theorem realize_choices {I : Type v} [Finite I] [Nonempty I] [LinearOrder I]
    (state : I → A.Colour s t) (want : I → I → A.Colour s s → Prop)
    (stateReal : ∀ i, ∃ (a : X s) (b : X t), A.colour s t a b = state i)
    (hc : ∀ i j, i < j → ∃ p, D.Forward p ∧ Menu (state i) (state j) p ∧ want i j p) :
    ∃ x : I → X s, ∃ y : X t, (∀ i, A.colour s t (x i) y = state i) ∧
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

section Actual
variable (D : Data h o)

/-- The two admitted mixed signs and the repeated states provide a
    forward label for every ordered pair of Boolean states. -/
theorem default_forward (p q : A.Colour s t) (r a b : A.Colour s s)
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
theorem actual_sound (p q : A.Colour s t) (r b : A.Colour s s) (y : X t)
    (hb : RankColour E F b) (hback : ¬ D.Forward b)
    (missing : ¬ Menu p q r)
    (terminal e₁ e₂ : Fin 3 → Bool)
    (x z₁ b₁ z₂ b₂ : Fin 3 → Point h.upper o)
    (hx : ∀ i, A.colour s t (x i).val y = state p q (terminal i))
    (hz₁ : ∀ i, A.colour s t (z₁ i).val y = state p q (e₁ i))
    (hz₂ : ∀ i, A.colour s t (z₂ i).val y = state p q (e₂ i))
    (hb₁ : ∀ i, A.colour s t (b₁ i).val y = p)
    (hb₂ : ∀ i, A.colour s t (b₂ i).val y = q)
    (link₁ : ∀ i, A.colour s s (z₁ i).val (x i).val = r)
    (link₂ : ∀ i, A.colour s s (x i).val (z₂ i).val = r)
    (cross₁ : ∀ i, D.Forward (A.colour s s (b₁ i).val (z₁ (next i)).val))
    (cross₂ : ∀ i, D.Forward (A.colour s s (z₂ (next i)).val (b₂ i).val))
    (test₁ : ∀ i, A.colour s s (b₁ i).val (z₁ i).val = r ∨ A.colour s s (b₁ i).val (z₁ i).val = b)
    (test₂ : ∀ i, A.colour s s (z₂ i).val (b₂ i).val = r ∨ A.colour s s (z₂ i).val (b₂ i).val = b) :
    NotAllEqual terminal := by
  let : LinearOrder (Quotient (lowerCut h.upper o E)) := D.ownerOrder
  let Q (a : Point h.upper o) := Quotient.mk (lowerCut h.upper o E) a
  have hl₁ (i : Fin 3) (he : e₁ i = true) : terminal i = true := by
    cases ht : terminal i
    · exact (missing ⟨(z₁ i).val,(x i).val,y,link₁ i,by simpa [state,ht] using hx i,by simpa [state,he] using hz₁ i⟩).elim
    · rfl
  have hl₂ (i : Fin 3) (he : e₂ i = false) : terminal i = false := by
    cases ht : terminal i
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
  obtain ⟨i,hi⟩ := positive_sound terminal e₁ (fun i => Q (b₁ i)) (fun i => Q (z₁ i)) hl₁
    (fun i => forward_lt D (cross₁ i)) ht₁
  obtain ⟨j,hj⟩ := negative_sound terminal e₂ (fun i => Q (b₂ i)) (fun i => Q (z₂ i)) hl₂
    (fun i => forward_lt D (cross₂ i)) ht₂
  exact ⟨i,j,by simp [hi,hj]⟩
end Actual

private theorem test_asymm {V K : Type v} {x y : Row V K} (h : Test x y) : ¬ Test y x := by
  rcases h with ⟨k,i,rfl,rfl⟩|⟨k,i,rfl,rfl⟩ <;> simp [Test,privateRow]

private theorem link_not_test {V K : Type v} {cs : K → Fin 3 → V} {x y : Row V K}
    (h : Link cs x y) : ¬ Test x y ∧ ¬ Test y x := by
  rcases h with ⟨k,i,rfl,rfl⟩|⟨k,i,rfl,rfl⟩ <;> simp [Test,privateRow,rep]

section Reduction
variable (D : Data h o)
variable {V K : Type v} (cs : K → Fin 3 → V)
variable (p q : A.Colour s t) (r b : A.Colour s s)

/-- The actual finite constraints of the reduction, with a single shared
    class guard (the row `none`). The exterior anchor is not pinned. -/
def Sat : Prop :=
  ∃ x : Row V K → X s, ∃ y : X t,
    (∀ i, F.r (x none) (x i)) ∧
    (∀ i, A.colour s t (x i) y = p ∨ A.colour s t (x i) y = q) ∧
    (∀ side k i, A.colour s t (x (privateRow side k (true,i))) y = state p q side) ∧
    (∀ i j, Link cs i j → A.colour s s (x i) (x j) = r) ∧
    (∀ i j, Cross i j → D.Forward (A.colour s s (x i) (x j))) ∧
    (∀ i j, Test i j → A.colour s s (x i) (x j) = r ∨ A.colour s s (x i) (x j) = b)

/-- Soundness holds without any distinctness requirement on the terminal
    variables or on their assigned points. -/
theorem sound (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hb : RankColour E F b) (hback : ¬ D.Forward b) (missing : ¬ Menu p q r) :
    Sat D cs p q r b → PositiveSat cs := by
  classical
  rintro ⟨x,y,hclass,hstate,hpin,hlink,hcross,htest⟩
  obtain ⟨g,_,hg⟩ := BinaryExtraction.full_edge_transitive hh s s (x none,x none) (o,o)
    (((A.identity_iff _ _ _).mpr rfl).trans ((A.identity_iff _ _ _).mpr rfl).symm)
  have he : g.forward s (x none) = o := congrArg Prod.fst hg
  let xx (i : Row V K) : Point h.upper o := ofClass h.upper o ⟨g.forward s (x i),by
    rw [← he]
    exact (h.upper _ _ _ _ (g.preserves _ _ _ _)).mpr (hclass i)⟩
  have edge (i j : Row V K) : A.colour s s (xx i).val (xx j).val = A.colour s s (x i) (x j) := g.preserves _ _ _ _
  have spoke (i : Row V K) : A.colour s t (xx i).val (g.forward t y) = A.colour s t (x i) y := g.preserves _ _ _ _
  let bit (i : Row V K) : Bool := if A.colour s t (x i) y = p then true else false
  have bit_eq (i : Row V K) : A.colour s t (xx i).val (g.forward t y) = state p q (bit i) := by
    rw [spoke]
    unfold bit
    split
    · rename_i he; exact he
    · rename_i he; exact (hstate i).resolve_left he
  refine ⟨fun a => bit (rep a),fun k => ?_⟩
  exact actual_sound D p q r b (g.forward t y) hb hback missing
    (fun i => bit (rep (cs k i))) (fun i => bit (privateRow true k (false,i)))
    (fun i => bit (privateRow false k (false,i)))
    (fun i => xx (rep (cs k i)))
    (fun i => xx (privateRow true k (false,i))) (fun i => xx (privateRow true k (true,i)))
    (fun i => xx (privateRow false k (false,i))) (fun i => xx (privateRow false k (true,i)))
    (fun i => bit_eq _) (fun i => bit_eq _) (fun i => bit_eq _)
    (fun i => (spoke _).trans (hpin true k i))
    (fun i => (spoke _).trans (hpin false k i))
    (fun i => (edge _ _).trans (hlink _ _ (Or.inl ⟨k,i,rfl,rfl⟩)))
    (fun i => (edge _ _).trans (hlink _ _ (Or.inr ⟨k,i,rfl,rfl⟩)))
    (fun i => (edge _ _).symm ▸ hcross _ _ (Or.inl ⟨k,i,rfl,rfl⟩))
    (fun i => (edge _ _).symm ▸ hcross _ _ (Or.inr ⟨k,i,rfl,rfl⟩))
    (fun i => (edge _ _).symm ▸ htest _ _ (Or.inl ⟨k,i,rfl,rfl⟩))
    (fun i => (edge _ _).symm ▸ htest _ _ (Or.inr ⟨k,i,rfl,rfl⟩))

private theorem equal_menu {σ : V → Bool} {i j : Row V K}
    (he : rowBit cs σ i = rowBit cs σ j) {c : A.Colour s s}
    (hpp : Menu p p c) (hqq : Menu q q c) : Menu (state p q (rowBit cs σ i)) (state p q (rowBit cs σ j)) c := by
  rw [he]
  cases rowBit cs σ j
  · exact hqq
  · exact hpp

private theorem link_bit {σ : V → Bool} {i j : Row V K} (hl : Link cs i j) :
    rowBit cs σ i = rowBit cs σ j := by
  rcases hl with ⟨k,t,rfl,rfl⟩|⟨k,t,rfl,rfl⟩ <;> rfl

private theorem reverse_test_menu {σ : V → Bool} {i j : Row V K}
    (ht : Test j i) (hne : rowBit cs σ i ≠ rowBit cs σ j)
    (hm : Menu p q b) : Menu (state p q (rowBit cs σ i)) (state p q (rowBit cs σ j)) (A.converse s s b) := by
  rcases ht with ⟨k,t,rfl,rfl⟩|⟨k,t,rfl,rfl⟩
  · change Menu (state p q (σ (cs k t))) p (A.converse s s b)
    change σ (cs k t) ≠ true at hne
    cases he : σ (cs k t)
    · exact hm.swap12
    · exact (hne he).elim
  · change Menu q (state p q (σ (cs k t))) (A.converse s s b)
    change false ≠ σ (cs k t) at hne
    cases he : σ (cs k t)
    · exact (hne he.symm).elim
    · exact hm.swap12

/-- Completeness of the direct reduction: all shared representatives and
    all private rows are chosen together. There is no prescribed real
    representative and no requirement of distinct terminal names. -/
theorem complete [Finite V] [Finite K]
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (a : A.Colour s s) (hr : D.Forward r) (ha : D.Forward a)
    (hb : RankColour E F b) (hback : ¬ D.Forward b)
    (realP : ∃ (x : X s) (y : X t), A.colour s t x y = p) (realQ : ∃ (x : X s) (y : X t), A.colour s t x y = q)
    (hpp : Menu p p r) (hqq : Menu q q r)
    (hm : Menu p q a) (hm' : Menu p q b) :
    PositiveSat cs → Sat D cs p q r b := by
  classical
  rintro ⟨σ,hσ⟩
  obtain ⟨O,hlink,hcross,htest⟩ := SafeGadgetLayout.exists_layout cs σ hσ
  let : Nonempty (Row V K) := ⟨none⟩
  let : LinearOrder (Row V K) := O
  let bits := rowBit cs σ
  let want (i j : Row V K) (c : A.Colour s s) := D.Forward c ∧
    (Link cs i j → c = r) ∧
    (Test i j → c = r ∨ c = b) ∧
    (Test j i → A.converse s s c = r ∨ A.converse s s c = b)
  have hcv : A.converse s s (A.converse s s b) = b := by
    obtain ⟨u,v,huv,_,_⟩ := hb
    exact DiagramGlue.converse_twice ⟨u,v,huv⟩
  have hchoice (i j : Row V K) (hij : i < j) :
      ∃ c, D.Forward c ∧ Menu (state p q (bits i)) (state p q (bits j)) c ∧ want i j c := by
    by_cases hl : Link cs i j
    · have hnot := link_not_test hl
      refine ⟨r,hr,equal_menu cs p q (link_bit cs hl) hpp hqq,
        hr,fun _ => rfl,fun _ => Or.inl rfl,fun ht => (hnot.2 ht).elim⟩
    · by_cases ht : Test i j
      · have he := (htest i j ht).mp hij
        exact ⟨r,hr,equal_menu cs p q he hpp hqq,hr,
          fun hl' => (hl hl').elim,fun _ => Or.inl rfl,fun hrev => (test_asymm ht hrev).elim⟩
      · by_cases hrev : Test j i
        · have hf := (converse_forward D hb).mpr hback
          have hne : rowBit cs σ i ≠ rowBit cs σ j := by
            intro he
            exact (lt_asymm hij) ((htest j i hrev).mpr he.symm)
          exact ⟨A.converse s s b,hf,reverse_test_menu cs p q b hrev hne hm',hf,
            fun hl' => (hl hl').elim,fun ht' => (ht ht').elim,fun _ => Or.inr hcv⟩
        · obtain ⟨c,hc,hm⟩ := default_forward D p q r a b hr ha hb hback
            hpp hqq hm hm' (bits i) (bits j)
          exact ⟨c,hc,hm,hc,fun h => (hl h).elim,fun h => (ht h).elim,fun h => (hrev h).elim⟩
  have hreal (i : Row V K) : ∃ (x : X s) (y : X t), A.colour s t x y = state p q (bits i) := by
    cases bits i
    · exact realQ
    · exact realP
  obtain ⟨x,y,hstate,hrow⟩ := realize_choices D hn hh (fun i => state p q (bits i)) want hreal hchoice
  refine ⟨x,y,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rcases lt_trichotomy (none : Row V K) i with hi|he|hi
    · exact (hrow _ _ hi).2.1
    · rw [← he]
    · exact F.iseqv.symm (hrow _ _ hi).2.1
  · intro i
    rw [hstate]
    cases bits i
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro side k i
    exact hstate _
  · intro i j hl
    exact (hrow i j (hlink i j hl)).1.2.1 hl
  · intro i j hc
    exact (hrow i j (hcross i j hc)).1.1
  · intro i j ht
    have hne : i ≠ j := by
      intro he; subst j; exact test_asymm ht ht
    rcases lt_or_gt_of_ne hne with hij|hji
    · exact (hrow i j hij).1.2.2.1 ht
    · rw [A.colour_converse s s (x j) (x i)]
      exact (hrow j i hji).1.2.2.2 ht

/-- Exact satisfiability equivalence of the finite direct reduction. -/
theorem correct [Finite V] [Finite K]
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (a : A.Colour s s) (hr : D.Forward r) (ha : D.Forward a)
    (hb : RankColour E F b) (hback : ¬ D.Forward b)
    (realP : ∃ (x : X s) (y : X t), A.colour s t x y = p) (realQ : ∃ (x : X s) (y : X t), A.colour s t x y = q)
    (hpp : Menu p p r) (hqq : Menu q q r)
    (hm : Menu p q a) (hm' : Menu p q b) (missing : ¬ Menu p q r) :
    Sat D cs p q r b ↔ PositiveSat cs :=
  ⟨sound D cs p q r b hh hb hback missing,
   complete D cs p q r b hn hh a hr ha hb hback realP realQ hpp hqq hm hm'⟩

end Reduction
end NspFormalization.SafeMixedMenu
