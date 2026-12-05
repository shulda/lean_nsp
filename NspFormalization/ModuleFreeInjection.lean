import NspFormalization.ModuleDecomposition
import NspFormalization.CoordinateInjection

namespace NspFormalization.ModuleFreeInjection
open BinaryExtraction CutGeometry CoordinateCharts ArityReduction SignedWalks RecurrentSeparation
open StrongModules ModuleDecomposition CoordinateCharts.Coordinate
universe v w
variable {α : Type v} {A : Palette Unit (fun _ => α)}

/-- A binary operation on the one real carrier. -/
abbrev liftOp {n : Nat} (f : (Fin n → α) → α) : Operation (fun _ : Unit => α) n := fun _ => f

def GoodInjection (A : Palette Unit (fun _ => α)) : Prop :=
  ∃ f : Operation (fun _ : Unit => α) 2,
    ListPreserving A f ∧ Canonical A f ∧ Function.Injective (f ())

theorem pair_align (hh : ∀ L : Unit → Type v, ExtendsFiniteIsomorphisms A L) :
    PairAlign (A.colour () ()) := by
  intro a b c d h
  obtain ⟨g,_,hg⟩ := full_edge_transitive hh () () (a,b) (c,d) h
  exact ⟨⟨g.forward (),g.backward (),g.backward_forward (),g.forward_backward ()⟩,
    congrArg Prod.fst hg,congrArg Prod.snd hg,g.preserves () ()⟩

theorem point_align (hh : ∀ L : Unit → Type v, ExtendsFiniteIsomorphisms A L) :
    PointAlign (A.colour () ()) :=
  PointAlign.of_pair (pair_align hh) (fun x y => ((A.identity_iff () x x).mpr rfl).trans
    ((A.identity_iff () y y).mpr rfl).symm)

/-- If every real list operation is essentially unary, the real equality
    code already pp-defines NAE. -/
noncomputable def eqCode (a b : α) (hab : a ≠ b) : BooleanCode (fun _ : Unit => α) (RealPair.{0,v} ()) where
  domain _ := True
  bit t := by classical exact decide (firstEntry t ≠ secondEntry t)
  onto k := by
    classical
    cases k
    · refine ⟨pairAssignment (a,a),trivial,?_⟩
      change decide (a ≠ a) = false
      simp
    · refine ⟨pairAssignment (a,b),trivial,?_⟩
      change decide (a ≠ b) = true
      simp [hab]

theorem essential_or_obstruction [Countable α] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : Unit → Type v, ExtendsFiniteIsomorphisms A L) (a b : α) (hab : a ≠ b) :
    (∃ n, 0 < n ∧ ∃ f : Operation (fun _ : Unit => α) n, ListPreserving A f ∧ ¬ EssentiallyUnary (f ())) ∨
    HasNAEObstruction A := by
  classical
  by_cases h : ∃ n, 0 < n ∧ ∃ f : Operation (fun _ : Unit => α) n, ListPreserving A f ∧ ¬ EssentiallyUnary (f ())
  · exact Or.inl h
  · right
    let C := eqCode a b hab
    let g := emptyFrame (fun _ : Unit => α)
    have hJ : FiniteFamily (fun _ : Unit => PEmpty.{v+1}) := ⟨[],fun p => PEmpty.elim p.2⟩
    have hV : FiniteFamily (RealPair.{0,v} ()) := pairSlots_finite () ()
    refine ⟨_,_,g,hJ,hV,C,?_⟩
    apply C.nae_pp g hJ hV hh (relocates_of_homogeneous hh)
    · intro e _ t _
      refine ⟨trivial,?_⟩
      change decide (e.forward () (firstEntry t) ≠ e.forward () (secondEntry t)) =
        decide (firstEntry t ≠ secondEntry t)
      have he : e.forward () (firstEntry t) = e.forward () (secondEntry t) ↔ firstEntry t = secondEntry t :=
        ⟨fun h => by simpa only [e.backward_forward] using congrArg (e.backward ()) h,congrArg (e.forward ())⟩
      simp only [ne_eq,he]
    · intro n hn f _ hf
      have he : EssentiallyUnary (f ()) := by
        by_contra he
        exact h ⟨n,hn,f,hf,he⟩
      obtain ⟨i,hi⟩ := he
      refine ⟨i,fun ts _ => ⟨trivial,?_⟩⟩
      change decide (f () (fun r => firstEntry (ts r)) ≠ f () (fun r => secondEntry (ts r))) =
        decide (firstEntry (ts i) ≠ secondEntry (ts i))
      simp only [ne_eq,essential_eq_iff hf i hi]

/-- Weak connectedness for a directed orbital, allowing arbitrary signed walks. -/
def weakSetoid (R : Digraph α) : Setoid α where
  r x y := ∃ k, Signed R x y k
  iseqv := ⟨fun x => ⟨0,Signed.refl x⟩,fun ⟨k,h⟩ => ⟨-k,h.symm⟩,
    fun ⟨k,h⟩ ⟨l,g⟩ => ⟨k+l,h.trans g⟩⟩

theorem weak_invariant (ha : PairAlign (A.colour () ())) (p : A.Colour () ()) :
    ColourInvariant (A.colour () ()) (weakSetoid (orbital A () p)) := by
  intro a b c d h
  have move (x y z w : α) (hc : A.colour () () x y = A.colour () () z w)
      (hw : (weakSetoid (orbital A () p)).r x y) : (weakSetoid (orbital A () p)).r z w := by
    obtain ⟨e,ex,ey,ec⟩ := ha _ _ _ _ hc
    obtain ⟨k,hk⟩ := hw
    refine ⟨k,?_⟩
    have h := hk.map e (R' := orbital A () p) (fun a b hab => (ec a b).trans hab)
    rwa [ex,ey] at h
  exact ⟨move a b c d h,move c d a b h.symm⟩

/-- Comparability of actual invariant cuts forces at least one weakly
    connected diversity orbital. There is no recurrence assumption. -/
theorem exists_connected [Finite (A.Colour () ())]
    (hfree : CutChain.ObstructionFree A) (ha : PairAlign (A.colour () ()))
    (hp : PointAlign (A.colour () ())) (a b : α) (hne : a ≠ b) :
    ∃ p : A.Colour () (), (∃ x y, orbital A () p x y) ∧ Connected (orbital A () p) := by
  classical
  let E (p : A.Colour () ()) := weakSetoid (orbital A () p)
  have dom (cs : List (A.Colour () ())) : ∃ p, ∀ q ∈ cs, Refines (E q) (E p) := by
    induction cs with
    | nil => exact ⟨A.identity (),by simp⟩
    | cons c cs ih =>
      obtain ⟨p,hp'⟩ := ih
      rcases CutChain.comparable hfree (E c) (E p) (weak_invariant ha c) (weak_invariant ha p) hp with h|h
      · refine ⟨p,?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl|hq
        · exact h
        · exact hp' q hq
      · refine ⟨c,?_⟩
        intro q hq x y he
        rcases List.mem_cons.mp hq with rfl|hq
        · exact he
        · exact h x y (hp' q hq x y he)
  let : Fintype (A.Colour () ()) := Fintype.ofFinite _
  obtain ⟨p,hp'⟩ := dom (Finset.univ.toList)
  have hc : Connected (orbital A () p) := fun x y => hp' (A.colour () () x y) (by simp) x y
    ⟨1,Signed.edge rfl⟩
  refine ⟨p,?_,hc⟩
  by_contra hnone
  have eq {x y : α} {bs : List Bool} (h : Walk (orbital A () p) x bs y) : x = y := by
    induction h with
    | nil => rfl
    | @cons x y z k ks he _ ih =>
      exfalso
      cases k
      · exact hnone ⟨y,x,he⟩
      · exact hnone ⟨x,y,he⟩
  obtain ⟨_,bs,hw,_⟩ := hc a b
  exact hne (eq hw)

/-- No finite sections implies in particular no nontrivial finite-index cut. -/
theorem noFiniteQuotients (hn : NoFiniteSections A) (o : α)
    (F : Setoid α) (hF : ColourInvariant (A.colour () ()) F) (hf : Finite (Quotient F)) :
    ∀ x y, F.r x y := by
  let U : Setoid α := ⟨fun _ _ => True,⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩⟩
  let map : Quotient (restrictedSetoid F U o) → Quotient F := Quotient.map Subtype.val (fun _ _ h => h)
  have hi : Function.Injective map := by
    intro q r
    induction q using Quotient.inductionOn with
    | _ a =>
      induction r using Quotient.inductionOn with
      | _ b =>
        intro h
        apply Quotient.sound
        change F.r a.val b.val
        exact Quotient.exact (show Quotient.mk F a.val = Quotient.mk F b.val from h)
  have hfin : Finite (Quotient (restrictedSetoid F U o)) := Finite.of_injective map hi
  exact fun x y => hn F U hF (fun _ _ _ _ _ => Iff.rfl) (fun _ _ _ => trivial) o hfin ⟨x,trivial⟩ ⟨y,trivial⟩

/-- The nonhardness obstruction and the balanced-walk arity reduction give
    a genuine essential binary operation on the whole one-sort action. -/
theorem essential_binary_of_nonhard [Countable α] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : Unit → Type v, ExtendsFiniteIsomorphisms A L)
    (hfree : CutChain.ObstructionFree A) (hn : NoFiniteSections A) (a b : α) (hne : a ≠ b) :
    ∃ f : Operation (fun _ : Unit => α) 2, ListPreserving A f ∧ ¬ EssentiallyUnary (f ()) := by
  let : Finite (A.Colour () ()) := inferInstance
  have hpa := pair_align hh
  have hpt := point_align hh
  obtain ⟨p,⟨x,y,hxy⟩,hc⟩ := exists_connected hfree hpa hpt a b hne
  let C (n : Nat) (f : Op α n) := ListPreserving A (liftOp f)
  let R := orbital A () p
  have hpair (a b c d : α) (he : A.colour () () a b = A.colour () () c d) :
      ∃ e : α ≃ α, e a = c ∧ e b = d ∧ ∀ z w, R z w ↔ R (e z) (e w) := by
    obtain ⟨e,ea,eb,he⟩ := hpa _ _ _ _ he
    exact ⟨e,ea,eb,fun z w => by change A.colour () () z w = p ↔ A.colour () () (e z) (e w) = p; rw [he]⟩
  have hnext (z : α) : ∃ w, R z w := by
    obtain ⟨e,he,hcol⟩ := hpt x z
    exact ⟨e y,by change A.colour () () z (e y) = p; rw [← he,hcol]; exact hxy⟩
  have hprev (z : α) : ∃ w, R w z := by
    obtain ⟨e,he,hcol⟩ := hpt y z
    exact ⟨e x,by change A.colour () () (e x) z = p; rw [← he,hcol]; exact hxy⟩
  have hminor : BinaryMinorClosed C := by
    intro n f hf which gs hgs
    change ListPreserving A (liftOp (fun x => f (fun i => gs i (x (which i)))))
    exact compose_preserves hf (fun i => compose_preserves (hgs i) (fun _ => projection_preserves (which i)))
  have halign : EdgeAlign C R := by
    intro a b c d ha hb
    obtain ⟨e,ea,eb,hcol⟩ := hpa a b c d (ha.trans hb.symm)
    refine ⟨e,?_,ea,eb⟩
    intro q
    rcases q with ⟨⟨s,u⟩,⟨t,v⟩⟩
    cases s; cases t
    exact ⟨0,hcol (u 0) (v 0)⟩
  obtain ⟨n,hpos,f,hf,he⟩ := (essential_or_obstruction hh a b hne).resolve_right hfree.noNAE
  have hfe : liftOp (f ()) = f := by funext s z; cases s; rfl
  obtain ⟨g,hg,hge⟩ := essential_binary (C := C) (R := R) (A.colour () ()) hpair
    (noFiniteQuotients hn a) hc hnext hprev hminor halign ⟨n,hpos,f (),hfe ▸ hf,he⟩
  exact ⟨liftOp g,hg,hge⟩

/-- A section which preserves colour on distinct outputs has module fibres. -/
theorem fibre_module {g : α → α}
    (hg : ∀ x y, g x ≠ g y → A.colour () () (g x) (g y) = A.colour () () x y) (a : α) :
    Module (A.colour () ()) {x | g x = a} := by
  intro x y hx hy z hz
  change g x = a at hx
  change g y = a at hy
  change g z ≠ a at hz
  have hxy := hx.trans hy.symm
  have hxz : g x ≠ g z := fun h => hz (h.symm.trans hx)
  have hyz : g y ≠ g z := fun h => hz (h.symm.trans hy)
  exact ⟨(hg x z hxz).symm.trans (hxy ▸ hg y z hyz),
    (hg z x hxz.symm).symm.trans (hxy ▸ hg z y hyz.symm)⟩

theorem section_dichotomy {g : α → α}
    (hmod : TrivialProperModules (A.colour () ()))
    (hg : ∀ x y, g x ≠ g y → A.colour () () (g x) (g y) = A.colour () () x y) :
    Function.Injective g ∨ ∀ x y, g x = g y := by
  classical
  by_cases hi : Function.Injective g
  · exact Or.inl hi
  · right
    obtain ⟨a,b,he,hne⟩ := Function.not_injective_iff.mp hi
    have hall (z : α) : g z = g a := by
      by_contra hz
      exact hne (hmod _ (fibre_module hg (g a)) ⟨z,hz⟩ a b rfl he.symm)
    exact fun x y => (hall x).trans (hall y).symm

theorem left_section {f : Operation (fun _ : Unit => α) 2} (hf : ListPreserving A f)
    (hmod : TrivialProperModules (A.colour () ())) (b : α) :
    Function.Injective (fun a => f () (two a b)) ∨ ∀ a a', f () (two a b) = f () (two a' b) := by
  apply section_dichotomy hmod
  intro x y hn
  rcases output_choice hf (s := ()) (t := ()) (x,y) (b,b) with h|h
  · exact h
  · exact (hn ((A.identity_iff () _ _).mp (h.trans ((A.identity_iff () b b).mpr rfl)))).elim

theorem right_section {f : Operation (fun _ : Unit => α) 2} (hf : ListPreserving A f)
    (hmod : TrivialProperModules (A.colour () ())) (a : α) :
    Function.Injective (fun b => f () (two a b)) ∨ ∀ b b', f () (two a b) = f () (two a b') := by
  apply section_dichotomy hmod
  intro x y hn
  rcases output_choice hf (s := ()) (t := ()) (a,a) (x,y) with h|h
  · exact (hn ((A.identity_iff () _ _).mp (h.trans ((A.identity_iff () a a).mpr rfl)))).elim
  · exact h

private def idRelabelling (A : Palette Unit (fun _ => α)) : Relabelling A where
  forward _ := id
  backward _ := id
  backward_forward _ _ := rfl
  forward_backward _ _ := rfl
  preserves _ _ _ _ := rfl

/-- Module-free sections and an essential binary operation pass any pair of
    opposite line tests, without a recurrence assumption. -/
theorem compatible_module_free (hh : (full A).EdgeTransitive)
    (hmod : TrivialProperModules (A.colour () ()))
    {f : Operation (fun _ : Unit => α) 2} (hf : ListPreserving A f) (he : ¬ EssentiallyUnary (f ()))
    (a a' b c d d' : α) (ha : a ≠ a') (hd : d ≠ d') : OppositeCompatible (full A) () a a' b c d d' := by
  classical
  have hor : ∃ b, Function.Injective (fun a => f () (two a b)) := by
    by_contra h
    apply he
    refine ⟨1,fun x y hxy => ?_⟩
    rw [← two_eta x,← two_eta y,hxy]
    exact (left_section hf hmod (y 1)).resolve_left (fun hn => h ⟨_,hn⟩) _ _
  have vert : ∃ a, Function.Injective (fun b => f () (two a b)) := by
    by_contra h
    apply he
    refine ⟨0,fun x y hxy => ?_⟩
    rw [← two_eta x,← two_eta y,hxy]
    exact (right_section hf hmod (y 0)).resolve_left (fun hn => h ⟨_,hn⟩) _ _
  have all_one : (∀ b, Function.Injective (fun a => f () (two a b))) ∨
      (∀ a, Function.Injective (fun b => f () (two a b))) := by
    by_contra h
    push Not at h
    obtain ⟨⟨b₀,hb⟩,⟨a₀,hna⟩⟩ := h
    have hb' := (left_section hf hmod b₀).resolve_left hb
    have ha' := (right_section hf hmod a₀).resolve_left hna
    have other (z : α) : ∃ w, z ≠ w := by
      by_cases hz : z = a'
      · exact ⟨a,by rwa [hz,ne_comm]⟩
      · exact ⟨a',hz⟩
    obtain ⟨x,hx⟩ := other a₀
    obtain ⟨y,hy⟩ := other b₀
    exact separates_of_both hf () (two x b₀) (two a₀ y) (by simpa using hx.symm) (by simpa using hy)
      ((hb' x a₀).trans (ha' b₀ y))
  have fullhf := (full_allowed f).mpr hf
  rcases all_one with hL|hR
  · obtain ⟨c₀,hc₀⟩ := vert
    obtain ⟨g,hg,hge⟩ := hh () () (c,c) (c₀,c₀)
      (((A.identity_iff () c c).mpr rfl).trans ((A.identity_iff () c₀ c₀).mpr rfl).symm)
    have hc : g.forward () c = c₀ := congrArg Prod.fst hge
    let i := idRelabelling A
    refine ⟨precompose f g i,precompose_allowed (full A) f fullhf g i hg (fun _ x => PEmpty.elim x),?_,?_⟩
    · simp only [precompose_eval]
      apply fun heq => ha ?_
      have h := hL (i.forward () b) heq
      simpa only [g.backward_forward] using congrArg (g.backward ()) h
    · simp only [precompose_eval,hc]
      exact fun heq => hd (hc₀ heq)
  · obtain ⟨b₀,hb₀⟩ := hor
    obtain ⟨g,hg,hge⟩ := hh () () (b,b) (b₀,b₀)
      (((A.identity_iff () b b).mpr rfl).trans ((A.identity_iff () b₀ b₀).mpr rfl).symm)
    have hb : g.forward () b = b₀ := congrArg Prod.fst hge
    let i := idRelabelling A
    refine ⟨precompose f i g,precompose_allowed (full A) f fullhf i g (fun _ x => PEmpty.elim x) hg,?_,?_⟩
    · simp only [precompose_eval,hb]
      exact fun heq => ha (hb₀ heq)
    · simp only [precompose_eval]
      intro heq
      have h := hR (i.forward () c) heq
      exact hd (by simpa only [g.backward_forward] using congrArg (g.backward ()) h)

theorem module_free_injection [Countable α] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : Unit → Type v, ExtendsFiniteIsomorphisms A L)
    (hmod : TrivialProperModules (A.colour () ())) (hfree : CutChain.ObstructionFree A)
    (hn : NoFiniteSections A) (a b : α) (hne : a ≠ b) : GoodInjection A := by
  obtain ⟨f,hf,he⟩ := essential_binary_of_nonhard hh hfree hn a b hne
  have hfull := full_edge_transitive hh
  obtain ⟨g,hg,hcan,hL,hR⟩ := canonical_separation (full A) () hfull (full_compact hh) (fun _ => True)
    (fun a a' b c d d' ha hd _ _ => compatible_module_free hfull hmod hf he a a' b c d d' ha hd)
  have hp := (full_allowed g).mp hg
  refine ⟨g,hp,hcan,injective_of_lines hp (fun _ => True) ?_ () trivial⟩
  constructor
  · intro s; cases s; exact hL
  · intro s; cases s; intro a b c hn ht; exact hR c a b hn ht

/-- The lexicographic colour choice: use the first coordinate that differs,
    and use the identity colour if both coordinates agree. -/
noncomputable def lexTarget (A : Palette Unit (fun _ => α)) (x y : Fin 2 → α) : A.Colour () () := by
  classical
  exact if x 0 = y 0 then A.colour () () (x 1) (y 1) else A.colour () () (x 0) (y 0)

noncomputable def lexChoice (A : Palette Unit (fun _ => α)) (a b : A.Colour () ()) : A.Colour () () := by
  classical
  exact if a = A.identity () then b else a

theorem lexTarget_colours (x y : Fin 2 → α) : lexTarget A x y =
    lexChoice A (A.colour () () (x 0) (y 0)) (A.colour () () (x 1) (y 1)) := by
  classical
  by_cases h : x 0 = y 0
  · rw [lexTarget,lexChoice,ite_eq_left h,ite_eq_left ((A.identity_iff () _ _).mpr h)]
  · rw [lexTarget,lexChoice,ite_eq_right h,ite_eq_right (fun he => h ((A.identity_iff () _ _).mp he))]

theorem lexTarget_identity (x y : Fin 2 → α) : lexTarget A x y = A.identity () ↔ x = y := by
  classical
  by_cases h : x 0 = y 0
  · rw [lexTarget,ite_eq_left h,A.identity_iff]
    constructor
    · intro he
      funext i; rcases fin2_cases i with rfl|rfl <;> assumption
    · intro he; rw [he]
  · rw [lexTarget,ite_eq_right h,A.identity_iff]
    exact ⟨fun he => (h he).elim,fun he => (h (congrFun he 0)).elim⟩

theorem lex_good {f : Operation (fun _ : Unit => α) 2}
    (hf : ∀ x y, A.colour () () (f () x) (f () y) = lexTarget A x y) :
    ListPreserving A f ∧ Canonical A f ∧ Function.Injective (f ()) := by
  classical
  refine ⟨?_,?_,?_⟩
  · rintro ⟨⟨s,x⟩,⟨t,y⟩⟩
    cases s; cases t
    by_cases h : x 0 = y 0
    · exact ⟨1,by simpa only [lexTarget,ite_eq_left h] using hf x y⟩
    · exact ⟨0,by simpa only [lexTarget,ite_eq_right h] using hf x y⟩
  · intro s t e d e' d' he hd
    cases s; cases t
    change A.colour () () (f () (two e.1 d.1)) (f () (two e.2 d.2)) =
      A.colour () () (f () (two e'.1 d'.1)) (f () (two e'.2 d'.2))
    rw [hf,hf,lexTarget_colours,lexTarget_colours]
    simp only [two_zero,two_one]
    change A.colour () () e.1 e.2 = A.colour () () e'.1 e'.2 at he
    change A.colour () () d.1 d.2 = A.colour () () d'.1 d'.2 at hd
    rw [he,hd]
  · intro x y he
    exact (lexTarget_identity x y).mp ((hf x y).symm.trans ((A.identity_iff () _ _).mpr he))

/-- On a pure set every injection is a lexicographic colour operation. -/
theorem pure_set_injection [Countable α] [Infinite α]
    (hs : PureSet (A.colour () ())) : GoodInjection A := by
  classical
  obtain ⟨r,hr⟩ := hs
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat (Fin 2 → α)
  let f : Operation (fun _ : Unit => α) 2 := liftOp (fun x => Infinite.natEmbedding α (g x))
  have hi : Function.Injective (f ()) := (Infinite.natEmbedding α).injective.comp hg
  refine ⟨f,lex_good ?_⟩
  intro x y
  by_cases he : x = y
  · subst y
    exact ((A.identity_iff () _ _).mpr rfl).trans ((lexTarget_identity x x).mpr rfl).symm
  · have hout := hr _ _ (fun h => he (hi h))
    rw [hout]
    by_cases h0 : x 0 = y 0
    · have h1 : x 1 ≠ y 1 := fun h => he (funext fun i => by rcases fin2_cases i with rfl|rfl <;> assumption)
      simp only [lexTarget,ite_eq_left h0,hr _ _ h1]
    · simp only [lexTarget,ite_eq_right h0,hr _ _ h0]

section LexOrder
variable (lt : α → α → Prop)

def LexLT (x y : Fin 2 → α) : Prop := lt (x 0) (y 0) ∨ (x 0 = y 0 ∧ lt (x 1) (y 1))

theorem lex_irrefl (hi : ∀ a, ¬ lt a a) (x : Fin 2 → α) : ¬ LexLT lt x x := by
  rintro (h|⟨_,h⟩) <;> exact hi _ h

theorem lex_trans (ht : ∀ a b c, lt a b → lt b c → lt a c) {x y z : Fin 2 → α}
    (hxy : LexLT lt x y) (hyz : LexLT lt y z) : LexLT lt x z := by
  rcases hxy with h|⟨h,h'⟩ <;> rcases hyz with g|⟨g,g'⟩
  · exact Or.inl (ht _ _ _ h g)
  · exact Or.inl (g ▸ h)
  · exact Or.inl (h ▸ g)
  · exact Or.inr ⟨h.trans g,ht _ _ _ h' g'⟩

theorem lex_total (ht : ∀ a b, a ≠ b → lt a b ∨ lt b a) {x y : Fin 2 → α}
    (hne : x ≠ y) : LexLT lt x y ∨ LexLT lt y x := by
  classical
  by_cases h0 : x 0 = y 0
  · have h1 : x 1 ≠ y 1 := fun h => hne (funext fun i => by rcases fin2_cases i with rfl|rfl <;> assumption)
    rcases ht _ _ h1 with h|h
    · exact Or.inl (Or.inr ⟨h0,h⟩)
    · exact Or.inr (Or.inr ⟨h0.symm,h⟩)
  · rcases ht _ _ h0 with h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)

/-- A finite rank by the set of preceding inputs suffices for all finite
    tests; no effective dense-order embedding is required. -/
noncomputable def lexRank (U : Finset (Fin 2 → α)) (x : Fin 2 → α) : Nat := by
  classical
  exact (U.filter fun y => LexLT lt y x).card

theorem rank_strict (hi : ∀ a, ¬ lt a a) (ht : ∀ a b c, lt a b → lt b c → lt a c)
    (U : Finset (Fin 2 → α)) {x y : Fin 2 → α} (hx : x ∈ U) (hxy : LexLT lt x y) :
    lexRank lt U x < lexRank lt U y := by
  classical
  unfold lexRank
  apply Finset.card_lt_card
  have hs : (U.filter fun z => LexLT lt z x) ⊆ U.filter fun z => LexLT lt z y := by
    intro z hz
    obtain ⟨hzU,hzx⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hzU,lex_trans lt ht hzx hxy⟩
  exact (Finset.ssubset_iff_of_subset hs).mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hxy⟩,
    fun h => lex_irrefl lt hi x (Finset.mem_filter.mp h).2⟩

/-- Increasing finite ranks can be realized using a single infinite
    ascending chain, obtained from the absence of a maximum. -/
theorem exists_chain (ht : ∀ a b c, lt a b → lt b c → lt a c) (a : α)
    (hn : ∀ x, ∃ y, lt x y) : ∃ f : Nat → α, ∀ n m, n < m → lt (f n) (f m) := by
  classical
  let next (x : α) := Classical.choose (hn x)
  let chain : Nat → α := Nat.rec a (fun _ x => next x)
  have step (n : Nat) : lt (chain n) (chain (n+1)) := Classical.choose_spec (hn (chain n))
  refine ⟨chain,?_⟩
  intro n m hnm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases he : n = m
    · subst n; exact step m
    · exact ht _ _ _ (ih (by omega)) (step m)

end LexOrder

/-- Exact lexicographic pair colour on the two directed pure-order colours. -/
theorem lexTarget_order (lt : α → α → Prop) {r s : A.Colour () ()}
    (hi : ∀ x, ¬ lt x x)
    (hc : ∀ x y, lt x y → A.colour () () x y = r ∧ A.colour () () y x = s)
    {x y : Fin 2 → α} (h : LexLT lt x y) : lexTarget A x y = r ∧ lexTarget A y x = s := by
  classical
  rcases h with h|⟨h0,h1⟩
  · have hne : x 0 ≠ y 0 := fun he => hi _ (he ▸ h)
    simpa only [lexTarget,ite_eq_right hne,ite_eq_right hne.symm] using hc _ _ h
  · simpa only [lexTarget,ite_eq_left h0,ite_eq_left h0.symm] using hc _ _ h1

/-- The pure-order case follows from actual finite lexicographic diagrams
    and the existing countable compactness theorem. -/
theorem pure_order_injection [Countable α] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : Unit → Type v, ExtendsFiniteIsomorphisms A L)
    (hs : PureOrder (A.colour () ())) (a b : α) (hab : a ≠ b) : GoodInjection A := by
  classical
  obtain ⟨r,s,hrs,lt,hi,ht,htot,hcol⟩ := hs
  have hdir (x y : α) (hne : x ≠ y) (he : A.colour () () x y = r) : lt x y := by
    rcases htot _ _ hne with h|h
    · exact h
    · exact (hrs (he.symm.trans (hcol _ _ h).2)).elim
  obtain ⟨x,y,hxy⟩ : ∃ x y, lt x y := (htot a b hab).elim (fun h => ⟨a,b,h⟩) (fun h => ⟨b,a,h⟩)
  have hnext (z : α) : ∃ w, lt z w := by
    obtain ⟨e,he,hc⟩ := point_align hh x z
    refine ⟨e y,hdir _ _ ?_ ?_⟩
    · intro heq
      exact hi x ((e.injective (he.trans heq)) ▸ hxy)
    · rw [← he,hc]; exact (hcol _ _ hxy).1
  obtain ⟨chain,hchain⟩ := exists_chain lt ht a hnext
  let g := emptyFrame (fun _ : Unit => α)
  have hJ : FiniteFamily (fun _ : Unit => PEmpty.{v+1}) := ⟨[],fun p => PEmpty.elim p.2⟩
  let C (p : EvalPair (fun _ : Unit => α) 2) : FiniteCondition A (Power (fun _ : Unit => α) 2) := {
    support := [p.1,p.2]
    test := fun f => A.colour p.1.1 p.2.1 (f p.1.1 p.1.2) (f p.2.1 p.2.2) = lexTarget A p.1.2 p.2.2
    invariant := by
      intro f g h hf
      exact (h p.1.1 p.2.1 p.1.2 p.2.2 (by simp) (by simp)).symm.trans hf }
  have sat (qs : List (EvalPair (fun _ : Unit => α) 2)) :
      ∃ f : Operation (fun _ : Unit => α) 2, Pins g f ∧ ∀ p ∈ qs, (C p).test f := by
    let U : Finset (Fin 2 → α) := (qs.flatMap fun p => [p.1.2,p.2.2]).toFinset
    let f : Operation (fun _ : Unit => α) 2 := liftOp (fun t => chain (lexRank lt U t))
    refine ⟨f,fun _ x => PEmpty.elim x,?_⟩
    rintro ⟨⟨u,x⟩,⟨v,y⟩⟩ hp
    cases u; cases v
    have hx : x ∈ U := List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_,hp,by simp⟩)
    have hy : y ∈ U := List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_,hp,by simp⟩)
    change A.colour () () (f () x) (f () y) = lexTarget A x y
    by_cases he : x = y
    · subst y
      exact ((A.identity_iff () _ _).mpr rfl).trans ((lexTarget_identity x x).mpr rfl).symm
    · rcases lex_total lt htot he with h|h
      · exact (hcol _ _ (hchain _ _ (rank_strict lt hi ht U hx h))).1.trans (lexTarget_order lt hi hcol h).1.symm
      · exact (hcol _ _ (hchain _ _ (rank_strict lt hi ht U hy h))).2.trans (lexTarget_order lt hi hcol h).2.symm
  obtain ⟨f,_,hf⟩ := Compactness.finite_test_compactness C (frameIndex g 2) g hJ hh sat
  exact ⟨f,lex_good (fun x y => hf (⟨(),x⟩,⟨(),y⟩))⟩

/-- All terminal cases in the modular cut induction. -/
theorem base_injection [Countable α] [Infinite α] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : Unit → Type v, ExtendsFiniteIsomorphisms A L)
    (hfree : CutChain.ObstructionFree A) (hn : NoFiniteSections A)
    (hbase : TrivialProperModules (A.colour () ()) ∨ PureSet (A.colour () ()) ∨ PureOrder (A.colour () ())) :
    GoodInjection A := by
  let e := Infinite.natEmbedding α
  have hne : e 0 ≠ e 1 := fun h => Nat.zero_ne_one (e.injective h)
  rcases hbase with h|h|h
  · exact module_free_injection hh h hfree hn _ _ hne
  · exact pure_set_injection h
  · exact pure_order_injection hh h _ _ hne

end NspFormalization.ModuleFreeInjection
