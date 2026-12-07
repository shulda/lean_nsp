import NspFormalization.SafeBandUniform
import NspFormalization.SafeBandFamily

set_option maxHeartbeats 1000000

namespace NspFormalization.SafeBandAlignment
open OrderPlacement OrderPlacement.LocalOrder SafeNativeRowCompiler
open ExteriorProfiles ProfileNormalization ComponentRepair TwoBlockRepair SafeBandProfiles
universe v a
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {J : S → Type v} {g : Assignment J X} {Q : Type a} [LinearOrder Q]
variable {L : LocalOrder A g Q} {D : DomainReader L}
variable {E : S → Type v} {B : Type v} [LinearOrder B] {V : B → S → Type v}
variable (C : Component L (exteriorRule L D) () E B V) (band : B → Nat)
variable {P : B → S → Type v} (idx : ∀ i s, P i s → V i s)
variable (target : ∀ i, Assignment (P i) X)

/-- The order on the blocks is the desired new order. The old block
    values need only respect it between different bands. The selected
    base is an actual fine diagram; no arbitrary triangle choices are
    postulated. -/
structure BaseMatch : Prop where
  keepOrder : ∀ i j, i < j → band i ≠ band j → C.value i < C.value j
  internal : ∀ i s t x y, A.colour s t (target i s x) (target i t y) =
    A.colour s t (C.point i s (idx i s x)) (C.point i t (idx i t y))
  visible : ∀ i j, band i ≠ band j → ∀ s t x y,
    A.colour s t (target i s x) (target j t y) =
      A.colour s t (C.point i s (idx i s x)) (C.point j t (idx j t y))
  domain : ∀ i s x, L.Domain s (target i s x)
  order : ∀ i j, i < j → band i = band j → ∀ s t x y,
    L.value s (target i s x) < L.value t (target j t y)
  inclusion : ∀ i j, i < j → band i = band j → ∀ s t x y,
    (exteriorRule L D).Includes ()
      (A.colour s t (C.point i s (idx i s x)) (C.point j t (idx j t y)))
      (A.colour s t (target i s x) (target j t y))

variable (H : BaseMatch C band idx target) (hP : ∀ i, FiniteFamily (P i))

/-- For a hidden pair, the prescribed cross colours are read from the
    actual other lift. The two mixed triangle tests follow from that lift
    and exact preservation of internal fine labels. Empty selections
    need no special assumed witness. -/
def prescription {i j : B} (hij : i < j) (hb : band i = band j) :
    (C.pair i j (ne_of_lt hij)).Prescription (P i) (P j) true where
  leftIndex := idx i
  rightIndex := idx j
  leftFinite := hP i
  rightFinite := hP j
  cross := fun s t x y => A.colour s t (target i s x) (target j t y)
  inclusion := H.inclusion i j hij hb
  sign := fun s t x y => ⟨_,_,H.domain i s x,H.domain j t y,H.order i j hij hb s t x y,rfl⟩
  leftTriangles := by
    intro s t r x y z
    exact ⟨target i s x,target i t y,target j r z,H.internal i s t x y,rfl,rfl⟩
  rightTriangles := by
    intro s t r x y z
    exact ⟨target i s x,target j t y,target j r z,rfl,H.internal j t r y z,rfl⟩

/-- Keep every inter-band pair exact; repair every within-band pair,
    including pairs with an empty selected part. -/
def plans (i j : B) (hij : i < j) : C.PairPlan i j hij :=
  if hb : band i = band j then .replace (P i) (P j) (prescription C band idx target H hP hij hb)
  else .keep (H.keepOrder i j hij hb)

variable {charts : C.Charts}
variable (hm : ∀ i j hij, (plans C band idx target H hP i j hij).Matches (charts i j hij))

include hm in
theorem keep_exact {i j : B} (hij : i < j) (hb : band i ≠ band j) (s t : S) (x : V i s) (y : V j t) :
    A.colour s t ((charts i j hij).left s x) ((charts i j hij).right t y) =
      A.colour s t (C.point i s x) (C.point j t y) := by
  have h := hm i j hij
  simp only [plans,dite_eq_right hb,Component.PairPlan.Matches] at h
  exact h s t x y

include hm in
theorem prescribed_exact {i j : B} (hij : i < j) (hb : band i = band j) (s t : S) (x : P i s) (y : P j t) :
    A.colour s t ((charts i j hij).left s (idx i s x)) ((charts i j hij).right t (idx j t y)) =
      A.colour s t (target i s x) (target j t y) := by
  have h := hm i j hij
  simp only [plans,dite_eq_left hb,Component.PairPlan.Matches] at h
  exact h s t x y

variable (F : C.Assembly charts)
include hm in
/-- Every visible pair, including all frame edges and tied pairs, has
    exactly its previous fine colour. -/
theorem visible_exact : ∀ e, bandLayout (E := E) band e = none →
    colour (A := A) F.actual e = colour (old C) e := by
  rintro ⟨⟨s,x⟩,⟨t,y⟩⟩ he
  cases x with
  | inl x => cases y <;> exact F.realizes s t _ _
  | inr x =>
    cases y with
    | inl y => exact F.realizes s t _ _
    | inr y =>
      rcases x with ⟨i,x⟩
      rcases y with ⟨j,y⟩
      have hn : ¬ (i ≠ j ∧ band i = band j) := by
        intro h
        have hs := (hidden_iff (E := E) band x y).mpr h
        rw [he] at hs
        contradiction
      by_cases hij : i = j
      · subst j; exact F.internal i s t x y
      · have hb : band i ≠ band j := fun h => hn ⟨hij,h⟩
        exact F.visible_exact (fun p q => band p ≠ band q) (fun _ _ h => Ne.symm h)
          (fun p q hpq h s t x y => keep_exact C band idx target H hP hm hpq h s t x y) s t x y hb

include hm in
theorem selected_forward {i j : B} (hij : i < j) (s t : S) (x : P i s) (y : P j t) :
    A.colour s t (F.actual s (.inr ⟨i,idx i s x⟩)) (F.actual t (.inr ⟨j,idx j t y⟩)) =
      A.colour s t (target i s x) (target j t y) := by
  by_cases hb : band i = band j
  · exact (F.prepared_cross s t (idx i s x) (idx j t y) hij).trans
      (prescribed_exact C band idx target H hP hm hij hb s t x y)
  · exact (F.prepared_cross s t (idx i s x) (idx j t y) hij).trans
      ((keep_exact C band idx target H hP hm hij hb s t (idx i s x) (idx j t y)).trans
        (H.visible i j hb s t x y).symm)

include hm in
/-- The whole selected base inside the component has the prescribed fine
    diagram, not just its individual hidden forward edges. -/
theorem selected_exact (i j : B) (s t : S) (x : P i s) (y : P j t) :
    A.colour s t (F.actual s (.inr ⟨i,idx i s x⟩)) (F.actual t (.inr ⟨j,idx j t y⟩)) =
      A.colour s t (target i s x) (target j t y) := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact selected_forward C band idx target H hP hm F hij s t x y
  · subst j; exact (F.internal i s t (idx i s x) (idx i t y)).trans (H.internal i s t x y).symm
  · rw [A.colour_converse t s, A.colour_converse t s (target j t y) (target i s x)]
    exact congrArg (A.converse t s) (selected_forward C band idx target H hP hm F hij t s y x)

include hm in
theorem extends_projection : Extends (exteriorRule L D) (bandLayout band) (old C) F.actual := by
  refine ⟨visible_exact C band idx target H hP hm F,?_⟩
  rintro ⟨⟨s,x⟩,⟨t,y⟩⟩ k he
  cases k
  cases x with
  | inl x => simp [bandLayout] at he
  | inr x =>
    cases y with
    | inl y => simp [bandLayout] at he
    | inr y =>
      rcases x with ⟨i,x⟩
      rcases y with ⟨j,y⟩
      exact F.profile_inclusion s t x y ((hidden_iff (E := E) band x y).mp he).1

/-- A new hidden colour is actually strict in the original component. -/
theorem allowed_new (e : Edge (All E V)) (h : bandLayout band e = some ()) :
    allowed L e (colour (A := A) F.actual e) := by
  rcases e with ⟨⟨s,x⟩,⟨t,y⟩⟩
  cases x with
  | inl x => simp [bandLayout] at h
  | inr x =>
    cases y with
    | inl y => simp [bandLayout] at h
    | inr y =>
      rcases x with ⟨i,x⟩
      rcases y with ⟨j,y⟩
      have hij := ((hidden_iff (E := E) band x y).mp h).1
      apply (SafeBandUniform.strict_iff_sign L).mp
      refine ⟨_,_,F.domain i s x,F.domain j t y,?_,rfl⟩
      rw [F.same i s x,F.same j t y]
      exact fun he => hij (F.ordered.injective he)

include hm in
/-- Old normalized profiles are preserved exactly, also on pairs
    outside the selected base. New hidden colours remain maximal. -/
theorem retains_normalized (hn : Normalized (exteriorRule L D) (bandLayout band) (allowed L) (old C)) :
    Extends (exteriorRule L D) (bandLayout band) F.actual (old C) ∧
      Normalized (exteriorRule L D) (bandLayout band) (allowed L) F.actual := by
  have h := extends_projection C band idx target H hP hm F
  have back (e : Edge (All E V)) (he : bandLayout band e = some ()) :
      (exteriorRule L D).Includes () (colour F.actual e) (colour (old C) e) :=
    retains_maximal (exteriorRule L D) (bandLayout band) (allowed L) h e () he (hn e () he)
      (allowed_new C band F e he)
  refine ⟨⟨fun e he => (h.1 e he).symm,fun e k he => ?_⟩,?_⟩
  · cases k; exact back e he
  · intro e k he c hc hinc
    cases k
    exact (exteriorRule L D).includes_trans ()
      (hn e () he c hc ((exteriorRule L D).includes_trans () (h.2 e () he) hinc)) (h.2 e () he)

section ActualRepair
open SafeComponentIndependence Cslib.Complexity
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q]
variable {ref : S} (G : Geometry L ref)
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include H hP G hn hh hno in
/-- Actual fine-base alignment, using the existing native mixed triangle
    freedom and finite two-block repair. The whole old projection is
    preserved in both directions. -/
theorem align_component (hJ : FiniteFamily J)
    (hmax : Normalized (exteriorRule L D) (bandLayout band) (allowed L) (old C)) :
    ∃ z, Eligible L C.frame z ∧
      Extends (exteriorRule L D) (bandLayout band) (old C) z ∧
      Extends (exteriorRule L D) (bandLayout band) z (old C) ∧
      Normalized (exteriorRule L D) (bandLayout band) (allowed L) z ∧
      ∀ i j s t (x : P i s) (y : P j t),
        A.colour s t (z s (.inr ⟨i,idx i s x⟩)) (z t (.inr ⟨j,idx j t y⟩)) =
          A.colour s t (target i s x) (target j t y) := by
  obtain ⟨charts,hm,⟨F⟩⟩ := C.replace_component (plans C band idx target H hP)
    (freedom_of_nonhard L D G hn hh hno hJ) hn hh (fibreLink L D)
    G.triangles G.colour G.forward G.menu G.dense
  obtain ⟨hback,hnew⟩ := retains_normalized C band idx target H hP hm F hmax
  exact ⟨F.actual,⟨F.frameFixed,F.values,F.ordered,fun i s x => ⟨F.domain i s x,F.same i s x⟩⟩,
    extends_projection C band idx target H hP hm F,hback,hnew,
    selected_exact C band idx target H hP hm F⟩

end ActualRepair

end NspFormalization.SafeBandAlignment

namespace NspFormalization.SafeBandAlignment

universe v a
variable {B : Type v} {Q : Type a} [LinearOrder Q]
variable (band : B → Nat) (val : B → Q) (shared : B → WithBot Q)

/-- Lexicographic extension of the prescribed shared-block order. The
    old values break ties among blocks absent from the shared diagram. -/
def orderKey (i : B) : Lex (Nat × Lex (WithBot Q × Q)) :=
  toLex (band i,toLex (shared i,val i))

omit [LinearOrder Q] in
theorem orderKey_injective (h : Function.Injective val) : Function.Injective (orderKey band val shared) := by
  intro i j he
  exact h (congrArg (fun z : Lex (Nat × Lex (WithBot Q × Q)) => (ofLex (ofLex z).2).2) he)

noncomputable abbrev targetOrder (h : Function.Injective val) : LinearOrder B :=
  LinearOrder.lift' (orderKey band val shared) (orderKey_injective band val shared h)

theorem target_lt_iff (h : Function.Injective val) (i j : B) :
    let _ := targetOrder band val shared h
    i < j ↔ band i < band j ∨ band i = band j ∧
      (shared i < shared j ∨ shared i = shared j ∧ val i < val j) := by
  let _ := targetOrder band val shared h
  change orderKey band val shared i < orderKey band val shared j ↔ _
  rw [orderKey,orderKey,Prod.Lex.toLex_lt_toLex,Prod.Lex.toLex_lt_toLex]

theorem target_between_bands (h : Function.Injective val) {i j : B} :
    let _ := targetOrder band val shared h
    i < j → band i ≠ band j → band i < band j := by
  change orderKey band val shared i < orderKey band val shared j → _
  intro hij hb
  exact (Prod.Lex.lt_iff.mp hij).resolve_right (fun k => hb k.1)

theorem target_shared (h : Function.Injective val) {i j : B} {x y : Q}
    (hi : shared i = (x : WithBot Q)) (hj : shared j = (y : WithBot Q)) (hxy : x ≠ y) :
    let _ := targetOrder band val shared h
    i < j → band i = band j → x < y := by
  change orderKey band val shared i < orderKey band val shared j → _
  intro hij hb
  have he := (Prod.Lex.lt_iff.mp hij).resolve_left (fun ht => (ne_of_lt ht) hb)
  rcases Prod.Lex.lt_iff.mp he.2 with ht | ht
  · change shared i < shared j at ht
    rw [hi,hj] at ht
    exact WithBot.coe_lt_coe.mp ht
  · have hh : shared i = shared j := ht.1
    rw [hi,hj] at hh
    exact (hxy (WithBot.coe_injective hh)).elim

end NspFormalization.SafeBandAlignment

namespace NspFormalization.SafeBandAlignment
open OrderPlacement OrderPlacement.LocalOrder SafeNativeRowCompiler
open ExteriorProfiles ProfileNormalization ComponentRepair TwoBlockRepair SafeBandProfiles
open SafeComponentIndependence Cslib.Complexity
universe v a
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {J : S → Type v} {g : Assignment J X} {Q : Type a} [LinearOrder Q]
variable (L : LocalOrder A g Q) (D : DomainReader L)
variable {E : S → Type v} {B : Type v} {V : B → S → Type v}
variable (band : B → Nat) (frame : Assignment E X)

/-- The hidden pairs depend only on block and band equality, not on
    any linear order chosen for the block index type. -/
noncomputable def hiddenLayout : Layout (All E V) Unit := by
  classical
  intro e
  exact match e.1.2,e.2.2 with
    | .inr p,.inr q => if p.1 ≠ q.1 ∧ band p.1 = band q.1 then some () else none
    | _,_ => none

theorem layout_eq [LinearOrder B] : bandLayout (E := E) (V := V) band = hiddenLayout band := by
  classical
  funext e
  rcases e with ⟨⟨s,x⟩,⟨t,y⟩⟩
  cases x with
  | inl x => cases y <;> rfl
  | inr x =>
    cases y with
    | inl y => rfl
    | inr y =>
      by_cases h : x.1 ≠ y.1 ∧ band x.1 = band y.1 <;> simp [bandLayout,hiddenLayout,h]

/-- The order *inside* a band is free. Only the distinct child blocks,
    actual fibre membership, and comparisons between bands are retained. -/
def BandRealization (f : Assignment (All E V) X) : Prop :=
  (∀ s x, f s (.inl x) = frame s x) ∧
  ∃ val : B → Q, Function.Injective val ∧
    (∀ i j, band i < band j → val i < val j) ∧
    ∀ i s (x : V i s), L.Domain s (f s (.inr ⟨i,x⟩)) ∧ L.value s (f s (.inr ⟨i,x⟩)) = val i

variable {P : B → S → Type v} (idx : ∀ i s, P i s → V i s)
variable (f : Assignment (All E V) X) (target : ∀ i, Assignment (P i) X)

/-- A common-base diagram in the same actual component, with no chosen
    order of all old blocks. Exact visible labels and hidden profile
    inclusion express the only needed comparison of the two lifts. -/
structure SharedMatch : Prop where
  internal : ∀ i s t x y, A.colour s t (target i s x) (target i t y) =
    A.colour s t (f s (.inr ⟨i,idx i s x⟩)) (f t (.inr ⟨i,idx i t y⟩))
  visible : ∀ i j, band i ≠ band j → ∀ s t x y,
    A.colour s t (target i s x) (target j t y) =
      A.colour s t (f s (.inr ⟨i,idx i s x⟩)) (f t (.inr ⟨j,idx j t y⟩))
  domain : ∀ i s x, L.Domain s (target i s x)
  tied : ∀ i s t x y, L.value s (target i s x) = L.value t (target i t y)
  distinct : ∀ i j, i ≠ j → ∀ s t x y, L.value s (target i s x) ≠ L.value t (target j t y)
  inclusion : ∀ i j, i ≠ j → band i = band j → ∀ s t x y,
    (exteriorRule L D).Includes ()
      (A.colour s t (f s (.inr ⟨i,idx i s x⟩)) (f t (.inr ⟨j,idx j t y⟩)))
      (A.colour s t (target i s x) (target j t y))

/-- A shared child value is independent of its representative. Absent
    blocks get the bottom marker, which is not an actual child value. -/
noncomputable def sharedValue (i : B) : WithBot Q := by
  classical
  exact if h : Nonempty (Sigma (P i)) then
    ((L.value (Classical.choice h).1 (target i (Classical.choice h).1 (Classical.choice h).2)) : WithBot Q)
  else ⊥

variable (H : SharedMatch L D band idx f target)
include H in
theorem sharedValue_eq (i : B) (s : S) (x : P i s) :
    sharedValue L target i = (L.value s (target i s x) : WithBot Q) := by
  classical
  unfold sharedValue
  have h : Nonempty (Sigma (P i)) := ⟨⟨s,x⟩⟩
  rw [dite_eq_left h]
  exact congrArg (fun q : Q => (q : WithBot Q))
    (H.tied i (Classical.choice h).1 s (Classical.choice h).2 x)

variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q]
variable {ref : S} (G : Geometry L ref)
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include H G hn hh hno in
/-- Extend the order on the selected blocks to every old block, then
    align the whole selected fine diagram. No input order on B is needed. -/
theorem align_bands (hJ : FiniteFamily J) (hE : FiniteFamily E)
    (hV : ∀ i, FiniteFamily (V i)) (hblocks : FiniteFamily (Vertices V))
    (hne : ∀ i, Nonempty (Sigma (V i))) (hP : ∀ i, FiniteFamily (P i))
    (hext : ∀ s x, ¬ L.Domain s (frame s x))
    (hgood : BandRealization L band frame f)
    (hmax : Normalized (exteriorRule L D) (hiddenLayout band) (allowed L) f) :
    ∃ z, BandRealization L band frame z ∧
      Extends (exteriorRule L D) (hiddenLayout band) f z ∧
      Extends (exteriorRule L D) (hiddenLayout band) z f ∧
      Normalized (exteriorRule L D) (hiddenLayout band) (allowed L) z ∧
      ∀ i j s t (x : P i s) (y : P j t),
        A.colour s t (z s (.inr ⟨i,idx i s x⟩)) (z t (.inr ⟨j,idx j t y⟩)) =
          A.colour s t (target i s x) (target j t y) := by
  obtain ⟨hfix,val,hinj,hband,hdom⟩ := hgood
  let shared := sharedValue L target
  let _ : LinearOrder B := targetOrder band val shared hinj
  let C : Component L (exteriorRule L D) () E B V := {
    frame := frame
    point := fun i s x => f s (.inr ⟨i,x⟩)
    finiteFrame := hE
    finiteBlocks := hV
    finiteVertices := hblocks
    nonemptyBlock := hne
    value := val
    distinct := hinj
    domain := fun i s x => (hdom i s x).1
    same := fun i s x => (hdom i s x).2
    exterior := hext
    outside_iff := by
      intro i j hij s t r x y z
      exact exactOutside L D s t r _ _ z (hdom i s x).1 (hdom j t y).1
        (by rw [(hdom i s x).2,(hdom j t y).2]; exact fun he => hij (hinj he)) }
  have heq : old C = f := by
    funext s x
    cases x with
    | inl x => exact (hfix s x).symm
    | inr x => rfl
  have HB : BaseMatch C band idx target := {
    keepOrder := fun i j hij hb => hband i j (target_between_bands band val shared hinj hij hb)
    internal := H.internal
    visible := H.visible
    domain := H.domain
    order := fun i j hij hb s t x y => target_shared band val shared hinj
      (sharedValue_eq L D band idx f target H i s x) (sharedValue_eq L D band idx f target H j t y)
      (H.distinct i j (ne_of_lt hij) s t x y) hij hb
    inclusion := fun i j hij hb => H.inclusion i j (ne_of_lt hij) hb }
  have hl : bandLayout (E := E) (V := V) band = hiddenLayout band := layout_eq band
  have hm : Normalized (exteriorRule L D) (bandLayout band) (allowed L) (old C) := by
    rw [hl,heq]
    exact hmax
  obtain ⟨z,hz,hfor,hback,hnew,hselected⟩ := align_component C band idx target HB hP G hn hh hno hJ hm
  rw [hl,heq] at hfor hback
  rw [hl] at hnew
  obtain ⟨hfz,vals,hmono,hzdom⟩ := hz
  refine ⟨z,⟨hfz,vals,hmono.injective,?_,hzdom⟩,hfor,hback,hnew,hselected⟩
  intro i j hb
  exact hmono ((target_lt_iff band val shared hinj i j).mpr (Or.inl hb))

end NspFormalization.SafeBandAlignment

namespace NspFormalization.SafeBandAlignment
open OrderPlacement OrderPlacement.LocalOrder SafeNativeRowCompiler
open ExteriorProfiles ProfileNormalization ComponentRepair TwoBlockRepair SafeBandProfiles
open SafeBandUniform
universe v a
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {J J' : S → Type v} {g : Assignment J X} {g' : Assignment J' X}
variable {Q R : Type a} [LinearOrder Q] [LinearOrder R]
variable (L : LocalOrder A g Q) (M : LocalOrder A g' R)
variable (D : DomainReader L) (D' : DomainReader M)
variable {E : S → Type v} {B : Type v} {V P : B → S → Type v}
variable (band : B → Nat) (frame : Assignment E X) (idx : ∀ i s, P i s → V i s)
variable (f : Assignment (All E V) X) (target : ∀ i, Assignment (P i) X)
variable (a₀ : Relabelling A) (motion : ComponentMotion L M a₀)

/-- Bring the other lift's selected blocks back into the original parent.
    Their fine colours do not depend on the chosen ambient motion. -/
def pullTarget (i : B) : Assignment (P i) X := fun s x => a₀.backward s (target i s x)

theorem pullTarget_colour (i j : B) (s t : S) (x : P i s) (y : P j t) :
    A.colour s t (pullTarget target a₀ i s x) (pullTarget target a₀ j t y) =
      A.colour s t (target i s x) (target j t y) := by
  rw [← a₀.preserves]
  simp only [pullTarget,a₀.forward_backward]

variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
include motion hom in
/-- Compare the two lifts in different parents using actual component
    motion and the already established uniformity theorem. The target
    orientation is read after pulling back; no agreement of the chosen
    orientations is required. -/
theorem pull_shared (H : SharedMatch M D' band idx f target)
    (hf : BandRealization L band frame f) : SharedMatch L D band idx f (pullTarget target a₀) := by
  have dom (i : B) (s : S) (x : P i s) : L.Domain s (pullTarget target a₀ i s x) := by
    apply (motion.domain s _).mp
    simpa only [pullTarget,a₀.forward_backward] using H.domain i s x
  have diff (i j : B) (s t : S) (x : P i s) (y : P j t) :
      (M.value s (target i s x) ≠ M.value t (target j t y)) ↔
        (L.value s (pullTarget target a₀ i s x) ≠ L.value t (pullTarget target a₀ j t y)) := by
    simpa only [pullTarget,a₀.forward_backward] using
      motion.distinct s t (pullTarget target a₀ i s x) (pullTarget target a₀ j t y) (dom i s x) (dom j t y)
  refine { internal := ?_, visible := ?_, domain := dom, tied := ?_, distinct := ?_, inclusion := ?_ }
  · intro i s t x y
    exact (pullTarget_colour target a₀ i i s t x y).trans (H.internal i s t x y)
  · intro i j hb s t x y
    exact (pullTarget_colour target a₀ i j s t x y).trans (H.visible i j hb s t x y)
  · intro i s t x y
    by_contra hn
    exact ((diff i i s t x y).mpr hn) (H.tied i s t x y)
  · intro i j hij s t x y
    exact (diff i j s t x y).mp (H.distinct i j hij s t x y)
  · intro i j hij hb s t x y
    obtain ⟨_,vals,hinj,_,hdom⟩ := hf
    let c := A.colour s t (f s (.inr ⟨i,idx i s x⟩)) (f t (.inr ⟨j,idx j t y⟩))
    let d := A.colour s t (target i s x) (target j t y)
    have hc : StrictPalette L s t c := by
      refine ⟨_,_,(hdom i s (idx i s x)).1,(hdom j t (idx j t y)).1,?_,rfl⟩
      rw [(hdom i s (idx i s x)).2,(hdom j t (idx j t y)).2]
      exact fun he => hij (hinj he)
    have hd : StrictPalette L s t d :=
      (strictPalette_between L M a₀ motion s t d).mpr
        ⟨_,_,H.domain i s x,H.domain j t y,H.distinct i j hij s t x y,rfl⟩
    rw [pullTarget_colour]
    exact (includes_between L M D D' a₀ motion hom hc hd).mpr (H.inclusion i j hij hb s t x y)

end NspFormalization.SafeBandAlignment
