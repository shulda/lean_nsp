import NspFormalization.PacketPinAlignment
import NspFormalization.NativeInactiveSites

namespace NspFormalization.PacketActivePairs
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open TernaryObstructionTransport PacketSwaps BooleanTerms
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (P : Packet A s)

/-- Flip the representatives in the indicated input packets. -/
def flip (x : Fin 3 → X s) (b : Fin 3 → Bool) : Fin 3 → X s :=
  fun i => if b i then P.mate (x i) else x i

theorem flip_twice (x : Fin 3 → X s) (b : Fin 3 → Bool) :
    flip P (flip P x b) b = x := by
  funext i
  cases h : b i
  · simp [flip,h]
  · simpa only [flip,h,↓reduceIte] using P.involutive (x i)

/-- The uniform equality/mate minority is exactly a phase-flip rule.
    No output owner is prescribed. -/
def UniformMinority (f : Operation X 3) : Prop :=
  ∀ x : Fin 3 → X s, ∀ b : Fin 3 → Bool,
    f s (flip P x b) = if minority b then P.mate (f s x) else f s x

/-- Convert the actual equality/mate pin table to the phase-flip rule. -/
theorem uniform_of_hits (o : X s) {f : Operation X 3}
    (h : ∀ z : Triple (PacketStateTransport.word P o),
      Hits (PacketStateTransport.word P o) minority f z) : UniformMinority P f := by
  intro x b
  let z : Triple (PacketStateTransport.word P o) := fun i => PacketStateTransport.site P o (b i) (x i)
  have hz := h z
  have he : (fun i => state (z i)) = b := by
    funext i
    exact PacketStateTransport.site_state P o (b i) (x i)
  unfold Hits desired at hz
  rw [he] at hz
  change A.colour s s (f s x) (f s (flip P x b)) =
    (if minority b then P.m else A.identity s) at hz
  cases hb : minority b
  · exact ((A.identity_iff _ _ _).mp (by simpa only [hb, Bool.false_eq_true, ↓reduceIte] using hz)).symm
  · exact (P.reads _ _).mp (by simpa only [hb, ↓reduceIte] using hz)

/-- Conversely the phase rule is a global actual pin table. -/
theorem hits_of_uniform (o : X s) {f : Operation X 3} (h : UniformMinority P f) :
    ∀ z : Triple (PacketStateTransport.word P o),
      Hits (PacketStateTransport.word P o) minority f z := by
  intro z
  let x : Fin 3 → X s := fun i => (z i).val.1
  let b : Fin 3 → Bool := fun i => state (z i)
  have he : (fun i => (z i).val.2) = flip P x b := by
    funext i
    exact (congrArg (fun e : Domain (PacketStateTransport.word P o) => e.val.2)
      (PacketStateTransport.site_eq P o (z i))).symm
  unfold Hits desired
  change A.colour s s (f s x) (f s (fun i => (z i).val.2)) =
    (if minority b then P.m else A.identity s)
  rw [he,h x b]
  cases hb : minority b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (A.identity_iff _ _ _).mpr rfl
  · simp only [↓reduceIte]
    exact (P.reads _ _).mpr rfl

/-- The only global algebraic premise needed for the switch arguments. -/
def ExistsUniform (A : Palette.{0,v,0} S X) : Prop :=
  ∀ s : S, Infinite (X s) → ∀ P : Packet A s,
    ∃ f : Operation X 3, ListPreserving A f ∧ UniformMinority P f

variable {t : S} (a b : A.Colour s t) (hab : a ≠ b)

abbrev pairWord : Word A := ⟨s,t,a,b,hab⟩

variable (ht : (full A).EdgeTransitive)

/-- Every input edge can be changed to the first of two switched lifts. -/
theorem switched_to_first (hswap : P.swap ht a = b)
    (z : Triple (pairWord a b hab)) :
    ∀ i, A.colour s t (flip P (fun i => (z i).val.1) (fun i => state (z i)) i)
      (z i).val.2 = a := by
  intro i
  cases h : state (z i)
  · simpa only [flip,h,Bool.false_eq_true,↓reduceIte,colour] using (state_false (z i)).mp h
  · have hc : A.colour s t (z i).val.1 (z i).val.2 = b := (state_true (z i)).mp h
    simp only [flip,h,↓reduceIte]
    rw [← P.swap_actual ht,hc,← hswap,P.swap_involutive]

/-- On the two lifts interchanged by the partner, global phase minority
    induces the ternary minority on the fine colours. -/
theorem switched_hits {f : Operation X 3} (hf : ListPreserving A f)
    (hm : UniformMinority P f) (hswap : P.swap ht a = b)
    (z : Triple (pairWord a b hab)) : Hits (pairWord a b hab) minority f z := by
  let x : Fin 3 → X s := fun i => (z i).val.1
  let y : Fin 3 → X t := fun i => (z i).val.2
  let bits : Fin 3 → Bool := fun i => state (z i)
  obtain ⟨i,hi⟩ := hf (⟨s,flip P x bits⟩,⟨t,y⟩)
  change A.colour s t (f s (flip P x bits)) (f t y) =
    A.colour s t (flip P x bits i) (y i) at hi
  have ha := hi.trans (switched_to_first P a b hab ht hswap z i)
  have he := hm (flip P x bits) bits
  rw [flip_twice] at he
  unfold Hits desired
  change A.colour s t (f s x) (f t y) = if minority bits then b else a
  rw [he]
  cases hb : minority bits
  · simpa only [hb,Bool.false_eq_true,↓reduceIte] using ha
  · simp only [↓reduceIte]
    rw [← P.swap_actual ht,ha,hswap]

/-- A flip at one position has odd parity. -/
theorem minority_single (i : Fin 3) : minority (single i) = true := by
  rcases fin3_cases i with rfl | rfl | rfl <;> decide

theorem join3_iff (x : Fin 3 → Bool) : join3 x = true ↔ ∃ i, x i = true := by
  constructor
  · intro h
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> simp [join3,h0,h1,h2] at h
    all_goals first | exact ⟨0,h0⟩ | exact ⟨1,h1⟩ | exact ⟨2,h2⟩
  · rintro ⟨i,hi⟩
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [join3,hi]

/-- If only the first colour is moved, flipping an occurrence of the
    fixed second colour forces the second colour in the output. -/
theorem fixed_second_hits {f : Operation X 3} (hf : ListPreserving A f)
    (hm : UniformMinority P f) (ha : P.swap ht a ≠ a) (hb : P.swap ht b = b)
    (z : Triple (pairWord a b hab)) : Hits (pairWord a b hab) join3 f z := by
  classical
  let x : Fin 3 → X s := fun i => (z i).val.1
  let y : Fin 3 → X t := fun i => (z i).val.2
  let bits : Fin 3 → Bool := fun i => state (z i)
  unfold Hits desired
  change A.colour s t (f s x) (f t y) = if join3 bits then b else a
  cases h : join3 bits
  · have hx : ∀ i, bits i = false := by
      intro i
      cases hi : bits i
      · rfl
      · exact (Bool.false_ne_true (h.symm.trans ((join3_iff bits).mpr ⟨i,hi⟩))).elim
    obtain ⟨i,hi⟩ := hf (⟨s,x⟩,⟨t,y⟩)
    change A.colour s t (f s x) (f t y) = A.colour s t (x i) (y i) at hi
    simpa only [h,Bool.false_eq_true,↓reduceIte] using hi.trans ((state_false (z i)).mp (hx i))
  · simp only [↓reduceIte]
    obtain ⟨i,hi⟩ := (join3_iff bits).mp h
    have hcol : ∀ k, A.colour s t (flip P x (single i) k) (y k) = A.colour s t (x k) (y k) := by
      intro k
      by_cases hk : k = i
      · subst k
        simp only [flip,single,decide_true,↓reduceIte]
        have hc : A.colour s t (x i) (y i) = b := (state_true (z i)).mp hi
        rw [← P.swap_actual ht, hc, hb]
      · simp [flip,single,hk]
    have he := hm x (single i)
    rw [minority_single] at he
    simp only [↓reduceIte] at he
    obtain ⟨k,hk⟩ := hf (⟨s,flip P x (single i)⟩,⟨t,y⟩)
    change A.colour s t (f s (flip P x (single i))) (f t y) =
      A.colour s t (flip P x (single i) k) (y k) at hk
    rw [he,← P.swap_actual ht,hcol] at hk
    obtain ⟨l,hl⟩ := hf (⟨s,x⟩,⟨t,y⟩)
    change A.colour s t (f s x) (f t y) = A.colour s t (x l) (y l) at hl
    rcases (z l).property with hc | hc
    · have hfirst : A.colour s t (f s x) (f t y) = a := hl.trans hc
      rw [hfirst] at hk
      rcases (z k).property with hd | hd
      · exact (ha (hk.trans hd)).elim
      · have hh := congrArg (P.swap ht) (hk.trans hd)
        rw [P.swap_involutive,hb] at hh
        exact (hab hh).elim
    · exact hl.trans hc

/-- Actual fine tables can be passed directly to the cyclic-pair API. -/
theorem cyclic_of_hits {p : Word A} {f : Operation X 3} (hf : ListPreserving A f)
    {w : Op (Fin 3)} (hi : Idempotent w) (hc : Cyclic w)
    (h : ∀ z : Triple p, Hits p w f z) :
    RelativeNativeTransport.CyclicTable (unrestrictedClone A) p := by
  exact ⟨f,hf,w,hi,hc,fun z => (hits_iff p (unrestrictedClone A) w hf z).mp (h z)⟩

/-- If the first colour is switched, nonhardness permits precisely the
    two alternatives: the other colour is its mate or is fixed. -/
theorem active_first_rule (o : X s) (hno : ¬ CoordinateCharts.Coordinate.HasNAEObstruction A)
    {f : Operation X 3} (hf : ListPreserving A f) (hm : UniformMinority P f)
    (ha : P.swap ht a ≠ a) :
    RelativeNativeTransport.CyclicTable (unrestrictedClone A) (pairWord a b hab) := by
  by_cases hb : P.swap ht b = b
  · exact cyclic_of_hits hf (fun c => by cases c <;> rfl) join3_cyclic
      (fixed_second_hits P a b hab ht hf hm ha hb)
  · rcases P.single_transposition ht a b o hno ha hb with h | h
    · exact (hab h.symm).elim
    · exact cyclic_of_hits hf minority_idempotent minority_cyclic
        (switched_hits P a b hab ht hf hm h.symm)

end
end NspFormalization.PacketActivePairs

namespace NspFormalization.PacketActivePairs
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open TernaryObstructionTransport PacketSwaps BooleanTerms
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
local notation "K" => unrestrictedClone A

/-- Exchanging the labels of the two states conjugates their Boolean
    operation by negation. -/
def dual (w : Op (Fin 3)) : Op (Fin 3) := fun x => !(w (neg x))

theorem dual_idempotent {w : Op (Fin 3)} (hi : Idempotent w) : Idempotent (dual w) := by
  intro c
  change (!(w (fun _ => !c))) = c
  rw [hi]; cases c <;> rfl

theorem dual_cyclic {w : Op (Fin 3)} (hc : Cyclic w) : Cyclic (dual w) := by
  intro a b c
  unfold dual
  rw [neg_triple,neg_triple,hc]

theorem opposite_bit (p : Word A) (z : Domain p) :
    state (RelativeNativeTransport.oppositeSite p z) = !state z := by
  cases h : state z
  · exact (state_true _).mpr ((state_false z).mp h)
  · exact (state_false _).mpr ((state_true z).mp h)

theorem unopposite_bit (p : Word A) (z : Domain (opposite p)) :
    state (RelativeNativeTransport.unoppositeSite p z) = !state z := by
  have h := opposite_bit p (RelativeNativeTransport.unoppositeSite p z)
  rw [RelativeNativeTransport.opposite_unopposite] at h
  cases hs : state z <;> cases ht : state (RelativeNativeTransport.unoppositeSite p z) <;> simp_all

/-- An operation on the opposite presentation gives a cyclic operation
    on the original presentation, on the same real edges. -/
theorem cyclic_of_opposite (p : Word A)
    (h : RelativeNativeTransport.CyclicTable K (opposite p)) :
    RelativeNativeTransport.CyclicTable K p := by
  obtain ⟨f,hf,w,hi,hc,hw⟩ := h
  refine ⟨f,hf,dual w,dual_idempotent hi,dual_cyclic hc,?_⟩
  intro z
  let z' : Triple (opposite p) := fun i => RelativeNativeTransport.oppositeSite p (z i)
  have he : RelativeNativeTransport.oppositeSite p (op K p f hf z) = op K (opposite p) f hf z' := rfl
  have hx := hw z'
  rw [← he,opposite_bit] at hx
  have hy : (fun i => state (z' i)) = neg (fun i => state (z i)) := by
    funext i; exact opposite_bit p (z i)
  rw [hy] at hx
  unfold dual
  rw [← hx]
  cases state (op K p f hf z) <;> rfl

/-- Converse is injective on realized colours (unrealized palette
    entries are not needed in a two-state test). -/
theorem converse_distinct (p : Word A) (hp : Nonempty (Test p)) :
    A.converse p.s p.t p.first ≠ A.converse p.s p.t p.second := by
  obtain ⟨r⟩ := hp
  intro h
  have h₁ := A.colour_converse p.s p.t r.first.1 r.first.2
  have h₂ := A.colour_converse p.t p.s r.first.2 r.first.1
  have h₃ := A.colour_converse p.s p.t r.second.1 r.second.2
  have h₄ := A.colour_converse p.t p.s r.second.2 r.second.1
  have hc₁ : A.colour p.s p.t r.first.1 r.first.2 = p.first := r.first_colour
  have hc₂ : A.colour p.s p.t r.second.1 r.second.2 = p.second := r.second_colour
  have he₁ : A.converse p.t p.s (A.converse p.s p.t p.first) = p.first := by
    rw [← hc₁,← h₁,← h₂]
  have he₂ : A.converse p.t p.s (A.converse p.s p.t p.second) = p.second := by
    rw [← hc₂,← h₃,← h₄]
  exact p.distinct (he₁.symm.trans ((congrArg (A.converse p.t p.s) h).trans he₂))

/-- Reverse the real edge, preserving the state bit. -/
def reverseWord (p : Word A) (hp : Nonempty (Test p)) : Word A :=
  ⟨p.t,p.s,A.converse p.s p.t p.first,A.converse p.s p.t p.second,converse_distinct p hp⟩

def reverseSite (p : Word A) (hp : Nonempty (Test p)) (z : Domain p) : Domain (reverseWord p hp) :=
  ⟨(z.val.2,z.val.1),by
    rcases z.property with h | h
    · exact Or.inl ((A.colour_converse p.s p.t z.val.1 z.val.2).trans (congrArg (A.converse p.s p.t) h))
    · exact Or.inr ((A.colour_converse p.s p.t z.val.1 z.val.2).trans (congrArg (A.converse p.s p.t) h))⟩

theorem reverse_bit (p : Word A) (hp : Nonempty (Test p)) (z : Domain p) :
    state (reverseSite p hp z) = state z := by
  cases h : state z
  · exact (state_false _).mpr ((A.colour_converse p.s p.t z.val.1 z.val.2).trans
      (congrArg (A.converse p.s p.t) ((state_false z).mp h)))
  · exact (state_true _).mpr ((A.colour_converse p.s p.t z.val.1 z.val.2).trans
      (congrArg (A.converse p.s p.t) ((state_true z).mp h)))

theorem cyclic_of_reverse (p : Word A) (hp : Nonempty (Test p))
    (h : RelativeNativeTransport.CyclicTable K (reverseWord p hp)) :
    RelativeNativeTransport.CyclicTable K p := by
  obtain ⟨f,hf,w,hi,hc,hw⟩ := h
  refine ⟨f,hf,w,hi,hc,?_⟩
  intro z
  let z' : Triple (reverseWord p hp) := fun i => reverseSite p hp (z i)
  have he : reverseSite p hp (op K p f hf z) = op K (reverseWord p hp) f hf z' := rfl
  have hx := hw z'
  rw [← he,reverse_bit] at hx
  have hy : (fun i => state (z' i)) = (fun i => state (z i)) := by
    funext i; exact reverse_bit p hp (z i)
  rwa [hy] at hx

open NativeBottomFamily NativeInactiveSites
variable (D : ∀ t, Data A t) (p : Word A)

/-- One active first colour at an infinite left endpoint suffices. The
    packet and its transposition are obtained from the selected bottom,
    not imposed as extra palette data. -/
theorem selected_left_first (hs : Infinite (X p.s)) (ht : (full A).EdgeTransitive)
    (hno : ¬ CoordinateCharts.Coordinate.HasNAEObstruction A)
    (hm : ExistsUniform A) (ha : ¬ LeftInactive D p.first) :
    RelativeNativeTransport.CyclicTable K p := by
  rcases (D p.s).bottom hs with hTwo | ⟨he,_⟩
  · let : Infinite (X p.s) := hs
    let o : X p.s := Classical.choice (inferInstance : Nonempty (X p.s))
    let P := Packet.ofCut hTwo (D p.s).invariant ht o
    have hd (x y : X p.s) : P.Domain x y ↔ (D p.s).cut.r x y :=
      Packet.ofCut_domain_iff hTwo (D p.s).invariant ht o x y
    have hmoved : P.swap ht p.first ≠ p.first := fun h =>
      ha ((left_iff_swap D P hd ht p.first).mpr h)
    obtain ⟨f,hf,hr⟩ := hm p.s hs P
    exact active_first_rule P p.first p.second p.distinct ht o hno hf hr hmoved
  · exact (ha (inactive_of_identity D he p.first)).elim

/-- Either active colour at the left endpoint suffices. -/
theorem selected_left (hs : Infinite (X p.s)) (ht : (full A).EdgeTransitive)
    (hno : ¬ CoordinateCharts.Coordinate.HasNAEObstruction A)
    (hm : ExistsUniform A)
    (ha : ¬ LeftInactive D p.first ∨ ¬ LeftInactive D p.second) :
    RelativeNativeTransport.CyclicTable K p := by
  rcases ha with h | h
  · exact selected_left_first D p hs ht hno hm h
  · exact cyclic_of_opposite p (selected_left_first D (opposite p) hs ht hno hm h)

/-- Either active colour at the right endpoint suffices, via actual
    converse edges. Both states must be realized. -/
theorem selected_right (hp : Nonempty (Test p)) (hs : Infinite (X p.t))
    (ht : (full A).EdgeTransitive) (hno : ¬ CoordinateCharts.Coordinate.HasNAEObstruction A)
    (hm : ExistsUniform A)
    (ha : ¬ RightInactive D p.first ∨ ¬ RightInactive D p.second) :
    RelativeNativeTransport.CyclicTable K p := by
  apply cyclic_of_reverse p hp
  exact selected_left D (reverseWord p hp) hs ht hno hm ha

/-- Every realized fine pair with activity at either infinite endpoint
    now has an actual cyclic, hence nonprojection, ternary table. -/
theorem selected_active (hp : Nonempty (Test p)) (hs : Infinite (X p.s)) (ht : Infinite (X p.t))
    (htrans : (full A).EdgeTransitive) (hno : ¬ CoordinateCharts.Coordinate.HasNAEObstruction A)
    (hm : ExistsUniform A)
    (ha : ¬ Inactive D p.first ∨ ¬ Inactive D p.second) :
    RelativeNativeTransport.CyclicTable K p := by
  classical
  rcases ha with h | h
  · by_cases hl : LeftInactive D p.first
    · exact selected_right D p hp ht htrans hno hm (Or.inl (fun hr => h ⟨hl,hr⟩))
    · exact selected_left D p hs htrans hno hm (Or.inl hl)
  · by_cases hl : LeftInactive D p.second
    · exact selected_right D p hp ht htrans hno hm (Or.inr (fun hr => h ⟨hl,hr⟩))
    · exact selected_left D p hs htrans hno hm (Or.inr hl)

end
end NspFormalization.PacketActivePairs

namespace NspFormalization.PacketActivePairs
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open TernaryObstructionTransport PacketSwaps BooleanTerms
open NativeBottomFamily NativeInactiveSites CanonicalCutOperations ActualCutForest
open CutGeometry OwnerSupportStabilizers NativeSiteRecurrence Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (D : Data A s) (hs : Infinite (X s))

/-- Injection on the selected bottom quotient detects precisely whether
    every input edge is internal. -/
theorem internal_output {f : Operation X 3} (hf : ListPreserving A f)
    (hi : Function.Injective (induced (D.index hs) f))
    (x y : Fin 3 → X s) : D.cut.r (f s x) (f s y) ↔ ∀ i, D.cut.r (x i) (y i) := by
  constructor
  · intro h
    have he : induced (D.index hs) f (fun i => Quotient.mk D.cut (x i)) =
        induced (D.index hs) f (fun i => Quotient.mk D.cut (y i)) := by
      rw [induced_eq _ hf,induced_eq _ hf]
      exact Quotient.sound h
    exact fun i => Quotient.exact (congrFun (hi he) i)
  · exact compatible (D.index hs) hf x y

include hs in
/-- The selected common injection already settles every internal/external
    self pair, even when the selected bottom is equality. -/
theorem internal_external_rule [∀ t r, Finite (A.Colour t r)]
    (ht : (full A).EdgeTransitive) (hfree : CutChain.ObstructionFree A)
    {j : Operation X 2} (hj : ListPreserving A j)
    (hi : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) j))
    (a b : A.Colour s s) (hab : a ≠ b)
    (ha : ∃ x y, D.cut.r x y ∧ A.colour s s x y = a)
    (hb : ∃ x y, ¬ D.cut.r x y ∧ A.colour s s x y = b) :
    RelativeNativeTransport.CyclicTable (unrestrictedClone A) (pairWord a b hab) := by
  obtain ⟨x₀,y₀,h₀,h₀c⟩ := ha
  obtain ⟨x₁,y₁,h₁,h₁c⟩ := hb
  let p := pairWord a b hab
  have hbit (e : Domain p) : D.cut.r e.val.1 e.val.2 ↔ state e = false := by
    cases he : state e
    · have hc : A.colour s s e.val.1 e.val.2 = a := (state_false e).mp he
      exact ⟨fun _ => rfl,fun _ => (D.invariant _ _ _ _ (hc.trans h₀c.symm)).mpr h₀⟩
    · have hc : A.colour s s e.val.1 e.val.2 = b := (state_true e).mp he
      exact ⟨fun h => (h₁ ((D.invariant _ _ _ _ (hc.trans h₁c.symm)).mp h)).elim,
        fun h => by contradiction⟩
  let f := iteratedOp j 2
  have hf := iterated_preserves hj 2
  have hinj : Function.Injective (induced (D.index hs) f) :=
    PacketPinAlignment.injective_at_cut ht hfree (D.index hs) (D.index_infinite hs) hf
      (fun k => iterated_injective_on_kind hj 2 k (hi k))
  refine ⟨f,hf,join3,fun c => by cases c <;> rfl,join3_cyclic,?_⟩
  intro z
  have he : state (op (unrestrictedClone A) p f hf z) = false ↔ ∀ i, state (z i) = false := by
    rw [← hbit]
    change D.cut.r (f s (fun i => (z i).val.1)) (f s (fun i => (z i).val.2)) ↔ _
    rw [internal_output D hs hf hinj]
    exact ⟨fun h i => (hbit (z i)).mp (h i),fun h i => (hbit (z i)).mpr (h i)⟩
  let d := state (op (unrestrictedClone A) p f hf z)
  change d = join3 (fun i => state (z i))
  change d = false ↔ _ at he
  cases hd : d
  · have hh := he.mp hd
    simp [join3,hh]
  · have hn : ¬ (∀ i, state (z i) = false) := by
      intro h
      have hc := hd.symm.trans (he.mpr h)
      contradiction
    have htrue : join3 (fun i => state (z i)) = true := by
      apply (join3_iff _).mpr
      by_contra hn'
      apply hn
      intro i
      cases h : state (z i)
      · rfl
      · exact (hn' ⟨i,h⟩).elim
    exact htrue.symm

section Native
variable [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)] [∀ t, Countable (X t)]
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

omit [∀ t, Countable (X t)] in
/-- Native switch lemma, with the uniform packet minority as its only
    remaining algebraic premise. -/
theorem native_active (p : Word A) (hp : Nonempty (Test p))
    (hs : Infinite (X p.s)) (ht : Infinite (X p.t)) (hm : ExistsUniform A)
    (ha : ¬ Inactive (fun t => chooseData t hh hno) p.first ∨
      ¬ Inactive (fun t => chooseData t hh hno) p.second) :
    RelativeNativeTransport.CyclicTable (unrestrictedClone A) p :=
  selected_active (fun t => chooseData t hh hno) p hp hs ht (full_edge_transitive hh)
    (StandardNonhard.obstructionFree hno hh).noNAE hm ha

/-- Native internal/external rule needs no packet minority premise. -/
theorem native_internal_external (hre : RecurrentRanks A) (s : S) (hs : Infinite (X s))
    (a b : A.Colour s s) (hab : a ≠ b)
    (ha : ∃ x y, (chooseData s hh hno).cut.r x y ∧ A.colour s s x y = a)
    (hb : ∃ x y, ¬ (chooseData s hh hno).cut.r x y ∧ A.colour s s x y = b) :
    RelativeNativeTransport.CyclicTable (unrestrictedClone A) (pairWord a b hab) := by
  obtain ⟨j,hj,_,hi,_⟩ := NativeBottomFamily.common_of_recurrentRanks hh hno hre
  exact internal_external_rule (chooseData s hh hno) hs (full_edge_transitive hh)
    (StandardNonhard.obstructionFree hno hh) hj hi a b hab ha hb

end Native
end
end NspFormalization.PacketActivePairs
