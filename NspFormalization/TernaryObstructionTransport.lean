import NspFormalization.RelativeNativeTransport

namespace NspFormalization.TernaryObstructionTransport
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport TransportQuotient
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}

variable (p : Word A)

def bitColour (b : Bool) : A.Colour p.s p.t := if b then p.second else p.first

theorem bitColour_injective : Function.Injective (bitColour p) := by
  intro a b h
  cases a <;> cases b <;> simp only [bitColour, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact (p.distinct h).elim
  · exact (p.distinct h.symm).elim

theorem bitColour_state (x : Domain p) : colour A x.val = bitColour p (state x) := by
  cases h : state x
  · exact (state_false x).mp h
  · exact (state_true x).mp h

/-- The first state of the new presentation is the indicated old bit. -/
def oriented (b : Bool) : Word A := ⟨p.s,p.t,bitColour p b,bitColour p (!b),by
  intro h; have he := bitColour_injective p h; cases b <;> contradiction⟩

@[simp] theorem oriented_false : oriented p false = p := rfl
@[simp] theorem oriented_true : oriented p true = opposite p := rfl

def reorient (b : Bool) (x : Domain p) : Domain (oriented p b) :=
  ⟨x.val,by cases b <;> exact (by first | exact x.property | exact x.property.symm)⟩

theorem reorient_false (b : Bool) (x : Domain p) : state (reorient p b x) = false ↔ state x = b := by
  rw [state_false]
  change colour A x.val = bitColour p b ↔ state x = b
  rw [bitColour_state p x]
  exact ⟨fun h => bitColour_injective p h, congrArg (bitColour p)⟩

theorem reorient_true (b : Bool) (x : Domain p) : state (reorient p b x) = true ↔ state x = !b := by
  rw [state_true]
  change colour A x.val = bitColour p (!b) ↔ state x = !b
  rw [bitColour_state p x]
  exact ⟨fun h => bitColour_injective p h, congrArg (bitColour p)⟩

abbrev Triple := Fin 3 → Domain p

def output (f : Operation X 3) (t : Triple p) : Edge X p.s p.t := edgeOp f (fun i => (t i).val)

def desired (b : BooleanTerms.Op (Fin 3)) (t : Triple p) : Bool := b (fun i => state (t i))

def Hits (b : BooleanTerms.Op (Fin 3)) (f : Operation X 3) (t : Triple p) : Prop :=
  colour A (output p f t) = bitColour p (desired p b t)

theorem output_projection (i : Fin 3) (t : Triple p) : output p (projection i) t = (t i).val := rfl

theorem output_post (a : Relabelling A) (f : Operation X 3) (t : Triple p) :
    output p (postcompose a f) t = mapEdge a (output p f t) := rfl

theorem output_compose {n : Nat} (f : Operation X n) (gs : Fin n → Operation X 3) (t : Triple p) :
    output p (compose f gs) t = edgeOp f (fun i => output p (gs i) t) := rfl

theorem hits_post (b : BooleanTerms.Op (Fin 3)) (a : Relabelling A) {f : Operation X 3} {t : Triple p}
    (h : Hits p b f t) : Hits p b (postcompose a f) t := by
  unfold Hits at *
  rwa [output_post,colour_mapEdge]

theorem hits_compose (b : BooleanTerms.Op (Fin 3)) {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (gs : Fin n → Operation X 3) (t : Triple p) (h : ∀ i, Hits p b (gs i) t) : Hits p b (compose f gs) t := by
  obtain ⟨i,hi⟩ := edgeOp_colour hf (fun i => output p (gs i) t)
  unfold Hits
  rw [output_compose]
  exact hi.trans (h i)

theorem conservative_bit (b : BooleanTerms.Op (Fin 3)) (hi : BooleanTerms.Idempotent b) (x : Fin 3 → Bool) :
    ∃ i, b x = x i := by
  classical
  by_contra hn
  have he : x = fun _ => !b x := by
    funext i
    have hne : b x ≠ x i := fun h => hn ⟨i,h⟩
    cases h₁ : b x <;> cases h₂ : x i <;> simp_all
  have he' : b x = !b x := (congrArg b he).trans (hi (!b x))
  cases h : b x <;> simp [h] at he'

theorem hit_projection (b : BooleanTerms.Op (Fin 3)) (hi : BooleanTerms.Idempotent b) (t : Triple p) :
    ∃ i : Fin 3, Hits p b (projection i) t := by
  obtain ⟨i,he⟩ := conservative_bit b hi (fun i => state (t i))
  refine ⟨i,?_⟩
  unfold Hits desired
  rw [output_projection,he]
  exact bitColour_state p (t i)

variable (K : AmbientClone A) (b : BooleanTerms.Op (Fin 3))

def Feasible (B : Finset (Triple p)) : Prop := ∃ f : Operation X 3, K.allowed 3 f ∧ ∀ t ∈ B, Hits p b f t

variable [DecidableEq (Triple p)]

structure MinimalBad (B : Finset (Triple p)) : Prop where
  bad : ¬ Feasible p K b B
  erased : ∀ t ∈ B, Feasible p K b (B.erase t)

theorem exists_minimal (B : Finset (Triple p)) (h : ¬ Feasible p K b B) :
    ∃ C ⊆ B, MinimalBad p K b C := by
  classical
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases h' : ∀ t ∈ B, Feasible p K b (B.erase t)
    · exact ⟨B,Finset.Subset.rfl,⟨h,h'⟩⟩
    · push Not at h'
      obtain ⟨t,ht,htbad⟩ := h'
      obtain ⟨C,hsub,hmin⟩ := ih (B.erase t) (Finset.erase_ssubset ht) htbad
      exact ⟨C,hsub.trans (Finset.erase_subset _ _),hmin⟩

theorem minimal_has_pair (B : Finset (Triple p)) (h : MinimalBad p K b B) (hi : BooleanTerms.Idempotent b) :
    ∃ t ∈ B, ∃ u ∈ B, t ≠ u := by
  classical
  by_contra hn
  by_cases he : B.Nonempty
  · obtain ⟨t,ht⟩ := he
    obtain ⟨i,hh⟩ := hit_projection p b hi t
    apply h.bad
    refine ⟨projection i,K.projections 3 i,?_⟩
    intro u hu
    have htu : t = u := by
      by_contra hne
      exact hn ⟨t,ht,u,hu,hne⟩
    simpa only [← htu] using hh
  · apply h.bad
    exact ⟨projection 0,K.projections 3 0,fun t ht => (he ⟨t,ht⟩).elim⟩

/-- Every deletion witness fails the omitted pin, not just some of them. -/
theorem omitted_fails (B : Finset (Triple p)) (h : MinimalBad p K b B) {t : Triple p}
    {f : Operation X 3} (hf : K.allowed 3 f) (hrest : ∀ u ∈ B.erase t, Hits p b f u) :
    ¬ Hits p b f t := by
  intro hh
  apply h.bad
  refine ⟨f,hf,?_⟩
  intro u hu
  by_cases he : u = t
  · simpa only [he] using hh
  · exact hrest u (Finset.mem_erase.mpr ⟨he,hu⟩)

omit [DecidableEq (Triple p)] in
theorem wrong_colour {f : Operation X 3} (hf : K.allowed 3 f) (t : Triple p) (h : ¬ Hits p b f t) :
    colour A (output p f t) = bitColour p (!desired p b t) := by
  let e := FinitarySiteTransport.op K p f hf t
  have he : colour A (output p f t) = bitColour p (state e) := bitColour_state p e
  have hn : state e ≠ desired p b t := fun hs => h (he.trans (congrArg (bitColour p) hs))
  have hs : state e = !desired p b t := by
    cases h1 : state e <;> cases h2 : desired p b t <;> simp_all
  exact he.trans (congrArg (bitColour p) hs)

/-- A witness keeps exactly the other pins, without restricting their
    outputs to selected actual representatives. -/
def PairRel (B : Finset (Triple p)) (t u : Triple p) (e d : Edge X p.s p.t) : Prop :=
  ∃ f : Operation X 3, K.allowed 3 f ∧ (∀ z ∈ B, z ≠ t → z ≠ u → Hits p b f z) ∧
    output p f t = e ∧ output p f u = d

/-- Every pair in a minimal bad family supplies the two straight corners
    and excludes the desired 01 corner, in its own presentations. -/
def pairWitness (B : Finset (Triple p)) (h : MinimalBad p K b B) (t u : Triple p)
    (ht : t ∈ B) (hu : u ∈ B) (hne : t ≠ u) :
    FinitaryImplications.Witness K (oriented p (desired p b t)) (oriented p (!desired p b u)) where
  rel := PairRel p K b B t u
  invariant a ha e d hrel := by
    obtain ⟨f,hf,hrest,rfl,rfl⟩ := hrel
    exact ⟨postcompose a f,K.post 3 a f ha hf,fun z hz hzt hzu => hits_post p b a (hrest z hz hzt hzu),rfl,rfl⟩
  preserved n f hf es ds hrs := by
    classical
    choose gs hg hrest he hd using hrs
    refine ⟨compose f gs,K.compose n 3 f gs hf hg,fun z hz hzt hzu =>
      hits_compose p b (K.preserves n f hf) gs z (fun i => hrest i z hz hzt hzu),?_,?_⟩
    · rw [output_compose]
      exact congrArg (edgeOp f) (funext he)
    · rw [output_compose]
      exact congrArg (edgeOp f) (funext hd)
  first_corner := by
    obtain ⟨f,hf,hr⟩ := h.erased u hu
    have hh := hr t (Finset.mem_erase.mpr ⟨hne,ht⟩)
    have hw := wrong_colour p K b hf u (omitted_fails p K b B h hf hr)
    exact ⟨output p f t,output p f u,⟨f,hf,fun z hz _ hzu => hr z (Finset.mem_erase.mpr ⟨hzu,hz⟩),rfl,rfl⟩,hh,hw⟩
  second_corner := by
    obtain ⟨f,hf,hr⟩ := h.erased t ht
    have hh := hr u (Finset.mem_erase.mpr ⟨Ne.symm hne,hu⟩)
    have hw := wrong_colour p K b hf t (omitted_fails p K b B h hf hr)
    refine ⟨output p f t,output p f u,⟨f,hf,fun z hz hzt _ => hr z (Finset.mem_erase.mpr ⟨hzt,hz⟩),rfl,rfl⟩,hw,?_⟩
    change colour A (output p f u) = bitColour p (!(!desired p b u))
    rw [Bool.not_not]
    exact hh
  forbidden e d hrel he hd := by
    obtain ⟨f,hf,hrest,rfl,rfl⟩ := hrel
    apply h.bad
    refine ⟨f,hf,?_⟩
    intro z hz
    by_cases hzt : z = t
    · subst z; exact he
    by_cases hzu : z = u
    · subst z
      change colour A (output p f u) = bitColour p (!(!desired p b u)) at hd
      rw [Bool.not_not] at hd
      exact hd
    exact hrest z hz hzt hzu

end
end NspFormalization.TernaryObstructionTransport

namespace NspFormalization.TernaryObstructionTransport
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport TransportQuotient
open TransportWitnessImage TransportReturns
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable (p : Word A) (K : AmbientClone A)

theorem oriented_actual (hp : Nonempty (Test p)) (c : Bool) : Nonempty (Test (oriented p c)) := by
  cases c
  · exact hp
  · exact opposite_actual hp

theorem oriented_recurrent (hr : Recurrent K p) (c : Bool) : Recurrent K (oriented p c) := by
  cases c
  · exact hr
  · exact recurrent_opposite p hr

/-- The two reverse witnesses in the rigid case, together with the diagonal
    witness, handle all four choices of presentation. -/
theorem reverse_witness (hp : Nonempty (Test p)) (U : FinitaryImplications.Witness K p (opposite p))
    (V : FinitaryImplications.Witness K (opposite p) p) (c d : Bool) :
    Nonempty (FinitaryImplications.Witness K (oriented p d) (oriented p c)) := by
  cases c <;> cases d
  · exact FinitaryImplications.implies_refl K hp
  · exact ⟨V⟩
  · exact ⟨U⟩
  · exact FinitaryImplications.implies_refl K (opposite_actual hp)

/-- Reorientation changes the state names but not the largest actual
    kernel, nor the action on its underlying sites. -/
theorem reorient_stabilizer (c : Bool) (x : Domain p) (a : Action K) :
    (kernel K (oriented p c)).r (act K (oriented p c) a (reorient p c x)) (reorient p c x) ↔
    (kernel K p).r (act K p a x) x := by
  cases c
  · rfl
  · exact RelativeNativeTransport.opposite_kernel K p (act K p a x) x

variable (b : BooleanTerms.Op (Fin 3))

theorem hits_iff {f : Operation X 3} (hf : K.allowed 3 f) (t : Triple p) :
    Hits p b f t ↔ state (op K p f hf t) = desired p b t := by
  change colour A (op K p f hf t).val = bitColour p (desired p b t) ↔ _
  rw [bitColour_state p (op K p f hf t)]
  exact ⟨fun h => bitColour_injective p h,congrArg (bitColour p)⟩

variable [DecidableEq (Triple p)]

/-- The actual transport theorem applies to each ordered pair of distinct
    tests in the same minimal obstruction, with its own orientation. -/
theorem pair_transport (B : Finset (Triple p)) (h : MinimalBad p K b B) (t u : Triple p)
    (ht : t ∈ B) (hu : u ∈ B) (hne : t ≠ u)
    (transitive : (binary K).EdgeTransitive) (hp : Nonempty (Test p)) (hr : Recurrent K p)
    (U : FinitaryImplications.Witness K p (opposite p)) (V : FinitaryImplications.Witness K (opposite p) p) :
    ∃ V' : FinitaryImplications.Witness K (oriented p (!desired p b u)) (oriented p (desired p b t)),
      Conclusion (pairWitness p K b B h t u ht hu hne) V' := by
  obtain ⟨V'⟩ := reverse_witness p K hp U V (desired p b t) (!desired p b u)
  exact ⟨V',transport _ V' transitive (oriented_actual p hp _) (oriented_actual p hp _)
    (oriented_recurrent p K hr _) (oriented_recurrent p K hr _)⟩

/-- Every allowed near-witness giving a straight corner of the actual
    relation has matched stabilizers in the ORIGINAL presentation. This
    remains applicable after changing the near-witness while preserving
    the bits on the finite test family. -/
theorem matched_outputs (B : Finset (Triple p)) (h : MinimalBad p K b B) (t u : Triple p)
    (ht : t ∈ B) (hu : u ∈ B) (hne : t ≠ u)
    (transitive : (binary K).EdgeTransitive) (hp : Nonempty (Test p)) (hr : Recurrent K p)
    (U : FinitaryImplications.Witness K p (opposite p)) (V : FinitaryImplications.Witness K (opposite p) p)
    (f : Operation X 3) (hf : K.allowed 3 f)
    (hrest : ∀ z ∈ B, z ≠ t → z ≠ u → Hits p b f z)
    (hstraight : state (reorient p (desired p b t) (op K p f hf t)) =
      state (reorient p (!desired p b u) (op K p f hf u))) :
    ∀ a : Action K, (kernel K p).r (act K p a (op K p f hf t)) (op K p f hf t) ↔
      (kernel K p).r (act K p a (op K p f hf u)) (op K p f hf u) := by
  obtain ⟨V',hV'⟩ := pair_transport p K b B h t u ht hu hne transitive hp hr U V
  obtain ⟨_,_,_,_,_,_,hm,_⟩ := hV'
  let x := op K p f hf t
  let y := op K p f hf u
  let x' := reorient p (desired p b t) x
  let y' := reorient p (!desired p b u) y
  have hrel : rel (pairWitness p K b B h t u ht hu hne) x' y' :=
    ⟨f,hf,hrest,rfl,rfl⟩
  have he := hm x' y' ⟨saturation_contains _ _ hrel,hstraight⟩
  intro a
  exact (reorient_stabilizer p K _ x a).symm.trans ((he a).trans (reorient_stabilizer p K _ y a))

/-- A deletion witness at the second test is a straight 00 output pair.
    Any other operation keeping the same bits on the family can be used
    instead of that deletion witness. -/
theorem deletion_straight (B : Finset (Triple p)) (h : MinimalBad p K b B) (t u : Triple p)
    (ht : t ∈ B) (hne : t ≠ u) (f : Operation X 3) (hf : K.allowed 3 f)
    (hrest : ∀ z ∈ B.erase u, Hits p b f z) :
    state (reorient p (desired p b t) (op K p f hf t)) =
      state (reorient p (!desired p b u) (op K p f hf u)) := by
  have ht' := (hits_iff p K b hf t).mp (hrest t (Finset.mem_erase.mpr ⟨hne,ht⟩))
  have hw := wrong_colour p K b hf u (omitted_fails p K b B h hf hrest)
  have hu' : state (op K p f hf u) = !desired p b u :=
    bitColour_injective p ((bitColour_state p (op K p f hf u)).symm.trans hw)
  exact ((reorient_false p _ _).mpr ht').trans ((reorient_false p _ _).mpr hu').symm

/-- The matched output assertion needs no choice of a particular
    deletion witness: it holds for every operation meeting the remaining
    pins. -/
theorem matched_deletion (B : Finset (Triple p)) (h : MinimalBad p K b B) (t u : Triple p)
    (ht : t ∈ B) (hu : u ∈ B) (hne : t ≠ u)
    (transitive : (binary K).EdgeTransitive) (hp : Nonempty (Test p)) (hr : Recurrent K p)
    (U : FinitaryImplications.Witness K p (opposite p)) (V : FinitaryImplications.Witness K (opposite p) p)
    (f : Operation X 3) (hf : K.allowed 3 f) (hrest : ∀ z ∈ B.erase u, Hits p b f z) :
    ∀ a : Action K, (kernel K p).r (act K p a (op K p f hf t)) (op K p f hf t) ↔
      (kernel K p).r (act K p a (op K p f hf u)) (op K p f hf u) :=
  matched_outputs p K b B h t u ht hu hne transitive hp hr U V f hf
    (fun z hz _ hzu => hrest z (Finset.mem_erase.mpr ⟨hzu,hz⟩))
    (deletion_straight p K b B h t u ht hne f hf hrest)

end
end NspFormalization.TernaryObstructionTransport
