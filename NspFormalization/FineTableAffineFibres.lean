import NspFormalization.FineTableRowAggregation
import NspFormalization.FineTableMinors

namespace NspFormalization.FineTableAffineFibres
noncomputable section

section BooleanRows
universe z y
variable {T : Type z}

/-- The pointwise ternary Boolean minority operation. -/
def parity (a b c : T → Bool) : T → Bool := fun x => Bool.xor (Bool.xor (a x) (b x)) (c x)

def Affine (R : Set (T → Bool)) : Prop :=
  ∀ a ∈ R, ∀ b ∈ R, ∀ c ∈ R, parity a b c ∈ R

theorem parity_cancel (a b c : T → Bool) : parity (parity a b c) b c = a := by
  funext x
  unfold parity
  cases a x <;> cases b x <;> cases c x <;> rfl

theorem parity_equal (a b c : T → Bool) (x : T) (h : a x = b x) :
    parity a b c x = c x := by
  unfold parity
  rw [h]
  cases b x <;> cases c x <;> rfl

/-- The evaluation fibre through an actual row at two specified tests. -/
def Fibre (R : Set (T → Bool)) (seed : R) (t u : T) :=
  {a : R // a.val t = seed.val t ∧ a.val u = seed.val u}

/-- Translation by a representative of each evaluation pattern embeds the
    whole affine row space into four copies of any nonempty fibre. -/
theorem fibre_infinite (R : Set (T → Bool)) (hR : Affine R) [Infinite R]
    (seed : R) (t u : T) : Infinite (Fibre R seed t u) := by
  classical
  by_contra hn
  let : Finite (Fibre R seed t u) := not_infinite_iff_finite.mp hn
  let pattern (r : R) : Bool × Bool := (r.val t,r.val u)
  let rep (p : Bool × Bool) : R := if h : ∃ r : R, pattern r = p then Classical.choose h else seed
  have rep_pattern (r : R) : pattern (rep (pattern r)) = pattern r := by
    have h : ∃ s : R, pattern s = pattern r := ⟨r,rfl⟩
    rw [show rep (pattern r) = Classical.choose h from dite_eq_left h]
    exact Classical.choose_spec h
  let move (r : R) : Fibre R seed t u :=
    ⟨⟨parity r.val (rep (pattern r)).val seed.val,
      hR _ r.property _ (rep (pattern r)).property _ seed.property⟩,
      parity_equal _ _ _ t (congrArg Prod.fst (rep_pattern r)).symm,
      parity_equal _ _ _ u (congrArg Prod.snd (rep_pattern r)).symm⟩
  let enc (r : R) : (Bool × Bool) × Fibre R seed t u := (pattern r,move r)
  have inj : Function.Injective enc := by
    intro a b h
    have hp : pattern a = pattern b := congrArg Prod.fst h
    have hm : parity a.val (rep (pattern a)).val seed.val =
        parity b.val (rep (pattern b)).val seed.val :=
      congrArg (fun z => z.2.val.val) h
    rw [← hp] at hm
    have eq := congrArg (fun v => parity v (rep (pattern a)).val seed.val) hm
    rw [parity_cancel,parity_cancel] at eq
    exact Subtype.ext eq
  exact (not_infinite_iff_finite.mpr (Finite.of_injective enc inj)) (inferInstance : Infinite R)

/-- In particular, two different rows can be chosen in the prescribed
    fibre, and their difference is witnessed at a third actual test. -/
theorem differing_rows (R : Set (T → Bool)) (hR : Affine R) [Infinite R]
    (seed : R) (t u : T) : ∃ a b : R, ∃ v : T,
      a.val t = seed.val t ∧ b.val t = seed.val t ∧
      a.val u = seed.val u ∧ b.val u = seed.val u ∧ a.val v ≠ b.val v := by
  classical
  let := fibre_infinite R hR seed t u
  let s : Fibre R seed t u := ⟨seed,rfl,rfl⟩
  obtain ⟨r,hr⟩ := exists_ne s
  have hne : r.val.val ≠ seed.val := fun h => hr (Subtype.ext (Subtype.ext h))
  have hv : ∃ v, r.val.val v ≠ seed.val v := by
    by_contra hn
    apply hne
    funext x
    by_contra h
    exact hn ⟨x,h⟩
  obtain ⟨v,hv⟩ := hv
  exact ⟨r.val,seed,v,r.property.1,rfl,r.property.2,rfl,hv⟩

variable {G : Type y}

/-- Invariance under all specified moves. No group theorem is built into
    this definition. -/
def Invariant (act : G → T → T) (E : Setoid T) : Prop :=
  ∀ g x y, E.r x y → E.r (act g x) (act g y)

/-- The precise finite-quotient premise needed for the row-space proof. -/
def NoFinitePartition (act : G → T → T) : Prop :=
  ∀ E : Setoid T, Invariant act E → Finite (Quotient E) → ∀ x y, E.r x y

/-- A finite move-closed family of rows induces a finite invariant
    evaluation partition. Hence any nonconstant member makes that family
    infinite whenever finite invariant partitions are trivial. -/
theorem infinite_of_nonconstant (R : Set (T → Bool)) (act : G → T → T)
    (hclosed : ∀ a ∈ R, ∀ g, a ∘ act g ∈ R)
    (hno : NoFinitePartition act) (seed : R) (t u : T)
    (hne : seed.val t ≠ seed.val u) : Infinite R := by
  classical
  by_contra hn
  let : Finite R := not_infinite_iff_finite.mp hn
  let profile (x : T) : R → Bool := fun r => r.val x
  let E : Setoid T := Setoid.ker profile
  have inv : Invariant act E := by
    intro g x y he
    change profile x = profile y at he
    change profile (act g x) = profile (act g y)
    funext r
    exact congrFun he ⟨r.val ∘ act g,hclosed r.val r.property g⟩
  let q : Quotient E → (R → Bool) := Quotient.lift profile (fun _ _ h => h)
  have inj : Function.Injective q := by
    intro a b h
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y => exact Quotient.sound h
  have fin : Finite (Quotient E) := Finite.of_injective q inj
  exact hne (congrFun (hno E inv fin t u) seed)

end BooleanRows

open BinaryExtraction FinitaryImplications FinitarySiteTransport RelativeOperations
open TernaryObstructionTransport BooleanTerms FineTableMinors FineTableRowAggregation
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}

/-- Both output colours live in the selected actual typed word's palette. -/
def outputPair (W : FineWord A 3) (a b : A.Colour W.s W.t) (ne : a ≠ b) : Word A :=
  ⟨W.s,W.t,a,b,ne⟩

/-- A Boolean row is included only when an actual list-preserving
    operation realizes it and keeps every prior constant word value. -/
def Rows (W : FineWord A 3) (a b : A.Colour W.s W.t) (ne : a ≠ b)
    (f : Operation X 3) : Set (Row W → Bool) :=
  {r | ∃ g : Operation X 3, ListPreserving A g ∧ Keeps (A := A) f g ∧
    ∀ x : Row W, eval W g x = bitColour (outputPair W a b ne) (r x)}

/-- Exact earlier word values already pin every pair table read by the
    original operation. -/
theorem keeps_reads {f g : Operation X 3} (h : Keeps (A := A) f g)
    (p : Word A) (b : Op (Fin 3)) (hf : Reads p f b) : Reads p g b := by
  intro xs
  let word := bitWord p (fun i => state (xs i))
  have value : Value word f (bitColour p (b (fun i => state (xs i)))) := by
    intro r
    exact (hf (bitDomain p (fun i => state (xs i)) r)).trans
      (congrArg (fun c => bitColour p (b c)) (bitDomain_states p _ r))
  exact h word _ value (bitRow p xs)

/-- Realizing operations can be combined by their actual outer minority
    operation; their two-output rows are closed under pointwise parity. -/
theorem rows_affine (W : FineWord A 3) (a b : A.Colour W.s W.t) (ne : a ≠ b)
    {f : Operation X 3} (hf : ListPreserving A f)
    (hm : Reads (outputPair W a b ne) f minority) : Affine (Rows W a b ne f) := by
  intro r hr s hs t ht
  obtain ⟨g,hg,hkg,eg⟩ := hr
  obtain ⟨j,hj,hkj,ej⟩ := hs
  obtain ⟨k,hk,hkk,ek⟩ := ht
  let gs : Fin 3 → Operation X 3 := Fin.cases g (Fin.cases j (fun _ => k))
  have pres (i : Fin 3) : ListPreserving A (gs i) := by
    rcases fin3_cases i with rfl | rfl | rfl
    · exact hg
    · exact hj
    · exact hk
  have keep (i : Fin 3) : Keeps (A := A) f (gs i) := by
    rcases fin3_cases i with rfl | rfl | rfl
    · exact hkg
    · exact hkj
    · exact hkk
  refine ⟨compose f gs,compose_preserves hf pres,compose_keeps hf gs keep,?_⟩
  intro x
  let p := outputPair W a b ne
  let bits : Fin 3 → Bool := Fin.cases (r x) (Fin.cases (s x) (fun _ => t x))
  have eb (i : Fin 3) : colour A (edgeOp (gs i) x.val) = bitColour p (bits i) := by
    rcases fin3_cases i with rfl | rfl | rfl
    · exact eg x
    · exact ej x
    · exact ek x
  let ds (i : Fin 3) : Domain p := ⟨edgeOp (gs i) x.val,by
    cases h : bits i
    · exact Or.inl ((eb i).trans (congrArg (bitColour p) h))
    · exact Or.inr ((eb i).trans (congrArg (bitColour p) h))⟩
  have st : (fun i => state (ds i)) = bits := by
    funext i
    exact bitColour_injective p ((bitColour_state p (ds i)).symm.trans (eb i))
  exact (hm ds).trans (congrArg (fun c => bitColour p (minority c)) st)

/-- Independent preautomorphisms preserve the entire family, not only
    the orbit of the original realizing operation. -/
theorem rows_move (W : FineWord A 3) (a b : A.Colour W.s W.t) (ne : a ≠ b)
    (f : Operation X 3) (r : Row W → Bool) (hr : r ∈ Rows W a b ne f)
    (as : Fin 3 → Relabelling A) : r ∘ move W as ∈ Rows W a b ne f := by
  obtain ⟨g,hg,hkeep,he⟩ := hr
  exact ⟨precompose g as,precompose_preserves hg as,hkeep.trans (precompose_keeps g as),
    fun x => (eval_precompose W g as x).trans (he (move W as x))⟩

/-- The actual two-valued realization of the seed row. -/
theorem seed_mem (W : FineWord A 3) (a b : A.Colour W.s W.t) (ne : a ≠ b)
    {f : Operation X 3} (hf : ListPreserving A f)
    (hab : ∀ x : Row W, eval W f x = a ∨ eval W f x = b) :
    ∃ r : Rows W a b ne f, ∀ x, eval W f x = bitColour (outputPair W a b ne) (r.val x) := by
  classical
  let r (x : Row W) : Bool := if eval W f x = a then false else true
  have h (x : Row W) : eval W f x = bitColour (outputPair W a b ne) (r x) := by
    rcases hab x with e | e
    · simp [r,e,bitColour,outputPair]
    · simp [r,e,ne.symm,bitColour,outputPair]
  exact ⟨⟨r,f,hf,Keeps.refl f,h⟩,h⟩

/-- The precise geometric premise for infinitely many two-valued rows. -/
theorem actual_rows_infinite (W : FineWord A 3) (a b : A.Colour W.s W.t) (ne : a ≠ b)
    {f : Operation X 3} (hf : ListPreserving A f)
    (hab : ∀ x : Row W, eval W f x = a ∨ eval W f x = b)
    (hno : NoFinitePartition (move W)) (t u : Row W)
    (ht : eval W f t = a) (hu : eval W f u = b) : Infinite (Rows W a b ne f) := by
  obtain ⟨r,hr⟩ := seed_mem W a b ne hf hab
  apply infinite_of_nonconstant _ (move W) (rows_move W a b ne f) hno r t u
  intro e
  apply ne
  exact ht.symm.trans ((hr t).trans ((congrArg (bitColour (outputPair W a b ne)) e).trans
    ((hr u).symm.trans hu)))

/-- Two genuine realizing operations with both seed hits retained and
    differing output at a third test. All earlier word values stay fixed. -/
theorem actual_differing_rows (W : FineWord A 3) (a b : A.Colour W.s W.t) (ne : a ≠ b)
    {f : Operation X 3} (hf : ListPreserving A f)
    (hm : Reads (outputPair W a b ne) f minority)
    (hab : ∀ x : Row W, eval W f x = a ∨ eval W f x = b)
    (hinf : Infinite (Rows W a b ne f)) (t u : Row W)
    (ht : eval W f t = a) (hu : eval W f u = b) :
    ∃ g h : Operation X 3, ListPreserving A g ∧ ListPreserving A h ∧
      Keeps (A := A) f g ∧ Keeps (A := A) f h ∧
      eval W g t = a ∧ eval W h t = a ∧ eval W g u = b ∧ eval W h u = b ∧
      ∃ v : Row W, (eval W g v = a ∧ eval W h v = b) ∨
        (eval W g v = b ∧ eval W h v = a) := by
  let := hinf
  obtain ⟨r,hr⟩ := seed_mem W a b ne hf hab
  obtain ⟨r₁,r₂,v,e₁,e₂,e₃,e₄,ev⟩ := differing_rows _ (rows_affine W a b ne hf hm) r t u
  obtain ⟨g,hg,hkg,eg⟩ := r₁.property
  obtain ⟨h,hh,hkh,eh⟩ := r₂.property
  let p := outputPair W a b ne
  have first : r.val t = false := bitColour_injective p ((hr t).symm.trans ht)
  have second : r.val u = true := bitColour_injective p ((hr u).symm.trans hu)
  refine ⟨g,h,hg,hh,hkg,hkh,?_,?_,?_,?_,v,?_⟩
  · exact (eg t).trans (congrArg (bitColour p) (e₁.trans first))
  · exact (eh t).trans (congrArg (bitColour p) (e₂.trans first))
  · exact (eg u).trans (congrArg (bitColour p) (e₃.trans second))
  · exact (eh u).trans (congrArg (bitColour p) (e₄.trans second))
  cases e : r₁.val v <;> cases e' : r₂.val v
  · exact (ev (e.trans e'.symm)).elim
  · exact Or.inl ⟨(eg v).trans (congrArg (bitColour p) e),(eh v).trans (congrArg (bitColour p) e')⟩
  · exact Or.inr ⟨(eg v).trans (congrArg (bitColour p) e),(eh v).trans (congrArg (bitColour p) e')⟩
  · exact (ev (e.trans e'.symm)).elim

end
end NspFormalization.FineTableAffineFibres
