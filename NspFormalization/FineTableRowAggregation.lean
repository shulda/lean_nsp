import NspFormalization.TernaryObstructionTransport

namespace NspFormalization.FineTableRowAggregation
noncomputable section
open BinaryExtraction FinitaryImplications FinitarySiteTransport RelativeOperations
open TernaryObstructionTransport
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}

/-- A typed input word of arbitrary arity, without any restriction on its
    number of distinct colours. -/
structure FineWord (A : Palette S X) (n : Nat) where
  s : S
  t : S
  letters : Fin n → A.Colour s t

namespace FineWord
variable {n : Nat}

def encode (W : FineWord A n) : Σ s : S, Σ t : S, Fin n → A.Colour s t :=
  ⟨W.s,W.t,W.letters⟩

theorem encode_injective : Function.Injective (encode (A := A) (n := n)) := by
  intro a b h
  cases a; cases b
  cases h
  rfl

instance [Finite S] [∀ s t, Finite (A.Colour s t)] : Finite (FineWord A n) :=
  Finite.of_injective encode encode_injective

instance [Countable S] [∀ s t, Finite (A.Colour s t)] : Countable (FineWord A n) :=
  Function.Injective.countable encode_injective

end FineWord

variable {n : Nat}

abbrev Row (W : FineWord A n) := {e : Fin n → Edge X W.s W.t //
  ∀ i, colour A (e i) = W.letters i}


def eval (W : FineWord A n) (f : Operation X n) (r : Row W) : A.Colour W.s W.t :=
  colour A (edgeOp f r.val)

def Value (W : FineWord A n) (f : Operation X n) (c : A.Colour W.s W.t) : Prop :=
  ∀ r : Row W, eval W f r = c

def Uniform (W : FineWord A n) (f : Operation X n) : Prop :=
  ∀ r s : Row W, eval W f r = eval W f s

/-- Preserve every already constant row, including its precise value. -/
def Keeps (f g : Operation X n) : Prop :=
  ∀ (W : FineWord A n) c, Value W f c → Value W g c

theorem Value.uniform {W : FineWord A n} {f : Operation X n} {c : A.Colour W.s W.t}
    (h : Value W f c) : Uniform W f := fun r s => (h r).trans (h s).symm

theorem Keeps.refl (f : Operation X n) : Keeps (A := A) f f := fun _ _ h => h

theorem Keeps.trans {f g h : Operation X n} (h₁ : Keeps (A := A) f g)
    (h₂ : Keeps (A := A) g h) : Keeps (A := A) f h := fun W c hc => h₂ W c (h₁ W c hc)

theorem Keeps.uniform {f g : Operation X n} (h : Keeps (A := A) f g)
    (W : FineWord A n) (hu : Uniform W f) : Uniform W g := by
  intro r s
  exact ((h W (eval W f r) (fun t => hu t r)) r).trans
    ((h W (eval W f r) (fun t => hu t r)) s).symm

theorem eval_letter (W : FineWord A n) {f : Operation X n} (hf : ListPreserving A f)
    (r : Row W) : ∃ i, eval W f r = W.letters i := by
  obtain ⟨i,hi⟩ := edgeOp_colour hf r.val
  exact ⟨i,hi.trans (r.property i)⟩

/-- Actual precomposition, independently in every argument position. -/
def precompose (f : Operation X n) (a : Fin n → Relabelling A) : Operation X n :=
  compose f (fun i => postcompose (a i) (projection i))

theorem precompose_preserves {f : Operation X n} (hf : ListPreserving A f)
    (a : Fin n → Relabelling A) : ListPreserving A (precompose f a) :=
  compose_preserves hf (fun i => postcompose_preserves (a i) (projection_preserves i))

def move (W : FineWord A n) (a : Fin n → Relabelling A) (r : Row W) : Row W :=
  ⟨fun i => mapEdge (a i) (r.val i),fun i => (colour_mapEdge _ _).trans (r.property i)⟩

theorem eval_precompose (W : FineWord A n) (f : Operation X n)
    (a : Fin n → Relabelling A) (r : Row W) :
    eval W (precompose f a) r = eval W f (move W a r) := rfl

theorem precompose_keeps (f : Operation X n) (a : Fin n → Relabelling A) :
    Keeps (A := A) f (precompose f a) := fun W _ h r => h (move W a r)

theorem align (ht : (full A).EdgeTransitive) (W : FineWord A n) (r s : Row W) :
    ∃ a : Fin n → Relabelling A, move W a r = s := by
  classical
  have h (i : Fin n) := ht W.s W.t (r.val i) (s.val i) ((r.property i).trans (s.property i).symm)
  choose a _ ha using h
  exact ⟨a,Subtype.ext (funext ha)⟩

theorem conjugate_hits (ht : (full A).EdgeTransitive) (W : FineWord A n)
    {f : Operation X n} (hf : ListPreserving A f) (r s : Row W) :
    ∃ g : Operation X n, ListPreserving A g ∧ Keeps (A := A) f g ∧
      eval W g r = eval W f s := by
  obtain ⟨a,ha⟩ := align ht W r s
  exact ⟨precompose f a,precompose_preserves hf a,precompose_keeps f a,
    (eval_precompose W f a r).trans (congrArg (eval W f) ha)⟩

/-- Composition of arbitrary real rows with an arbitrary outer list
    polymorphism preserves any common fixed output colour. -/
theorem compose_keeps {m : Nat} {f : Operation X n} {h : Operation X m}
    (hh : ListPreserving A h) (gs : Fin m → Operation X n)
    (hg : ∀ i, Keeps (A := A) f (gs i)) : Keeps (A := A) f (compose h gs) := by
  intro W c hc r
  obtain ⟨i,hi⟩ := edgeOp_colour hh (fun i => edgeOp (gs i) r.val)
  exact hi.trans (hg i W c hc r)

/-- A fixed output on one real row is a two-evaluation finite condition. -/
def colourCondition (W : FineWord A n) (r : Row W) (c : A.Colour W.s W.t) :
    FiniteCondition A (Power X n) where
  support := [⟨W.s,fun i => (r.val i).1⟩,⟨W.t,fun i => (r.val i).2⟩]
  test f := eval W f r = c
  invariant := by
    intro f g h hf
    exact (h W.s W.t (fun i => (r.val i).1) (fun i => (r.val i).2)
      (by simp) (by simp)).symm.trans hf

/-- Pin all the existing uniform word values and, simultaneously, a
    prescribed value at every test of a specified word. -/
theorem compact_values [Countable S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (W : FineWord A n)
    (f : Operation X n) (c : A.Colour W.s W.t)
    (hsat : ∀ rs : List (Row W), ∃ g : Operation X n, ListPreserving A g ∧
      Keeps (A := A) f g ∧ ∀ r ∈ rs, eval W g r = c) :
    ∃ g : Operation X n, ListPreserving A g ∧ Keeps (A := A) f g ∧ Value W g c := by
  classical
  let P := (Σ V : FineWord A n, {d : A.Colour V.s V.t // Value V f d} × Row V)
  let C : Sum P (Row W) → FiniteCondition A (Power X n) := fun q => match q with
    | .inl ⟨V,d,r⟩ => colourCondition V r d.val
    | .inr r => colourCondition W r c
  have sat (qs : List (Sum (EvalPair X n) (Sum P (Row W)))) :
      ∃ g : Operation X n, Pins (emptyFrame X) g ∧ ∀ q ∈ qs, (operationCondition C q).test g := by
    let pick : Sum (EvalPair X n) (Sum P (Row W)) → Option (Row W) := fun q => match q with
      | .inr (.inr r) => some r
      | _ => none
    obtain ⟨g,hg,hk,hr⟩ := hsat (qs.filterMap pick)
    refine ⟨g,fun _ x => PEmpty.elim x,?_⟩
    intro q hq
    rcases q with p | (⟨V,d,r⟩ | r)
    · exact hg p
    · exact hk V d.val d.property r
    · exact hr r (List.mem_filterMap.mpr ⟨.inr (.inr r),hq,rfl⟩)
  obtain ⟨g,_,hg,ht⟩ := operation_compactness (emptyFrame X) ⟨[],fun ⟨_,x⟩ => PEmpty.elim x⟩ hh C sat
  exact ⟨g,hg,fun V d hd r => ht (.inl ⟨V,⟨d,hd⟩,r⟩),fun r => ht (.inr r)⟩

/-- The actual typed word of an arbitrary Boolean word on a fine pair. -/
def bitWord (p : Word A) (b : Fin n → Bool) : FineWord A n :=
  ⟨p.s,p.t,fun i => bitColour p (b i)⟩

def bitDomain (p : Word A) (b : Fin n → Bool) (r : Row (bitWord p b)) : Fin n → Domain p :=
  fun i => ⟨r.val i,by
    have e : colour A (s := p.s) (t := p.t) (r.val i) = bitColour p (b i) := r.property i
    cases h : b i
    · exact Or.inl (e.trans (congrArg (bitColour p) h))
    · exact Or.inr (e.trans (congrArg (bitColour p) h))⟩

theorem bitDomain_states (p : Word A) (b : Fin n → Bool) (r : Row (bitWord p b)) :
    (fun i => state (bitDomain p b r i)) = b := by
  funext i
  exact bitColour_injective p ((bitColour_state p (bitDomain p b r i)).symm.trans (r.property i))

def bitRow (p : Word A) (xs : Fin n → Domain p) : Row (bitWord p (fun i => state (xs i))) :=
  ⟨fun i => (xs i).val,fun i => bitColour_state p (xs i)⟩

/-- The preferred bit absorbs the other bit on both ordered mixed words. -/
theorem preferred_absorbs (p : Word A) {h : Operation X 2} (hh : ListPreserving A h)
    (d : Bool) (hm : ∀ x y : Domain p, state x ≠ state y →
      state (RelativeNativeTransport.combine (unrestrictedClone A) p h hh x y) = d)
    (x y : Domain p) (he : state x = d ∨ state y = d) :
    state (RelativeNativeTransport.combine (unrestrictedClone A) p h hh x y) = d := by
  by_cases e : state x = state y
  · have hx : state x = d := he.elim id (fun e' => e.trans e')
    have hy : state y = d := e.symm.trans hx
    exact (RelativeNativeTransport.combine_choice (unrestrictedClone A) p h hh x y).elim
      (fun e' => e'.trans hx) (fun e' => e'.trans hy)
  · exact hm x y e

theorem eval_merge (W : FineWord A n) (h : Operation X 2) (f g : Operation X n) (r : Row W) :
    eval W (compose h (two f g)) r =
      colour A (applyEdge h (edgeOp f r.val) (edgeOp g r.val)) := by
  change colour A (edgeOp h (fun i => edgeOp (two f g i) r.val)) = _
  rw [← edgeOp_two]
  apply congrArg (colour A (s := W.s) (t := W.t))
  apply congrArg (edgeOp h)
  funext i
  rcases fin2_cases i with rfl | rfl <;> simp only [two_zero,two_one]

theorem preferred_merge (p : Word A) (b : Fin n → Bool) {h : Operation X 2}
    (hh : ListPreserving A h) (d : Bool)
    (hm : ∀ x y : Domain p, state x ≠ state y →
      state (RelativeNativeTransport.combine (unrestrictedClone A) p h hh x y) = d)
    {f g : Operation X n} (hf : ListPreserving A f) (hg : ListPreserving A g)
    (r : Row (bitWord p b))
    (he : eval (bitWord p b) f r = bitColour p d ∨ eval (bitWord p b) g r = bitColour p d) :
    eval (bitWord p b) (compose h (two f g)) r = bitColour p d := by
  let x := FinitarySiteTransport.op (unrestrictedClone A) p f hf (bitDomain p b r)
  let y := FinitarySiteTransport.op (unrestrictedClone A) p g hg (bitDomain p b r)
  have he' : state x = d ∨ state y = d := by
    rcases he with e | e
    · exact Or.inl (bitColour_injective p ((bitColour_state p x).symm.trans e))
    · exact Or.inr (bitColour_injective p ((bitColour_state p y).symm.trans e))
  rw [eval_merge]
  change colour A (applyEdge h x.val y.val) = bitColour p d
  rw [← RelativeNativeTransport.combine_colour (unrestrictedClone A) p h hh x y,bitColour_state]
  exact congrArg (bitColour p) (preferred_absorbs p hh d hm x y he')

/-- Fold finitely many independently precomposed rows, using the
    preferred bit only at the specified word. Every other previously
    constant word retains its precise value. -/
theorem finite_preferred (ht : (full A).EdgeTransitive) (p : Word A) (b : Fin n → Bool)
    {h : Operation X 2} (hh : ListPreserving A h) (d : Bool)
    (hm : ∀ x y : Domain p, state x ≠ state y →
      state (RelativeNativeTransport.combine (unrestrictedClone A) p h hh x y) = d)
    {f : Operation X n} (hf : ListPreserving A f) (r₀ : Row (bitWord p b))
    (h₀ : eval (bitWord p b) f r₀ = bitColour p d) (rs : List (Row (bitWord p b))) :
    ∃ g : Operation X n, ListPreserving A g ∧ Keeps (A := A) f g ∧
      ∀ r ∈ rs, eval (bitWord p b) g r = bitColour p d := by
  induction rs with
  | nil => exact ⟨f,hf,Keeps.refl f,by simp⟩
  | cons r rs ih =>
    obtain ⟨g,hg,hk,hr⟩ := ih
    obtain ⟨j,hj,hkj,hjr⟩ := conjugate_hits ht (bitWord p b) hf r r₀
    have pres : ∀ i, ListPreserving A (two g j i) := by
      intro i; rcases fin2_cases i with rfl | rfl; exact hg; exact hj
    have keeps : ∀ i, Keeps (A := A) f (two g j i) := by
      intro i; rcases fin2_cases i with rfl | rfl; exact hk; exact hkj
    refine ⟨compose h (two g j),compose_preserves hh pres,compose_keeps hh _ keeps,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact preferred_merge p b hh d hm hg hj z (Or.inr (hjr.trans h₀))
    · exact preferred_merge p b hh d hm hg hj z (Or.inl (hr z hz))

/-- A nonrigid pair permits promotion of each of its words. This does not
    assume a canonical operation on any other pair. -/
theorem nonrigid_word [Countable S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (p : Word A)
    (hm : RelativeNativeTransport.MixedConstant (unrestrictedClone A) p) (b : Fin n → Bool)
    {f : Operation X n} (hf : ListPreserving A f) :
    ∃ g : Operation X n, ListPreserving A g ∧ Keeps (A := A) f g ∧ Uniform (bitWord p b) g := by
  classical
  obtain ⟨h,hp,d,hd⟩ := hm
  by_cases he : ∃ r : Row (bitWord p b), eval (bitWord p b) f r = bitColour p d
  · obtain ⟨r,hr⟩ := he
    obtain ⟨g,hg,hk,hv⟩ := compact_values hh (bitWord p b) f (bitColour p d)
      (finite_preferred (full_edge_transitive hh) p b hp d hd hf r hr)
    exact ⟨g,hg,hk,hv.uniform⟩
  · have hv : Value (bitWord p b) f (bitColour p (!d)) := by
      intro r
      obtain ⟨i,hi⟩ := eval_letter (bitWord p b) hf r
      change eval (bitWord p b) f r = bitColour p (b i) at hi
      have ne : b i ≠ d := fun e => he ⟨r,hi.trans (congrArg (bitColour p) e)⟩
      have complement (a c : Bool) : a ≠ c → a = !c := by
        cases a <;> cases c <;> decide
      have eq : b i = !d := complement _ _ ne
      exact hi.trans (congrArg (bitColour p) eq)
    exact ⟨f,hf,Keeps.refl f,hv.uniform⟩

/-- Uniformize a finite collection of words on the same pair. -/
theorem nonrigid_words [Countable S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (p : Word A)
    (hm : RelativeNativeTransport.MixedConstant (unrestrictedClone A) p)
    (bs : List (Fin n → Bool)) {f : Operation X n} (hf : ListPreserving A f) :
    ∃ g : Operation X n, ListPreserving A g ∧ Keeps (A := A) f g ∧
      ∀ b ∈ bs, Uniform (bitWord p b) g := by
  induction bs generalizing f with
  | nil => exact ⟨f,hf,Keeps.refl f,by simp⟩
  | cons b bs ih =>
    obtain ⟨g,hg,hk,hu⟩ := ih hf
    obtain ⟨j,hj,hkj,huj⟩ := nonrigid_word hh p hm b hg
    refine ⟨j,hj,hk.trans hkj,?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact huj
    · exact hkj.uniform _ (hu c hc)

theorem nonrigid_pair [Countable S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (p : Word A)
    (hm : RelativeNativeTransport.MixedConstant (unrestrictedClone A) p)
    {f : Operation X n} (hf : ListPreserving A f) :
    ∃ g : Operation X n, ListPreserving A g ∧ Keeps (A := A) f g ∧
      ∀ b : Fin n → Bool, Uniform (bitWord p b) g := by
  classical
  let bs : List (Fin n → Bool) := Finset.univ.toList
  obtain ⟨g,hg,hk,hu⟩ := nonrigid_words hh p hm bs hf
  exact ⟨g,hg,hk,fun b => hu b (by simp [bs])⟩

/-- The nonrigid stage retains exact values, not just uniformity, on
    every word already settled before the stage. -/
theorem nonrigid_family [Countable S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
    (P : List (Word A)) (hP : ∀ p ∈ P, RelativeNativeTransport.MixedConstant (unrestrictedClone A) p)
    {f : Operation X n} (hf : ListPreserving A f) :
    ∃ g : Operation X n, ListPreserving A g ∧ Keeps (A := A) f g ∧
      ∀ p ∈ P, ∀ b : Fin n → Bool, Uniform (bitWord p b) g := by
  induction P generalizing f with
  | nil => exact ⟨f,hf,Keeps.refl f,by simp⟩
  | cons p P ih =>
    obtain ⟨g,hg,hk,hu⟩ := ih (fun q hq => hP q (List.mem_cons_of_mem _ hq)) hf
    obtain ⟨j,hj,hkj,huj⟩ := nonrigid_pair hh p (hP p (List.mem_cons_self ..)) hg
    refine ⟨j,hj,hk.trans hkj,?_⟩
    intro q hq b
    rcases List.mem_cons.mp hq with rfl | hq
    · exact huj b
    · exact hkj.uniform _ (hu q hq b)

end
end NspFormalization.FineTableRowAggregation
