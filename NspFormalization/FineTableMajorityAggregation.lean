import NspFormalization.FineTableBinaryPromotion

namespace NspFormalization.FineTableMajorityAggregation
noncomputable section
open BinaryExtraction FinitaryImplications FinitarySiteTransport RelativeOperations
open TernaryObstructionTransport BooleanTerms FineTableMinors FineTableRowAggregation
open FineTableBinaryPromotion
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}

/-- Previously uniform words remain uniform, even if their values change. -/
def KeepsUniform {n : Nat} (f g : Operation X n) : Prop :=
  ∀ W : FineWord A n, Uniform W f → Uniform W g

theorem KeepsUniform.refl {n : Nat} (f : Operation X n) : KeepsUniform (A := A) f f :=
  fun _ h => h

theorem KeepsUniform.trans {n : Nat} {f g h : Operation X n} (h₁ : KeepsUniform (A := A) f g)
    (h₂ : KeepsUniform (A := A) g h) : KeepsUniform (A := A) f h := fun W hu => h₂ W (h₁ W hu)

/-- Exact preservation of the specified Boolean table, wherever it holds. -/
def KeepsRule (b : Op (Fin 3)) (f g : Operation X 3) : Prop :=
  ∀ p : Word A, Reads p f b → Reads p g b

/-- Equality of colours at two actual rows of the same word is a finite
    condition, independently of the common value. -/
def equalCondition {n : Nat} (W : FineWord A n) (r s : Row W) :
    FiniteCondition A (Power X n) where
  support := [⟨W.s,fun i => (r.val i).1⟩,⟨W.t,fun i => (r.val i).2⟩,
    ⟨W.s,fun i => (s.val i).1⟩,⟨W.t,fun i => (s.val i).2⟩]
  test f := eval W f r = eval W f s
  invariant := by
    intro f g h he
    exact (h W.s W.t (fun i => (r.val i).1) (fun i => (r.val i).2)
      (by simp) (by simp)).symm.trans (he.trans (h W.s W.t (fun i => (s.val i).1)
      (fun i => (s.val i).2) (by simp) (by simp)))

/-- Compactness with equality pins on earlier words and exact pins on
    designated pair tables. The designated word is given a fixed value. -/
theorem compact_uniform [Finite S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (W : FineWord A 3)
    (f : Operation X 3) (b : Op (Fin 3)) (c : A.Colour W.s W.t)
    (hsat : ∀ rs : List (Row W), ∃ g : Operation X 3, ListPreserving A g ∧
      KeepsUniform (A := A) f g ∧ KeepsRule (A := A) b f g ∧ ∀ r ∈ rs, eval W g r = c) :
    ∃ g : Operation X 3, ListPreserving A g ∧ KeepsUniform (A := A) f g ∧
      KeepsRule (A := A) b f g ∧ Value W g c := by
  classical
  let : Finite (Word A) := finite_pairs
  let E := Σ V : {V : FineWord A 3 // Uniform V f}, Row V.val × Row V.val
  let P := Σ p : {p : Word A // Reads p f b}, Fin 3 → Domain p.val
  let C : Sum E (Sum P (Row W)) → FiniteCondition A (Power X 3) := fun q => match q with
    | .inl ⟨V,r,s⟩ => equalCondition V.val r s
    | .inr (.inl ⟨p,xs⟩) => colourCondition (bitWord p.val (fun i => state (xs i)))
        (bitRow p.val xs) (bitColour p.val (b (fun i => state (xs i))))
    | .inr (.inr r) => colourCondition W r c
  have sat (qs : List (Sum (EvalPair X 3) (Sum E (Sum P (Row W))))) :
      ∃ g : Operation X 3, Pins (emptyFrame X) g ∧ ∀ q ∈ qs, (operationCondition C q).test g := by
    let pick : Sum (EvalPair X 3) (Sum E (Sum P (Row W))) → Option (Row W) := fun q => match q with
      | .inr (.inr (.inr r)) => some r
      | _ => none
    obtain ⟨g,hg,hu,hp,hr⟩ := hsat (qs.filterMap pick)
    refine ⟨g,fun _ x => PEmpty.elim x,?_⟩
    intro q hq
    rcases q with p | (⟨V,r,s⟩ | (⟨p,xs⟩ | r))
    · exact hg p
    · exact hu V.val V.property r s
    · exact hp p.val p.property xs
    · exact hr r (List.mem_filterMap.mpr ⟨.inr (.inr (.inr r)),hq,rfl⟩)
  obtain ⟨g,_,hg,ht⟩ := operation_compactness (emptyFrame X) ⟨[],fun ⟨_,x⟩ => PEmpty.elim x⟩ hh C sat
  exact ⟨g,hg,fun V hv r s => ht (.inl ⟨⟨V,hv⟩,r,s⟩),
    fun p hp xs => ht (.inr (.inl ⟨⟨p,hp⟩,xs⟩)),fun r => ht (.inr (.inr r))⟩

/-- The actual ordered pair of two distinct letters of a word. -/
def wordPair (W : FineWord A 3) (i j : Fin 3) (ne : W.letters i ≠ W.letters j) : Word A :=
  ⟨W.s,W.t,W.letters i,W.letters j,ne⟩

/-- Every pair of distinct colours of this word has the designated table. -/
def Agrees (W : FineWord A 3) (f : Operation X 3) (b : Op (Fin 3)) : Prop :=
  ∀ i j (ne : W.letters i ≠ W.letters j), Reads (wordPair W i j ne) f b

theorem majority_repeated (b : Fin 3 → Bool) (i j : Fin 3) (hne : i ≠ j)
    (he : b i = b j) : majority b = b i := by
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    first | exact (hne rfl).elim | (simp only [majority]; cases h0 : (b 0) <;>
      cases h1 : (b 1) <;> cases h2 : (b 2) <;> simp_all)

/-- A majority table on every pair of a palette acts as majority on every
    repeated three-letter word using that palette. -/
theorem agrees_majority (W : FineWord A 3) {f : Operation X 3} (hf : ListPreserving A f)
    (ha : Agrees W f majority) (es : Fin 3 → Edge X W.s W.t)
    (hs : ∀ k, ∃ l, colour A (es k) = W.letters l)
    (i j : Fin 3) (hij : i ≠ j) (he : colour A (es i) = colour A (es j)) :
    colour A (edgeOp f es) = colour A (es i) := by
  classical
  by_cases hall : ∀ k, colour A (es k) = colour A (es i)
  · obtain ⟨k,hk⟩ := edgeOp_colour hf es
    exact hk.trans (hall k)
  push Not at hall
  obtain ⟨k,hk⟩ := hall
  obtain ⟨a,ha'⟩ := hs i
  obtain ⟨b,hb'⟩ := hs k
  have ne : W.letters a ≠ W.letters b := fun h => hk (hb'.trans (h.symm.trans ha'.symm))
  let p := wordPair W a b ne
  have hki : k ≠ i := fun e => hk (congrArg (fun l => colour A (es l)) e)
  have hkj : k ≠ j := fun e => hk ((congrArg (fun l => colour A (es l)) e).trans he.symm)
  have cover (l : Fin 3) : l = i ∨ l = j ∨ l = k := by
    by_contra hn
    push Not at hn
    have h₁ : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have h₂ : k.val ≠ i.val := fun h => hki (Fin.ext h)
    have h₃ : k.val ≠ j.val := fun h => hkj (Fin.ext h)
    have h₄ : l.val ≠ i.val := fun h => hn.1 (Fin.ext h)
    have h₅ : l.val ≠ j.val := fun h => hn.2.1 (Fin.ext h)
    have h₆ : l.val ≠ k.val := fun h => hn.2.2 (Fin.ext h)
    omega
  let ds (l : Fin 3) : Domain p := ⟨es l,by
    rcases cover l with rfl | rfl | rfl
    · exact Or.inl ha'
    · exact Or.inl (he.symm.trans ha')
    · exact Or.inr hb'⟩
  have e : state (ds i) = state (ds j) := (state_eq _ _).mpr he
  exact (ha a b ne ds).trans ((congrArg (bitColour p) (majority_repeated _ i j hij e)).trans
    (bitColour_state p (ds i)).symm)

/-- A uniform ternary row can be combined with a preconjugate of itself
    and a projection. -/
def tri {α : Type*} (a b c : α) : Fin 3 → α := Fin.cases a (Fin.cases b (fun _ => c))
@[simp] theorem tri_zero {α : Type*} (a b c : α) : tri a b c 0 = a := rfl
@[simp] theorem tri_one {α : Type*} (a b c : α) : tri a b c 1 = b := rfl
@[simp] theorem tri_two {α : Type*} (a b c : α) : tri a b c 2 = c := rfl

def merge (f g h : Operation X 3) (k : Fin 3) : Operation X 3 :=
  compose f (tri g h (projection k))

theorem merge_preserves {f g h : Operation X 3} (hf : ListPreserving A f)
    (hg : ListPreserving A g) (hh : ListPreserving A h) (k : Fin 3) :
    ListPreserving A (merge f g h k) := by
  apply compose_preserves hf
  intro i; rcases fin3_cases i with rfl | rfl | rfl
  · exact hg
  · exact hh
  · exact projection_preserves k

theorem edge_merge (f g h : Operation X 3) (k : Fin 3) {s t : S}
    (es : Fin 3 → Edge X s t) : edgeOp (merge f g h k) es =
      edgeOp f (tri (edgeOp g es) (edgeOp h es) (es k)) := by
  change edgeOp f (fun i => edgeOp (tri g h (projection k) i) es) = _
  apply congrArg (edgeOp f)
  funext i; rcases fin3_cases i with rfl | rfl | rfl <;> rfl

theorem merge_rule {f g h : Operation X 3} (hg : ListPreserving A g) (hh : ListPreserving A h)
    (p : Word A) (hf' : Reads p f majority) (hg' : Reads p g majority) (hh' : Reads p h majority)
    (k : Fin 3) : Reads p (merge f g h k) majority := by
  have pres (i : Fin 3) : ListPreserving A (tri g h (projection k) i) := by
    rcases fin3_cases i with rfl | rfl | rfl
    · exact hg
    · exact hh
    · exact projection_preserves k
  let bs : Fin 3 → Op (Fin 3) := tri majority majority (fun x => x k)
  have read (i : Fin 3) : Reads p (tri g h (projection k) i) (bs i) := by
    rcases fin3_cases i with rfl | rfl | rfl
    · exact hg'
    · exact hh'
    · exact reads_projection p k
  have e := reads_compose hf' _ bs pres read
  intro xs
  exact (e xs).trans (congrArg (bitColour p) (majority_repeated _ 0 1 (by decide) rfl))

/-- On a previously uniform word, the two inner rows agree exactly;
    their composition with the projection sees at most two colours. -/
theorem merge_uniform {f g h : Operation X 3} (hf : ListPreserving A f)
    (hfu : ∀ p : Word A, UniformPair p f) (V : FineWord A 3)
    (hg : Uniform V g) (he : ∀ r : Row V, eval V h r = eval V g r) (k : Fin 3) :
    Uniform V (merge f g h k) := by
  intro r s
  let V' : FineWord A 3 := ⟨V.s,V.t,tri (eval V g r) (eval V g r) (V.letters k)⟩
  let row (z : Row V) : Row V' := ⟨tri (edgeOp g z.val) (edgeOp h z.val) (z.val k),by
    intro i; rcases fin3_cases i with rfl | rfl | rfl
    · exact hg z r
    · exact (he z).trans (hg z r)
    · exact z.property k⟩
  have ht : AtMostTwo V' := ⟨eval V g r,V.letters k,fun i => by
    rcases fin3_cases i with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl⟩
  have eq := two_word_uniform hf hfu V' ht (row r) (row s)
  unfold eval at eq ⊢
  rw [edge_merge,edge_merge]
  exact eq

/-- Hitting the selected colour with either inner operation is enough. -/
theorem merge_hits (W : FineWord A 3) {f g h : Operation X 3} (hf : ListPreserving A f)
    (hg : ListPreserving A g) (hh : ListPreserving A h) (ha : Agrees W f majority)
    (k : Fin 3) (r : Row W)
    (he : eval W g r = W.letters k ∨ eval W h r = W.letters k) :
    eval W (merge f g h k) r = W.letters k := by
  let es := tri (edgeOp g r.val) (edgeOp h r.val) (r.val k)
  have hs (i : Fin 3) : ∃ l, colour A (es i) = W.letters l := by
    rcases fin3_cases i with rfl | rfl | rfl
    · exact eval_letter W hg r
    · exact eval_letter W hh r
    · exact ⟨k,r.property k⟩
  unfold eval
  rw [edge_merge]
  rcases he with e | e
  · exact (agrees_majority W hf ha es hs 0 2 (by decide) (e.trans (r.property k).symm)).trans e
  · exact (agrees_majority W hf ha es hs 1 2 (by decide) (e.trans (r.property k).symm)).trans e

/-- Finite hitting uses a preconjugate of the CURRENT row, so earlier
    uniform words remain uniform even when their values have changed. -/
theorem finite_majority (ht : (full A).EdgeTransitive) (W : FineWord A 3)
    {f : Operation X 3} (hf : ListPreserving A f) (hfu : ∀ p : Word A, UniformPair p f)
    (ha : Agrees W f majority) (k : Fin 3) (r₀ : Row W)
    (h₀ : eval W f r₀ = W.letters k) (rs : List (Row W)) :
    ∃ g : Operation X 3, ListPreserving A g ∧ KeepsUniform (A := A) f g ∧
      KeepsRule (A := A) majority f g ∧ eval W g r₀ = W.letters k ∧
      ∀ r ∈ rs, eval W g r = W.letters k := by
  induction rs with
  | nil => exact ⟨f,hf,KeepsUniform.refl f,fun _ h => h,h₀,by simp⟩
  | cons r rs ih =>
    obtain ⟨g,hg,hu,hp,hseed,hr⟩ := ih
    obtain ⟨j,hj,hkj,hjr⟩ := conjugate_hits ht W hg r r₀
    have eq (V : FineWord A 3) (hv : Uniform V f) (z : Row V) : eval V j z = eval V g z :=
      hkj V (eval V g z) (fun t => hu V hv t z) z
    refine ⟨merge f g j k,merge_preserves hf hg hj k,?_,?_,
      merge_hits W hf hg hj ha k r₀ (Or.inl hseed),?_⟩
    · intro V hv
      exact merge_uniform hf hfu V (hu V hv) (eq V hv) k
    · intro p hfp
      exact merge_rule hg hj p hfp (hp p hfp) (keeps_pair_reads hkj p majority (hp p hfp)) k
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact merge_hits W hf hg hj ha k z (Or.inr (hjr.trans hseed))
      · exact merge_hits W hf hg hj ha k z (Or.inl (hr z hz))

/-- Promote an agreeing three-colour word by majority, keeping all
    earlier uniformity and all previous majority tables. -/
theorem majority_word [Finite S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (W : FineWord A 3)
    {f : Operation X 3} (hf : ListPreserving A f) (hfu : ∀ p : Word A, UniformPair p f)
    (ha : Agrees W f majority) : ∃ g : Operation X 3, ListPreserving A g ∧
      KeepsUniform (A := A) f g ∧ KeepsRule (A := A) majority f g ∧ Uniform W g := by
  classical
  by_cases hn : Nonempty (Row W)
  · obtain ⟨r⟩ := hn
    obtain ⟨k,hk⟩ := eval_letter W hf r
    have sat (rs : List (Row W)) := finite_majority (full_edge_transitive hh) W hf hfu ha k r hk rs
    obtain ⟨g,hg,hu,hp,hv⟩ := compact_uniform hh W f majority (W.letters k) (fun rs => by
      obtain ⟨g,hg,hu,hp,_,hr⟩ := sat rs
      exact ⟨g,hg,hu,hp,hr⟩)
    exact ⟨g,hg,hu,hp,hv.uniform⟩
  · exact ⟨f,hf,KeepsUniform.refl f,fun _ h => h,fun r _ => (hn ⟨r⟩).elim⟩

end
end NspFormalization.FineTableMajorityAggregation
