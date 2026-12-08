import NspFormalization.FineTableMajorityAggregation
import NspFormalization.FineTableAffineFibres

namespace NspFormalization.FineTableMinorityThreeOutput
noncomputable section
open BinaryExtraction FinitaryImplications FinitarySiteTransport RelativeOperations
open TernaryObstructionTransport BooleanTerms FineTableMinors FineTableRowAggregation
open FineTableBinaryPromotion FineTableMajorityAggregation
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}

theorem cover3 (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (l : Fin 3) : l = i ∨ l = j ∨ l = k := by
  by_contra hn
  push Not at hn
  have h₁ : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have h₂ : i.val ≠ k.val := fun h => hik (Fin.ext h)
  have h₃ : j.val ≠ k.val := fun h => hjk (Fin.ext h)
  have h₄ : l.val ≠ i.val := fun h => hn.1 (Fin.ext h)
  have h₅ : l.val ≠ j.val := fun h => hn.2.1 (Fin.ext h)
  have h₆ : l.val ≠ k.val := fun h => hn.2.2 (Fin.ext h)
  omega

theorem minority_repeated (b : Fin 3 → Bool) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (he : b i = b j) :
    minority b = b k := by
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    rcases fin3_cases k with rfl | rfl | rfl <;>
    first | exact (hij rfl).elim | exact (hik rfl).elim | exact (hjk rfl).elim |
      (simp only [minority]; cases h0 : b 0 <;> cases h1 : b 1 <;>
        cases h2 : b 2 <;> simp_all)

/-- On the selected palette every repeated word has the actual minority
    readback, in any ordering of the arguments. -/
theorem agrees_minority (W : FineWord A 3) {f : Operation X 3}
    (hf : ListPreserving A f) (ha : Agrees W f minority)
    (es : Fin 3 → Edge X W.s W.t)
    (hs : ∀ l, ∃ q, colour A (es l) = W.letters q)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (he : colour A (es i) = colour A (es j)) :
    colour A (edgeOp f es) = colour A (es k) := by
  classical
  by_cases same : colour A (es i) = colour A (es k)
  · obtain ⟨l,hl⟩ := edgeOp_colour hf es
    rcases cover3 i j k hij hik hjk l with rfl | rfl | rfl
    · exact hl.trans same
    · exact hl.trans (he.symm.trans same)
    · exact hl
  obtain ⟨a,ha'⟩ := hs i
  obtain ⟨b,hb'⟩ := hs k
  have ne : W.letters a ≠ W.letters b := fun h => same (ha'.trans (h.trans hb'.symm))
  let p := wordPair W a b ne
  let ds (l : Fin 3) : Domain p := ⟨es l,by
    rcases cover3 i j k hij hik hjk l with rfl | rfl | rfl
    · exact Or.inl ha'
    · exact Or.inl (he.symm.trans ha')
    · exact Or.inr hb'⟩
  have e : state (ds i) = state (ds j) := (state_eq _ _).mpr he
  exact (ha a b ne ds).trans ((congrArg (bitColour p)
    (minority_repeated _ i j k hij hik hjk e)).trans (bitColour_state p (ds k)).symm)

/-- Place three entries in designated distinct argument positions. -/
def arrange {α : Type*} (i j : Fin 3) (g h p : α) (l : Fin 3) : α :=
  if l = i then g else if l = j then h else p

@[simp] theorem arrange_first {α : Type*} (i j : Fin 3) (g h p : α) :
    arrange i j g h p i = g := by simp [arrange]

theorem arrange_second {α : Type*} (i j : Fin 3) (hij : i ≠ j) (g h p : α) :
    arrange i j g h p j = h := by simp [arrange,hij.symm]

theorem arrange_third {α : Type*} (i j k : Fin 3) (hik : i ≠ k) (hjk : j ≠ k)
    (g h p : α) : arrange i j g h p k = p := by simp [arrange,hik.symm,hjk.symm]

/-- The actual composition, with independent postautomorphisms of its
    three inner operations. The two rows need not occupy slots 0 and 1. -/
def splice (f g h : Operation X 3) (i j k : Fin 3) (as : Fin 3 → Relabelling A) : Operation X 3 :=
  compose f (fun l => postcompose (as l) (arrange i j g h (projection k) l))

theorem splice_preserves {f g h : Operation X 3} (hf : ListPreserving A f)
    (hg : ListPreserving A g) (hh : ListPreserving A h) (i j k : Fin 3)
    (as : Fin 3 → Relabelling A) : ListPreserving A (splice f g h i j k as) := by
  apply compose_preserves hf
  intro l
  apply postcompose_preserves
  unfold arrange
  split
  · exact hg
  split
  · exact hh
  · exact projection_preserves k

def spliceEdges (g h : Operation X 3) (i j k : Fin 3) (as : Fin 3 → Relabelling A)
    {s t : S} (es : Fin 3 → Edge X s t) (l : Fin 3) : Edge X s t :=
  mapEdge (as l) (edgeOp (arrange i j g h (projection k) l) es)

theorem edge_splice (f g h : Operation X 3) (i j k : Fin 3) (as : Fin 3 → Relabelling A)
    {s t : S} (es : Fin 3 → Edge X s t) :
    edgeOp (splice f g h i j k as) es = edgeOp f (spliceEdges g h i j k as es) := rfl

theorem splice_colours (V : FineWord A 3) (g h : Operation X 3) (i j k : Fin 3)
    (as : Fin 3 → Relabelling A) (r : Row V) (l : Fin 3) :
    colour A (spliceEdges g h i j k as r.val l) =
      arrange i j (eval V g r) (eval V h r) (V.letters k) l := by
  simp only [spliceEdges,colour_mapEdge,arrange]
  split
  · rfl
  split
  · rfl
  · exact r.property k

/-- If the inner rows agree on a word, the new composition uses at most
    their common output and the selected projection colour there. -/
theorem splice_range (V : FineWord A 3) {f g h : Operation X 3}
    (hf : ListPreserving A f) (i j k : Fin 3) (as : Fin 3 → Relabelling A)
    (r : Row V) (he : eval V g r = eval V h r) :
    eval V (splice f g h i j k as) r = eval V g r ∨
    eval V (splice f g h i j k as) r = V.letters k := by
  obtain ⟨l,hl⟩ := edgeOp_colour hf (spliceEdges g h i j k as r.val)
  have e := hl.trans (splice_colours V g h i j k as r l)
  change eval V (splice f g h i j k as) r = _ at e
  rw [← he] at e
  unfold arrange at e
  split at e
  · exact Or.inl e
  split at e
  · exact Or.inl e
  · exact Or.inr e

theorem splice_uniform (V : FineWord A 3) {f g h : Operation X 3}
    (hf : ListPreserving A f) (hfu : ∀ p : Word A, UniformPair p f)
    (hg : Uniform V g) (he : ∀ r : Row V, eval V h r = eval V g r)
    (i j k : Fin 3) (as : Fin 3 → Relabelling A) :
    Uniform V (splice f g h i j k as) := by
  intro r s
  let V' : FineWord A 3 := ⟨V.s,V.t,arrange i j (eval V g r) (eval V g r) (V.letters k)⟩
  let row (z : Row V) : Row V' := ⟨spliceEdges g h i j k as z.val,by
    intro l
    rw [splice_colours,he z,hg z r]⟩
  have two : AtMostTwo V' := ⟨eval V g r,V.letters k,fun l => by
    change arrange i j (eval V g r) (eval V g r) (V.letters k) l = eval V g r ∨
      arrange i j (eval V g r) (eval V g r) (V.letters k) l = V.letters k
    by_cases h₁ : l = i
    · simp [arrange,h₁]
    by_cases h₂ : l = j
    · simp [arrange,h₂]
    · simp [arrange,h₁,h₂]⟩
  exact two_word_uniform hf hfu V' two (row r) (row s)

/-- If both inner rows read the same minority table, the composed row
    reads the selected projection on that pair, for any alignment. -/
theorem splice_rule {f g h : Operation X 3} (hg : ListPreserving A g)
    (hh : ListPreserving A h) (p : Word A) (hf' : Reads p f minority)
    (hg' : Reads p g minority) (hh' : Reads p h minority) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (as : Fin 3 → Relabelling A) :
    Reads p (splice f g h i j k as) (fun x => x k) := by
  let bs : Fin 3 → Op (Fin 3) := arrange i j minority minority (fun x => x k)
  have pres (l : Fin 3) : ListPreserving A (postcompose (as l) (arrange i j g h (projection k) l)) := by
    apply postcompose_preserves
    unfold arrange
    split
    · exact hg
    split
    · exact hh
    · exact projection_preserves k
  have read (l : Fin 3) : Reads p (postcompose (as l) (arrange i j g h (projection k) l)) (bs l) := by
    intro xs
    change colour A (mapEdge (as l) (edgeOp (arrange i j g h (projection k) l) (fun m => (xs m).val))) = _
    rw [colour_mapEdge]
    unfold bs arrange
    split
    · exact hg' xs
    split
    · exact hh' xs
    · exact reads_projection p k xs
  have e := reads_compose hf' _ bs pres read
  intro xs
  refine (e xs).trans (congrArg (bitColour p) ?_)
  let bits := fun l => bs l (fun m => state (xs m))
  have hi : bits i = minority (fun m => state (xs m)) := by simp [bits,bs]
  have hj : bits j = minority (fun m => state (xs m)) := by
    simp [bits,bs,arrange_second i j hij]
  have hk : bits k = state (xs k) := by simp [bits,bs,arrange_third i j k hik hjk]
  exact (minority_repeated bits i j k hij hik hjk (hi.trans hj.symm)).trans hk

/-- On a test where the two inner outputs coincide, the selected
    minority rule gives the projection colour. -/
theorem splice_hits (W : FineWord A 3) {f g h : Operation X 3}
    (hf : ListPreserving A f) (hg : ListPreserving A g) (hh : ListPreserving A h)
    (ha : Agrees W f minority) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (as : Fin 3 → Relabelling A) (r : Row W) (he : eval W g r = eval W h r) :
    eval W (splice f g h i j k as) r = W.letters k := by
  let es := spliceEdges g h i j k as r.val
  have hi : colour A (es i) = eval W g r := (splice_colours W g h i j k as r i).trans (arrange_first ..)
  have hj : colour A (es j) = eval W h r := (splice_colours W g h i j k as r j).trans (arrange_second i j hij ..)
  have hk : colour A (es k) = W.letters k := (splice_colours W g h i j k as r k).trans (arrange_third i j k hik hjk ..)
  have hs (l : Fin 3) : ∃ q, colour A (es l) = W.letters q := by
    rcases cover3 i j k hij hik hjk l with hl | hl | hl
    · rw [hl]; obtain ⟨q,hq⟩ := eval_letter W hg r; exact ⟨q,hi.trans hq⟩
    · rw [hl]; obtain ⟨q,hq⟩ := eval_letter W hh r; exact ⟨q,hj.trans hq⟩
    · rw [hl]; exact ⟨k,hk⟩
  exact (agrees_minority W hf ha es hs i j k hij hik hjk (hi.trans (he.trans hj.symm))).trans hk

/-- When the three inner outputs match the three input colours, actual
    independent postautomorphisms can reproduce the original test. -/
theorem splice_align (ht : (full A).EdgeTransitive) (W : FineWord A 3)
    (f g h : Operation X 3) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (r : Row W) (hg : eval W g r = W.letters i) (hh : eval W h r = W.letters j) :
    ∃ as : Fin 3 → Relabelling A, eval W (splice f g h i j k as) r = eval W f r := by
  classical
  let es (l : Fin 3) := edgeOp (arrange i j g h (projection k) l) r.val
  have he (l : Fin 3) : colour A (es l) = colour A (r.val l) := by
    rcases cover3 i j k hij hik hjk l with hl | hl | hl
    · rw [hl]; unfold es; rw [arrange_first]; exact hg.trans (r.property i).symm
    · rw [hl]; unfold es; rw [arrange_second i j hij]; exact hh.trans (r.property j).symm
    · rw [hl]; unfold es; rw [arrange_third i j k hik hjk]; rfl
  have ha (l : Fin 3) := ht W.s W.t (es l) (r.val l) (he l)
  choose as _ ha using ha
  exact ⟨as,congrArg (fun z => colour A (edgeOp f z)) (funext ha)⟩

/-- The outer composition uses the projection twice at the Boolean
    table level, so the exact original minority rule is recovered. -/
theorem finish_rule {f P : Operation X 3} (hf : ListPreserving A f)
    (hP : ListPreserving A P) (p : Word A) (hf' : Reads p f minority)
    (k : Fin 3) (hP' : Reads p P (fun x => x k)) :
    Reads p (merge f P f k) minority := by
  let bs : Fin 3 → Op (Fin 3) := tri (fun x => x k) minority (fun x => x k)
  have pres (i : Fin 3) : ListPreserving A (tri P f (projection k) i) := by
    rcases fin3_cases i with rfl | rfl | rfl
    · exact hP
    · exact hf
    · exact projection_preserves k
  have read (i : Fin 3) : Reads p (tri P f (projection k) i) (bs i) := by
    rcases fin3_cases i with rfl | rfl | rfl
    · exact hP'
    · exact hf'
    · exact reads_projection p k
  have e := reads_compose hf' _ bs pres read
  intro xs
  exact (e xs).trans (congrArg (bitColour p)
    (minority_repeated _ 0 2 1 (by decide) (by decide) (by decide) rfl))

/-- Earlier uniform words can change their values, but the final outer
    operation still sees at most two colours on each of them. -/
theorem finish_uniform (V : FineWord A 3) {f P : Operation X 3}
    (hf : ListPreserving A f) (hfu : ∀ p : Word A, UniformPair p f)
    (hu : Uniform V f) (hPu : Uniform V P) (k : Fin 3)
    (hRange : ∀ r : Row V, eval V P r = eval V f r ∨ eval V P r = V.letters k) :
    Uniform V (merge f P f k) := by
  intro r s
  let V' : FineWord A 3 := ⟨V.s,V.t,tri (eval V P r) (eval V f r) (V.letters k)⟩
  let row (z : Row V) : Row V' := ⟨tri (edgeOp P z.val) (edgeOp f z.val) (z.val k),by
    intro i; rcases fin3_cases i with rfl | rfl | rfl
    · exact hPu z r
    · exact hu z r
    · exact z.property k⟩
  have ht : AtMostTwo V' := ⟨eval V f r,V.letters k,fun i => by
    rcases fin3_cases i with rfl | rfl | rfl
    · exact hRange r
    · exact Or.inl rfl
    · exact Or.inr rfl⟩
  have e := two_word_uniform hf hfu V' ht (row r) (row s)
  unfold eval at e ⊢
  rw [edge_merge,edge_merge]
  exact e

theorem finish_hits (W : FineWord A 3) {f P : Operation X 3}
    (hf : ListPreserving A f) (hP : ListPreserving A P) (ha : Agrees W f minority)
    (k : Fin 3) (r : Row W) :
    (eval W P r = W.letters k → eval W (merge f P f k) r = eval W f r) ∧
    (eval W P r = eval W f r → eval W (merge f P f k) r = W.letters k) := by
  let es := tri (edgeOp P r.val) (edgeOp f r.val) (r.val k)
  have hs (l : Fin 3) : ∃ q, colour A (es l) = W.letters q := by
    rcases fin3_cases l with rfl | rfl | rfl
    · exact eval_letter W hP r
    · exact eval_letter W hf r
    · exact ⟨k,r.property k⟩
  constructor
  · intro h
    unfold eval
    rw [edge_merge]
    exact agrees_minority W hf ha es hs 0 2 1 (by decide) (by decide) (by decide)
      (h.trans (r.property k).symm)
  · intro h
    unfold eval
    rw [edge_merge]
    exact (agrees_minority W hf ha es hs 0 1 2 (by decide) (by decide) (by decide) h).trans (r.property k)

/-- All input letters occur as actual outputs. -/
def ThreeOutputs (W : FineWord A 3) (f : Operation X 3) : Prop :=
  ∀ i, ∃ r : Row W, eval W f r = W.letters i

/-- Actual three-output construction from two aligned differing rows.
    No assumption about the number of earlier uniform words is needed. -/
theorem three_output_of_witnesses (ht : (full A).EdgeTransitive) (W : FineWord A 3)
    {f g h : Operation X 3} (hf : ListPreserving A f) (hg : ListPreserving A g)
    (hh : ListPreserving A h) (hfu : ∀ p : Word A, UniformPair p f)
    (ha : Agrees W f minority) (hgk : Keeps (A := A) f g) (hhk : Keeps (A := A) f h)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (t u v : Row W) (ft : eval W f t = W.letters i) (fu : eval W f u = W.letters j)
    (gt : eval W g t = W.letters i) (ht' : eval W h t = W.letters i)
    (gu : eval W g u = W.letters j) (hu' : eval W h u = W.letters j)
    (gv : eval W g v = W.letters i) (hv : eval W h v = W.letters j) :
    ∃ F : Operation X 3, ListPreserving A F ∧ KeepsUniform (A := A) f F ∧
      KeepsRule (A := A) minority f F ∧ ThreeOutputs W F := by
  obtain ⟨as,hvP⟩ := splice_align ht W f g h i j k hij hik hjk v gv hv
  let P := splice f g h i j k as
  have hP : ListPreserving A P := splice_preserves hf hg hh i j k as
  have pt : eval W P t = W.letters k := splice_hits W hf hg hh ha i j k hij hik hjk as t (gt.trans ht'.symm)
  have pu : eval W P u = W.letters k := splice_hits W hf hg hh ha i j k hij hik hjk as u (gu.trans hu'.symm)
  refine ⟨merge f P f k,merge_preserves hf hP hf k,?_,?_,?_⟩
  · intro V hV
    have ge (r : Row V) : eval V g r = eval V f r := hgk V _ (fun z => hV z r) r
    have he (r : Row V) : eval V h r = eval V f r := hhk V _ (fun z => hV z r) r
    apply finish_uniform V hf hfu hV (splice_uniform V hf hfu (hgk.uniform V hV)
      (fun r => (he r).trans (ge r).symm) i j k as) k
    intro r
    rcases splice_range V hf i j k as r ((ge r).trans (he r).symm) with e | e
    · exact Or.inl (e.trans (ge r))
    · exact Or.inr e
  · intro p hp
    exact finish_rule hf hP p hp k (splice_rule hg hh p hp (keeps_pair_reads hgk p minority hp)
      (keeps_pair_reads hhk p minority hp) i j k hij hik hjk as)
  · intro l
    rcases cover3 i j k hij hik hjk l with e | e | e
    · exact ⟨t,((finish_hits W hf hP ha k t).1 pt).trans (ft.trans (congrArg W.letters e.symm))⟩
    · exact ⟨u,((finish_hits W hf hP ha k u).1 pu).trans (fu.trans (congrArg W.letters e.symm))⟩
    · exact ⟨v,((finish_hits W hf hP ha k v).2 hvP).trans (congrArg W.letters e.symm)⟩


/-- The actual affine-space result provides exactly the differing rows
    used by the three-output construction. -/
theorem three_output_of_infinite (ht : (full A).EdgeTransitive) (W : FineWord A 3)
    {f : Operation X 3} (hf : ListPreserving A f) (hfu : ∀ p : Word A, UniformPair p f)
    (ha : Agrees W f minority) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (ne : W.letters i ≠ W.letters j)
    (hab : ∀ r : Row W, eval W f r = W.letters i ∨ eval W f r = W.letters j)
    (hinf : Infinite (FineTableAffineFibres.Rows W (W.letters i) (W.letters j) ne f))
    (t u : Row W) (ft : eval W f t = W.letters i) (fu : eval W f u = W.letters j) :
    ∃ F : Operation X 3, ListPreserving A F ∧ KeepsUniform (A := A) f F ∧
      KeepsRule (A := A) minority f F ∧ ThreeOutputs W F := by
  obtain ⟨g,h,hg,hh,hkg,hkh,gt,ht',gu,hu',v,hv⟩ :=
    FineTableAffineFibres.actual_differing_rows W (W.letters i) (W.letters j) ne hf
      (ha i j ne) hab hinf t u ft fu
  rcases hv with ⟨gv,hv⟩ | ⟨gv,hv⟩
  · exact three_output_of_witnesses ht W hf hg hh hfu ha hkg hkh i j k hij hik hjk
      t u v ft fu gt ht' gu hu' gv hv
  · exact three_output_of_witnesses ht W hf hh hg hfu ha hkh hkg i j k hij hik hjk
      t u v ft fu ht' gt hu' gu hv gv

/-- The precise finite-partition premise still needed for the native
    geometric application. No finiteness assumption is hidden. -/
theorem three_output_of_noFinitePartition (ht : (full A).EdgeTransitive) (W : FineWord A 3)
    {f : Operation X 3} (hf : ListPreserving A f) (hfu : ∀ p : Word A, UniformPair p f)
    (ha : Agrees W f minority) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (ne : W.letters i ≠ W.letters j)
    (hab : ∀ r : Row W, eval W f r = W.letters i ∨ eval W f r = W.letters j)
    (hno : FineTableAffineFibres.NoFinitePartition (move W))
    (t u : Row W) (ft : eval W f t = W.letters i) (fu : eval W f u = W.letters j) :
    ∃ F : Operation X 3, ListPreserving A F ∧ KeepsUniform (A := A) f F ∧
      KeepsRule (A := A) minority f F ∧ ThreeOutputs W F :=
  three_output_of_infinite ht W hf hfu ha i j k hij hik hjk ne hab
    (FineTableAffineFibres.actual_rows_infinite W (W.letters i) (W.letters j) ne hf hab hno t u ft fu) t u ft fu

/-- On an agreeing three-distinct-letter word, either the row is already
    constant or the actual clone admits a row attaining all three letters. -/
theorem uniform_or_three_output (ht : (full A).EdgeTransitive) (W : FineWord A 3)
    {f : Operation X 3} (hf : ListPreserving A f) (hfu : ∀ p : Word A, UniformPair p f)
    (ha : Agrees W f minority) (hd : Function.Injective W.letters)
    (hno : FineTableAffineFibres.NoFinitePartition (move W)) :
    Uniform W f ∨ ∃ F : Operation X 3, ListPreserving A F ∧ KeepsUniform (A := A) f F ∧
      KeepsRule (A := A) minority f F ∧ ThreeOutputs W F := by
  classical
  by_cases hu : Uniform W f
  · exact Or.inl hu
  by_cases h3 : ThreeOutputs W f
  · exact Or.inr ⟨f,hf,KeepsUniform.refl f,fun _ h => h,h3⟩
  unfold Uniform at hu
  unfold ThreeOutputs at h3
  push Not at hu h3
  obtain ⟨t,u,htu⟩ := hu
  obtain ⟨k,hk⟩ := h3
  obtain ⟨i,hi⟩ := eval_letter W hf t
  obtain ⟨j,hj⟩ := eval_letter W hf u
  have hij : i ≠ j := fun e => htu (hi.trans ((congrArg W.letters e).trans hj.symm))
  have ne : W.letters i ≠ W.letters j := fun e => hij (hd e)
  have hik : i ≠ k := fun e => hk t (hi.trans (congrArg W.letters e))
  have hjk : j ≠ k := fun e => hk u (hj.trans (congrArg W.letters e))
  have hab (r : Row W) : eval W f r = W.letters i ∨ eval W f r = W.letters j := by
    obtain ⟨l,hl⟩ := eval_letter W hf r
    rcases cover3 i j k hij hik hjk l with e | e | e
    · exact Or.inl (hl.trans (congrArg W.letters e))
    · exact Or.inr (hl.trans (congrArg W.letters e))
    · exact (hk r (hl.trans (congrArg W.letters e))).elim
  exact Or.inr (three_output_of_noFinitePartition ht W hf hfu ha i j k hij hik hjk ne hab hno t u hi hj)

end
end NspFormalization.FineTableMinorityThreeOutput
