import NspFormalization.FineTableMinorityThreeOutput

namespace NspFormalization.FineTableMinorityRealRows
noncomputable section
open BinaryExtraction FinitaryImplications FinitarySiteTransport RelativeOperations
open TernaryObstructionTransport BooleanTerms FineTableMinors FineTableRowAggregation
open FineTableBinaryPromotion FineTableMajorityAggregation FineTableMinorityThreeOutput
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}

/-- Actual three-letter rows with all previously fixed word values pinned. -/
def RealRows (W : FineWord A 3) (f : Operation X 3) : Set (Row W → Fin 3) :=
  {r | ∃ g : Operation X 3, ListPreserving A g ∧ Keeps (A := A) f g ∧
    ∀ x : Row W, eval W g x = W.letters (r x)}

/-- Every actual operation with the prescribed earlier values yields a row. -/
theorem realized_row (W : FineWord A 3) {f g : Operation X 3}
    (hg : ListPreserving A g) (hk : Keeps (A := A) f g) :
    ∃ r : {r // r ∈ RealRows W f}, ∀ x, eval W g x = W.letters (r.val x) := by
  classical
  choose r hr using fun x : Row W => eval_letter W hg x
  exact ⟨⟨r,⟨g,hg,hk,hr⟩⟩,hr⟩

theorem rows_nonempty (W : FineWord A 3) {f : Operation X 3} (hf : ListPreserving A f) :
    Nonempty {r // r ∈ RealRows W f} := by
  obtain ⟨r,_⟩ := realized_row W hf (Keeps.refl f)
  exact ⟨r⟩

theorem rows_surj (ht : (full A).EdgeTransitive) (W : FineWord A 3)
    {f : Operation X 3} (hf : ListPreserving A f) (hinj : Function.Injective W.letters)
    (h3 : ∀ i, ∃ x : Row W, eval W f x = W.letters i) (x : Row W) (c : Fin 3) :
    ∃ r : {r // r ∈ RealRows W f}, r.val x = c := by
  obtain ⟨y,hy⟩ := h3 c
  obtain ⟨g,hg,hk,hx⟩ := conjugate_hits ht W hf x y
  obtain ⟨r,hr⟩ := realized_row W hg hk
  exact ⟨r,hinj ((hr x).symm.trans (hx.trans hy))⟩

theorem rows_move (W : FineWord A 3) {f : Operation X 3}
    (r : {r // r ∈ RealRows W f}) (a : Fin 3 → Relabelling A) :
    r.val ∘ move W a ∈ RealRows W f := by
  obtain ⟨g,hg,hk,hr⟩ := r.property
  exact ⟨precompose g a,precompose_preserves hg a,hk.trans (precompose_keeps g a),
    fun x => (eval_precompose W g a x).trans (hr (move W a x))⟩

/-- Inverse independent relabelling, including the actual colour equality. -/
def inverse (a : Relabelling A) : Relabelling A where
  forward := a.backward
  backward := a.forward
  forward_backward := a.backward_forward
  backward_forward := a.forward_backward
  preserves := by
    intro s t x y
    have e := a.preserves s t (a.backward s x) (a.backward t y)
    rw [a.forward_backward,a.forward_backward] at e
    exact e.symm

theorem move_inverse (W : FineWord A 3) (a : Fin 3 → Relabelling A) (x : Row W) :
    move W (fun i => inverse (a i)) (move W a x) = x := by
  apply Subtype.ext
  funext i
  exact Prod.ext ((a i).backward_forward _ _) ((a i).backward_forward _ _)

theorem inverse_move (W : FineWord A 3) (a : Fin 3 → Relabelling A) (x : Row W) :
    move W a (move W (fun i => inverse (a i)) x) = x := by
  apply Subtype.ext
  funext i
  exact Prod.ext ((a i).forward_backward _ _) ((a i).forward_backward _ _)

def moveEquiv (W : FineWord A 3) (a : Fin 3 → Relabelling A) : Row W ≃ Row W where
  toFun := move W a
  invFun := move W (fun i => inverse (a i))
  left_inv := move_inverse W a
  right_inv := inverse_move W a

/-- Realizers can be composed in an arbitrary order and independently
    postcomposed by actual relabellings. -/
def combined (f : Operation X 3) (gs : Fin 3 → Operation X 3)
    (p : Fin 3 ≃ Fin 3) (as : Fin 3 → Relabelling A) : Operation X 3 :=
  compose f (fun i => postcompose (as i) (gs (p i)))

theorem combined_preserves {f : Operation X 3} (hf : ListPreserving A f)
    (gs : Fin 3 → Operation X 3) (hg : ∀ i, ListPreserving A (gs i))
    (p : Fin 3 ≃ Fin 3) (as : Fin 3 → Relabelling A) :
    ListPreserving A (combined f gs p as) :=
  compose_preserves hf (fun i => postcompose_preserves (as i) (hg (p i)))

theorem combined_keeps {f : Operation X 3} (hf : ListPreserving A f)
    (gs : Fin 3 → Operation X 3) (hk : ∀ i, Keeps (A := A) f (gs i))
    (p : Fin 3 ≃ Fin 3) (as : Fin 3 → Relabelling A) :
    Keeps (A := A) f (combined f gs p as) := by
  apply compose_keeps hf
  intro i W c hc r
  change colour A (mapEdge (as i) (edgeOp (gs (p i)) r.val)) = c
  rw [colour_mapEdge]
  exact hk (p i) W c hc r

def combinedEdges (W : FineWord A 3) (gs : Fin 3 → Operation X 3)
    (p : Fin 3 ≃ Fin 3) (as : Fin 3 → Relabelling A) (x : Row W) (i : Fin 3) :
    Edge X W.s W.t := mapEdge (as i) (edgeOp (gs (p i)) x.val)

theorem combined_eval (W : FineWord A 3) (f : Operation X 3) (gs : Fin 3 → Operation X 3)
    (p : Fin 3 ≃ Fin 3) (as : Fin 3 → Relabelling A) (x : Row W) :
    eval W (combined f gs p as) x = colour A (edgeOp f (combinedEdges W gs p as x)) := rfl

theorem combined_colour (W : FineWord A 3) (gs : Fin 3 → Operation X 3)
    (p : Fin 3 ≃ Fin 3) (as : Fin 3 → Relabelling A) (x : Row W) (i : Fin 3) :
    colour A (combinedEdges W gs p as x i) = eval W (gs (p i)) x :=
  colour_mapEdge _ _

/-- At one all-distinct coordinate, the input order can be chosen to
    match the word and independent postautomorphisms reproduce any test. -/
theorem combined_align (ht : (full A).EdgeTransitive) (W : FineWord A 3)
    (f : Operation X 3) (gs : Fin 3 → Operation X 3) (r : Fin 3 → Row W → Fin 3)
    (hr : ∀ i x, eval W (gs i) x = W.letters (r i x)) (x y : Row W)
    (hd : Function.Injective (fun i => r i x)) :
    ∃ p : Fin 3 ≃ Fin 3, ∃ as : Fin 3 → Relabelling A,
      eval W (combined f gs p as) x = eval W f y := by
  classical
  let e : Fin 3 ≃ Fin 3 := Equiv.ofBijective (fun i => r i x)
    (Finite.injective_iff_bijective.mp hd)
  let p := e.symm
  have he (i : Fin 3) : colour A (edgeOp (gs (p i)) x.val) = colour A (y.val i) := by
    calc
      _ = W.letters (r (p i) x) := hr (p i) x
      _ = W.letters i := congrArg W.letters (e.apply_symm_apply i)
      _ = _ := (y.property i).symm
  have ha (i : Fin 3) := ht W.s W.t (edgeOp (gs (p i)) x.val) (y.val i) (he i)
  choose as _ ha using ha
  exact ⟨p,as,congrArg (fun z => colour A (edgeOp f z)) (funext ha)⟩

/-- Actual repeated-colour evaluation is independent of the order and
    independent postcomposition chosen for a combined operation. -/
theorem combined_repeated (W : FineWord A 3) {f : Operation X 3}
    (hf : ListPreserving A f) (ha : Agrees W f minority)
    (gs : Fin 3 → Operation X 3) (rs : Fin 3 → Row W → Fin 3)
    (hr : ∀ i x, eval W (gs i) x = W.letters (rs i x))
    (p : Fin 3 ≃ Fin 3) (as : Fin 3 → Relabelling A) (x : Row W)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (he : rs i x = rs j x) :
    eval W (combined f gs p as) x = W.letters (rs k x) := by
  let es := combinedEdges W gs p as x
  have hcol (l : Fin 3) : colour A (es l) = W.letters (rs (p l) x) :=
    (combined_colour W gs p as x l).trans (hr (p l) x)
  have he' : colour A (es (p.symm i)) = colour A (es (p.symm j)) := by
    rw [hcol,hcol,p.apply_symm_apply,p.apply_symm_apply,he]
  rw [combined_eval]
  exact (agrees_minority W hf ha es (fun l => ⟨rs (p l) x,hcol l⟩)
    (p.symm i) (p.symm j) (p.symm k)
    (fun e => hij (p.symm.injective e)) (fun e => hik (p.symm.injective e))
    (fun e => hjk (p.symm.injective e)) he').trans
      ((hcol (p.symm k)).trans (congrArg (fun l => W.letters (rs l x)) (p.apply_symm_apply k)))

/-- The actual row space has the required flexible minority closure:
    all repeated coordinates are forced, and one all-distinct coordinate
    can have its output prescribed. -/
theorem rows_combine (ht : (full A).EdgeTransitive) (W : FineWord A 3)
    {f : Operation X 3} (hf : ListPreserving A f) (ha : Agrees W f minority)
    (hinj : Function.Injective W.letters) (h3 : ThreeOutputs W f)
    (rs : Fin 3 → {r // r ∈ RealRows W f}) (x : Row W) (c : Fin 3) :
    ∃ z : {r // r ∈ RealRows W f},
      (∀ y i j k, i ≠ j → i ≠ k → j ≠ k → (rs i).val y = (rs j).val y →
        z.val y = (rs k).val y) ∧
      (Function.Injective (fun i => (rs i).val x) → z.val x = c) := by
  classical
  have hh (i : Fin 3) := (rs i).property
  choose gs hg hk hr using hh
  have halign : ∃ p : Fin 3 ≃ Fin 3, ∃ as : Fin 3 → Relabelling A,
      Function.Injective (fun i => (rs i).val x) →
        eval W (combined f gs p as) x = W.letters c := by
    by_cases hd : Function.Injective (fun i => (rs i).val x)
    · obtain ⟨y,hy⟩ := h3 c
      obtain ⟨p,as,hp⟩ := combined_align ht W f gs (fun i => (rs i).val) hr x y hd
      exact ⟨p,as,fun _ => hp.trans hy⟩
    · let a : Relabelling A := ⟨fun _ y => y,fun _ y => y,fun _ _ => rfl,
        fun _ _ => rfl,fun _ _ _ _ => rfl⟩
      exact ⟨Equiv.refl _,fun _ => a,fun e => (hd e).elim⟩
  obtain ⟨p,as,hp⟩ := halign
  obtain ⟨z,hz⟩ := realized_row W (combined_preserves hf gs hg p as) (combined_keeps hf gs hk p as)
  refine ⟨z,?_,fun hd => hinj ((hz x).symm.trans (hp hd))⟩
  intro y i j k hij hik hjk he
  exact hinj ((hz y).symm.trans
    (combined_repeated W hf ha gs (fun i => (rs i).val) hr p as y i j k hij hik hjk he))

theorem rows_moveEquiv (W : FineWord A 3) {f : Operation X 3}
    (r : {r // r ∈ RealRows W f}) (a : Fin 3 → Relabelling A) :
    r.val ∘ moveEquiv W a ∈ RealRows W f := rows_move W r a

theorem rows_moveEquiv_inv (W : FineWord A 3) {f : Operation X 3}
    (r : {r // r ∈ RealRows W f}) (a : Fin 3 → Relabelling A) :
    r.val ∘ (moveEquiv W a).symm ∈ RealRows W f := rows_move W r (fun i => inverse (a i))

theorem moveEquiv_transitive (ht : (full A).EdgeTransitive) (W : FineWord A 3) (x y : Row W) :
    ∃ a : Fin 3 → Relabelling A, moveEquiv W a x = y := align ht W x y

/-- Finite feasibility in the actual row space extends to a constant
    real operation, with every earlier precise output retained. -/
theorem compact_constant [Countable S] [∀ s, Countable (X s)] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (W : FineWord A 3)
    (f : Operation X 3) (c : Fin 3)
    (hfin : ∀ K : Finset (Row W), ∃ r : {r // r ∈ RealRows W f}, ∀ x ∈ K, r.val x = c) :
    ∃ g : Operation X 3, ListPreserving A g ∧ Keeps (A := A) f g ∧ Value W g (W.letters c) := by
  classical
  apply compact_values hh W f (W.letters c)
  intro xs
  obtain ⟨r,hr⟩ := hfin xs.toFinset
  obtain ⟨g,hg,hk,he⟩ := r.property
  exact ⟨g,hg,hk,fun x hx => (he x).trans (congrArg W.letters (hr x (List.mem_toFinset.mpr hx)))⟩

end
end NspFormalization.FineTableMinorityRealRows
