import NspFormalization.StandardNativeRowLexGrid
import NspFormalization.BracketPlacement

namespace NspFormalization.StandardNativeRowInjectionRepair
open OrderPlacement OrderPlacement.LocalOrder BinaryExtraction StandardNativeRowLexGrid
universe u v a
variable {S : Type u} {X : S → Type v} {A : Palette S X}
variable {J : S → Type v} {e : Assignment J X} {Q : Type a} [LinearOrder Q]
variable (L : LocalOrder A e Q)

/-- Actual binary list operations with positive fibre closure only. -/
structure Binary where
  run : Operation X 2
  preserves : ListPreserving A run
  closed : FibreClosed L run

namespace Binary
variable {L} (f : Binary L) (s : S)

noncomputable def act (x y : RefValue L s) : RefValue L s :=
  ⟨refOutput L f.run s x y, _, f.closed s _ _ (refPoint_domain L x) (refPoint_domain L y), rfl⟩

theorem act_read {t : S} {x y : X t} (hx : L.Domain t x) (hy : L.Domain t y)
    (a b : RefValue L s) (ha : L.value t x = a.val) (hb : L.value t y = b.val) :
    L.value t (f.run t (two x y)) = (f.act s a b).val :=
  refOutput_eq L f.run f.preserves f.closed hx hy a b ha hb

theorem act_monotone {x x' y y' : RefValue L s} (hx : x ≤ x') (hy : y ≤ y') :
    f.act s x y ≤ f.act s x' y' := by
  change (f.act s x y).val ≤ (f.act s x' y').val
  apply read_le L f.run f.preserves f.closed (refPoint_domain L x) (refPoint_domain L y)
    (refPoint_domain L x') (refPoint_domain L y')
  · rwa [refPoint_value,refPoint_value]
  · rwa [refPoint_value,refPoint_value]

theorem separates {x x' y y' : RefValue L s} (hx : x ≠ x') (hy : y ≠ y') :
    f.act s x y ≠ f.act s x' y' := by
  have hd (a b : RefValue L s) (hne : a ≠ b) : L.value s (refPoint L a) ≠ L.value s (refPoint L b) := by
    rw [refPoint_value,refPoint_value]
    exact fun h => hne (Subtype.ext h)
  have he := (listPreserving_iff f.run).mp f.preserves s s (L.differentList s s)
    (two (refPoint L x) (refPoint L y)) (two (refPoint L x') (refPoint L y')) (by
      intro i
      rcases fin2_cases i with rfl | rfl
      · simpa only [two_zero] using (L.different_iff (refPoint_domain L x) (refPoint_domain L x')).mpr (hd _ _ hx)
      · simpa only [two_one] using (L.different_iff (refPoint_domain L y) (refPoint_domain L y')).mpr (hd _ _ hy))
  intro h
  exact ((L.different_iff (f.closed s _ _ (refPoint_domain L x) (refPoint_domain L y))
    (f.closed s _ _ (refPoint_domain L x') (refPoint_domain L y'))).mp he) (congrArg Subtype.val h)

def proj (L : LocalOrder A e Q) (i : Fin 2) : Binary L where
  run := projection i
  preserves := projection_preserves i
  closed := by
    intro t x y hx hy
    rcases fin2_cases i with rfl | rfl
    · simpa [projection] using hx
    · simpa [projection] using hy

@[simp] theorem act_proj_zero (x y : RefValue L s) : (proj L 0).act s x y = x := by
  apply Subtype.ext
  change L.value s (refPoint L x) = x.val
  exact refPoint_value L x

@[simp] theorem act_proj_one (x y : RefValue L s) : (proj L 1).act s x y = y := by
  apply Subtype.ext
  change L.value s (two (refPoint L x) (refPoint L y) 1) = y.val
  rw [two_one,refPoint_value]

def mix (g h : Binary L) : Binary L where
  run := compose f.run (two g.run h.run)
  preserves := compose_preserves f.preserves (by
    intro i
    rcases fin2_cases i with rfl | rfl <;> simp only [two_zero,two_one]
    · exact g.preserves
    · exact h.preserves)
  closed := by
    intro t x y hx hy
    have he : (fun r => two g.run h.run r t (two x y)) = two (g.run t (two x y)) (h.run t (two x y)) := by
      funext i; rcases fin2_cases i with rfl | rfl <;> simp
    change L.Domain t (f.run t (fun r => two g.run h.run r t (two x y)))
    rw [he]
    exact f.closed _ _ _ (g.closed _ _ _ hx hy) (h.closed _ _ _ hx hy)

@[simp] theorem act_mix (g h : Binary L) (x y : RefValue L s) :
    (f.mix g h).act s x y = f.act s (g.act s x y) (h.act s x y) := by
  apply Subtype.ext
  let p := g.run s (two (refPoint L x) (refPoint L y))
  let q := h.run s (two (refPoint L x) (refPoint L y))
  have he : (fun r => two g.run h.run r s (two (refPoint L x) (refPoint L y))) = two p q := by
    funext i; rcases fin2_cases i with rfl | rfl <;> simp [p,q]
  change L.value s (f.run s (fun r => two g.run h.run r s (two (refPoint L x) (refPoint L y)))) = _
  rw [he]
  exact f.act_read s (g.closed _ _ _ (refPoint_domain L x) (refPoint_domain L y))
    (h.closed _ _ _ (refPoint_domain L x) (refPoint_domain L y)) _ _ rfl rfl

/-- A real relabelling that maps the positive fibre into itself acts by a
    unary map on its actual reference values. No real point is pinned. -/
def moved (L : LocalOrder A e Q) (b : Relabelling A)
    (hb : ∀ t (x : X t), L.Domain t x → L.Domain t (b.forward t x)) : Binary L where
  run := postcompose b (projection 0)
  preserves := postcompose_preserves b (projection_preserves 0)
  closed := by
    intro t x y hx _
    exact hb t x hx

theorem moved_read (b : Relabelling A)
    (hb : ∀ t (x : X t), L.Domain t x → L.Domain t (b.forward t x)) (x y : RefValue L s) :
    ((moved L b hb).act s x y).val = L.value s (b.forward s (refPoint L x)) := rfl

/-- The actual fibre stabilizer can align any two represented values.
    Membership of every participating sort is retained by FibreLink. -/
theorem align (link : L.FibreLink s) (hh : (full A).EdgeTransitive)
    (x y : RefValue L s) : ∃ k : Binary L,
      (∀ z, k.act s x z = y) ∧
      ∀ a b c d, a ≠ b → k.act s a c ≠ k.act s b d := by
  obtain ⟨b,_,h⟩ := hh s s (refPoint L x,refPoint L x) (refPoint L y,refPoint L y)
    (((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm))
  have he : b.forward s (refPoint L x) = refPoint L y := congrArg Prod.fst h
  have hb : ∀ t (z : X t), L.Domain t z → L.Domain t (b.forward t z) := by
    intro t z hz
    exact link.transfer L b hz (refPoint_domain L x) (he ▸ refPoint_domain L y)
  refine ⟨moved L b hb,?_,?_⟩
  · intro z
    apply Subtype.ext
    rw [moved_read,he,refPoint_value]
  · intro a a' c d hne hEq
    have hin : L.value s (refPoint L a) ≠ L.value s (refPoint L a') := by
      rw [refPoint_value,refPoint_value]
      exact fun he => hne (Subtype.ext he)
    have hd := (L.different_iff (refPoint_domain L a) (refPoint_domain L a')).mpr hin
    rw [← b.preserves s s (refPoint L a) (refPoint L a')] at hd
    have hout := (L.different_iff (hb s _ (refPoint_domain L a)) (hb s _ (refPoint_domain L a'))).mp hd
    exact hout (congrArg Subtype.val hEq)

abbrev Horizontal : Prop := ∀ y, Function.Injective (fun x => f.act s x y)
abbrev VerticalAt (x : RefValue L s) : Prop := Function.Injective (f.act s x)

/-- The remaining multicolour section lemma, stated on actual induced
    reference operations, not arbitrary maps of the completion. -/
def SectionDichotomy (L : LocalOrder A e Q) (s : S) : Prop :=
  ∀ k : Binary L,
    (∀ y, Function.Injective (fun x => k.act s x y) ∨ ∀ a b, k.act s a y = k.act s b y) ∧
    ∀ x, k.VerticalAt s x ∨ ∀ a b, k.act s x a = k.act s x b

/-- The two essential arguments cannot coexist with constant lines of
    both orientations: opposite corners would collapse. -/
theorem no_crossed_constants {x y : RefValue L s}
    (hne : ∃ a b : RefValue L s, a ≠ b)
    (hh : ∀ a b, f.act s a y = f.act s b y)
    (hv : ∀ a b, f.act s x a = f.act s x b) : False := by
  obtain ⟨a,b,hab⟩ := hne
  have other (z : RefValue L s) : ∃ w, w ≠ z := by
    by_cases h : a = z
    · exact ⟨b,fun h' => hab (h.trans h'.symm)⟩
    · exact ⟨a,h⟩
  obtain ⟨a,ha⟩ := other x
  obtain ⟨b,hb⟩ := other y
  exact f.separates s ha (Ne.symm hb) ((hh a x).trans (hv y b))

/-- After possibly transposing the actual operation, every horizontal
    line is injective and at least one vertical line is injective. -/
theorem orient_seed (D : SectionDichotomy L s)
    (hfirst : ∃ a b y, f.act s a y ≠ f.act s b y)
    (hsecond : ∃ x a b, f.act s x a ≠ f.act s x b) :
    ∃ k : Binary L, k.Horizontal s ∧ ∃ x, k.VerticalAt s x := by
  classical
  obtain ⟨a,b,y,hab⟩ := hfirst
  obtain ⟨x,c,d,hcd⟩ := hsecond
  have hn : ∃ a b : RefValue L s, a ≠ b := ⟨a,b,fun h => hab (congrArg (fun z => f.act s z y) h)⟩
  have hi : Function.Injective (fun z => f.act s z y) := ((D f).1 y).resolve_right (fun h => hab (h a b))
  have hj : f.VerticalAt s x := ((D f).2 x).resolve_right (fun h => hcd (h c d))
  by_cases hh : f.Horizontal s
  · exact ⟨f,hh,x,hj⟩
  · change ¬ ∀ y, Function.Injective (fun x => f.act s x y) at hh
    obtain ⟨z,hz⟩ := not_forall.mp hh
    have hc := ((D f).1 z).resolve_left hz
    have hall (w : RefValue L s) : f.VerticalAt s w := ((D f).2 w).resolve_right (f.no_crossed_constants s hn hc)
    let k := f.mix (proj L 1) (proj L 0)
    have hk (u v : RefValue L s) : k.act s u v = f.act s v u := by simp [k]
    refine ⟨k,?_,y,?_⟩
    · intro v u u' he
      change k.act s u v = k.act s u' v at he
      rw [hk,hk] at he
      exact hall v he
    · intro u u' he
      rw [hk,hk] at he
      exact hi he

/-- One repair keeps every previously achieved separation, all horizontal
    lines, and makes the chosen vertical line injective. -/
theorem repair_at (D : SectionDichotomy L s) (link : L.FibreLink s)
    (hh : (full A).EdgeTransitive) (g : Binary L) (hg : g.Horizontal s)
    (pivot : RefValue L s) (hp : g.VerticalAt s pivot)
    (h : Binary L) (hhor : h.Horizontal s) (x : RefValue L s) :
    ∃ k : Binary L, k.Horizontal s ∧ k.VerticalAt s x ∧
      ∀ a b c d, h.act s a b ≠ h.act s c d → k.act s a b ≠ k.act s c d := by
  classical
  by_cases hx : h.VerticalAt s x
  · exact ⟨h,hhor,hx,fun _ _ _ _ he => he⟩
  have hc := ((D h).2 x).resolve_left hx
  obtain ⟨alpha,ha,hai⟩ := align (L := L) s link hh (h.act s x x) pivot
  obtain ⟨beta,hb,_⟩ := align (L := L) s link hh x pivot
  let k := g.mix (alpha.mix h (proj L 1)) (g.mix beta (proj L 1))
  have hk (u v : RefValue L s) : k.act s u v =
      g.act s (alpha.act s (h.act s u v) v) (g.act s (beta.act s u v) v) := by simp [k]
  have keep (a b c d : RefValue L s) (hne : h.act s a b ≠ h.act s c d) :
      k.act s a b ≠ k.act s c d := by
    rw [hk,hk]
    have hα := hai _ _ b d hne
    by_cases he : g.act s (beta.act s a b) b = g.act s (beta.act s c d) d
    · rw [he]
      exact fun h => hα (hg _ h)
    · exact g.separates s hα he
  refine ⟨k,fun v a b he => by
    by_contra hn
    exact keep a v b v (fun he => hn (hhor v he)) he,?_,keep⟩
  intro a b he
  rw [hk,hk,hc a x,hc b x,ha,ha,hb,hb] at he
  exact hp (hp he)

/-- A finite family of vertical lines can be made injective by actual
    ambient compositions, starting at the first projection. -/
theorem finite_lines (D : SectionDichotomy L s) (link : L.FibreLink s)
    (hh : (full A).EdgeTransitive) (g : Binary L) (hg : g.Horizontal s)
    (pivot : RefValue L s) (hp : g.VerticalAt s pivot) (xs : List (RefValue L s)) :
    ∃ k : Binary L, k.Horizontal s ∧ ∀ x ∈ xs, k.VerticalAt s x := by
  induction xs with
  | nil => exact ⟨proj L 0,fun _ _ _ he => by simpa using he,by simp⟩
  | cons x xs ih =>
    obtain ⟨h,hhor,hvs⟩ := ih
    obtain ⟨k,hk,hx,hkeep⟩ := repair_at s D link hh g hg pivot hp h hhor x
    refine ⟨k,hk,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx
    · intro a b he
      by_contra hn
      exact hkeep z a z b (fun e => hn (hvs z hz e)) he

/-- Finite consistency of the reference injection tests follows from
    the two essential arguments and the section dichotomy. -/
theorem finite_separation (D : SectionDichotomy L s) (link : L.FibreLink s)
    (hh : (full A).EdgeTransitive)
    (hfirst : ∃ a b y, f.act s a y ≠ f.act s b y)
    (hsecond : ∃ x a b, f.act s x a ≠ f.act s x b)
    (ps : List (RefValue L s × RefValue L s)) :
    ∃ k : Binary L, ∀ p ∈ ps, ∀ q ∈ ps, p ≠ q → k.act s p.1 p.2 ≠ k.act s q.1 q.2 := by
  obtain ⟨g,hg,pivot,hp⟩ := f.orient_seed s D hfirst hsecond
  obtain ⟨k,hk,hv⟩ := finite_lines s D link hh g hg pivot hp (ps.map Prod.fst)
  refine ⟨k,?_⟩
  rintro ⟨a,b⟩ hm ⟨c,d⟩ hn hne he
  by_cases h1 : a = c
  · subst c
    have h2 := hv a (List.mem_map.mpr ⟨(a,b),hm,rfl⟩) he
    exact hne (Prod.ext rfl h2)
  · by_cases h2 : b = d
    · subst d
      exact h1 (hk b he)
    · exact k.separates s h1 h2 he

end Binary

section Compact
variable (s : S)
abbrev Eval (J : S → Type v) (X : S → Type v) := FrameAnd J (Power X 2)
abbrev RefInput (L : LocalOrder A e Q) (s : S) := RefValue L s × RefValue L s

def eval (z : Assignment (Eval J X) X) : Operation X 2 := fun t p => z t (.inr p)

/-- Auxiliary fixed frame variables are separate from operation evaluations. -/
def framedDomain (z : Assignment (Eval J X) X) (p : Sigma (Power X 2)) : Prop :=
  ∀ t j, L.domainList t p.1 j (A.colour t p.1 (z t (.inl j)) (eval z p.1 p.2))

theorem framedDomain_iff {z : Assignment (Eval J X) X}
    (hz : FixesFrame (fun _ => Sum.inl) e z) (p : Sigma (Power X 2)) :
    framedDomain L z p ↔ L.Domain p.1 (eval z p.1 p.2) := by
  unfold framedDomain
  change (∀ t j, L.domainList t p.1 j (A.colour t p.1 (z t (.inl j)) (eval z p.1 p.2))) ↔
    (∀ t j, L.domainList t p.1 j (A.colour t p.1 (e t j) (eval z p.1 p.2)))
  have h (t : S) (j : J t) : z t (.inl j) = e t j := hz t j
  simp only [h]

noncomputable def domainCondition (hJ : FiniteFamily J) (p : Sigma (Power X 2)) :
    FiniteCondition A (Eval J X) where
  support := (Classical.choose hJ).map (fun q => ⟨q.1,Sum.inl q.2⟩) ++ [⟨p.1,Sum.inr p.2⟩]
  test z := (∀ i, L.Domain p.1 (p.2 i)) → framedDomain L z p
  invariant := by
    intro z z' hd h hp t j
    change L.domainList t p.1 j (A.colour t p.1 (z' t (.inl j)) (z' p.1 (.inr p.2)))
    rw [← hd t p.1 (.inl j) (.inr p.2)
      (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨⟨t,j⟩,Classical.choose_spec hJ _,rfl⟩)))
      (List.mem_append.mpr (Or.inr (by simp)))]
    exact h hp t j

def polyCondition (p : EvalPair X 2) : FiniteCondition A (Eval J X) where
  support := [⟨p.1.1,Sum.inr p.1.2⟩,⟨p.2.1,Sum.inr p.2.2⟩]
  test z := PairAllowed A (eval z) p
  invariant := by
    intro z z' hd h
    obtain ⟨i,hi⟩ := h
    exact ⟨i,(hd p.1.1 p.2.1 (.inr p.1.2) (.inr p.2.2) (by simp) (by simp)).symm.trans hi⟩

noncomputable def refEval (p : RefInput L s) : Power X 2 s :=
  two (refPoint L p.1) (refPoint L p.2)

noncomputable def sepCondition (pq : RefInput L s × RefInput L s) : FiniteCondition A (Eval J X) where
  support := [⟨s,Sum.inr (refEval L s pq.1)⟩,⟨s,Sum.inr (refEval L s pq.2)⟩]
  test z := pq.1 ≠ pq.2 → L.differentList s s
    (A.colour s s (eval z s (refEval L s pq.1)) (eval z s (refEval L s pq.2)))
  invariant := by
    intro z z' hd h hne
    change L.differentList s s (A.colour s s (z' s (.inr (refEval L s pq.1))) (z' s (.inr (refEval L s pq.2))))
    rw [← hd s s (.inr (refEval L s pq.1)) (.inr (refEval L s pq.2)) (by simp) (by simp)]
    exact h hne

abbrev Test (L : LocalOrder A e Q) (s : S) :=
  Sum (EvalPair X 2) (Sum (Sigma (Power X 2)) (RefInput L s × RefInput L s))

noncomputable def condition (hJ : FiniteFamily J) : Test L s → FiniteCondition A (Eval J X)
  | .inl p => polyCondition p
  | .inr (.inl p) => domainCondition L hJ p
  | .inr (.inr pq) => sepCondition L s pq

/-- The finite line construction globalizes by output compactness over
    auxiliary frame variables. It never requires the operation to fix them. -/
theorem ambient_injection [Countable S] [∀ t, Countable (X t)] [∀ t u, Finite (A.Colour t u)]
    (hJ : FiniteFamily J) (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (link : L.FibreLink s) (D : Binary.SectionDichotomy L s) (f : Binary L)
    (hfirst : ∃ a b y, f.act s a y ≠ f.act s b y)
    (hsecond : ∃ x a b, f.act s x a ≠ f.act s x b) :
    ∃ k : Binary L, Function.Injective (fun p : RefInput L s => k.act s p.1 p.2) := by
  classical
  let : Finite (Sigma J) := hJ.to_finite
  let (t : S) : Finite (J t) := Finite.of_injective (fun x => (⟨t,x⟩ : Sigma J)) (by intro a b h; cases h; rfl)
  let (t : S) : Countable (J t) := inferInstance
  let toRef (x : {x : X s // L.Domain s x}) : RefValue L s := ⟨L.value s x.val,x.val,x.property,rfl⟩
  have onto : Function.Surjective toRef := fun x => ⟨⟨refPoint L x,refPoint_domain L x⟩,Subtype.ext (refPoint_value L x)⟩
  let : Countable (RefValue L s) := Function.Surjective.countable onto
  have sat (qs : List (Test L s)) : ∃ z : Assignment (Eval J X) X,
      FixesFrame (fun _ => Sum.inl) e z ∧ ∀ q ∈ qs, (condition L s hJ q).test z := by
    let inputs : Test L s → List (RefInput L s) := fun q => match q with
      | .inr (.inr pq) => [pq.1,pq.2]
      | _ => []
    obtain ⟨k,hk⟩ := f.finite_separation s D link (full_edge_transitive hom) (hfirst) (hsecond) (qs.flatMap inputs)
    let z := withFrame e k.run
    have hz : FixesFrame (fun _ => Sum.inl) e z := fun _ _ => rfl
    refine ⟨z,hz,?_⟩
    intro q hq
    rcases q with p | p | pq
    · exact k.preserves p
    · change (∀ i, L.Domain p.1 (p.2 i)) → framedDomain L z p
      intro hp
      apply (framedDomain_iff L hz p).mpr
      change L.Domain p.1 (k.run p.1 p.2)
      rw [← two_eta p.2]
      exact k.closed _ _ _ (hp 0) (hp 1)
    · intro hne
      have hm : pq.1 ∈ qs.flatMap inputs := List.mem_flatMap.mpr ⟨.inr (.inr pq),hq,by simp [inputs]⟩
      have hn : pq.2 ∈ qs.flatMap inputs := List.mem_flatMap.mpr ⟨.inr (.inr pq),hq,by simp [inputs]⟩
      have h := hk pq.1 hm pq.2 hn hne
      exact (L.different_iff (k.closed s _ _ (refPoint_domain L pq.1.1) (refPoint_domain L pq.1.2))
        (k.closed s _ _ (refPoint_domain L pq.2.1) (refPoint_domain L pq.2.2))).mpr (fun he => h (Subtype.ext he))
  obtain ⟨z,hz,ht⟩ := Compactness.finite_test_compactness (condition L s hJ) (fun _ => Sum.inl) e hJ hom sat
  let k : Binary L := ⟨eval z,fun p => ht (.inl p),by
    intro t x y hx hy
    apply (framedDomain_iff L hz ⟨t,two x y⟩).mp
    apply ht (.inr (.inl ⟨t,two x y⟩))
    intro i
    rcases fin2_cases i with rfl | rfl
    · simpa only [two_zero] using hx
    · simpa only [two_one] using hy⟩
  refine ⟨k,?_⟩
  intro p q he
  by_contra hn
  have hd := ht (.inr (.inr (p,q))) hn
  exact ((L.different_iff (k.closed s _ _ (refPoint_domain L p.1) (refPoint_domain L p.2))
    (k.closed s _ _ (refPoint_domain L q.1) (refPoint_domain L q.2))).mp hd) (congrArg Subtype.val he)

/-- The ambient injection gives the finite reference grids of the previous
    placement lemma on the very same actual fibre. -/
theorem ambient_grid [Countable S] [∀ t, Countable (X t)] [∀ t u, Finite (A.Colour t u)]
    [Nonempty Q] [NoMaxOrder Q]
    (hJ : FiniteFamily J) (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (link : L.FibreLink s) (D : Binary.SectionDichotomy L s) (f : Binary L)
    (hfirst : ∃ a b y, f.act s a y ≠ f.act s b y)
    (hsecond : ∃ x a b, f.act s x a ≠ f.act s x b)
    (dense : ∀ l h : Q, l < h → ∃ x, L.Domain s x ∧ l < L.value s x ∧ L.value s x < h)
    (m : Nat) : ∃ k : Binary L, Nonempty (Grid (refOutput L k.run s) m) := by
  obtain ⟨k,hk⟩ := ambient_injection L s hJ hom link D f hfirst hsecond
  exact ⟨k,ref_grid L k.run s dense (fun p q he => hk (Subtype.ext he)) m⟩

end Compact
end NspFormalization.StandardNativeRowInjectionRepair
