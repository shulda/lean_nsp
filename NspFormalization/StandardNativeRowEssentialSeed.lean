import NspFormalization.StandardNativeRowSectionDichotomy
import NspFormalization.CoordinateEssentiality

namespace NspFormalization.StandardNativeRowEssentialSeed
open OrderPlacement OrderPlacement.LocalOrder BinaryExtraction
open StandardNativeRowLexGrid StandardNativeRowInjectionRepair StandardNativeRowSectionDichotomy
open SafeNativeRowCompiler SafeComponentIndependence CoordinateCharts

universe v a
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {J : S → Type v} {e : Assignment J X} {Q : Type a} [LinearOrder Q]
variable (L : LocalOrder A e Q) (ref : S)

/-- Ambient operations retaining just positive membership in the selected fibre. -/
structure Ambient (n : Nat) where
  run : Operation X n
  preserves : ListPreserving A run
  closed : ∀ t (xs : Fin n → X t), (∀ i, L.Domain t (xs i)) → L.Domain t (run t xs)

namespace Ambient
variable {L} {n : Nat} (f : Ambient L n)

noncomputable def act (xs : Fin n → RefValue L ref) : RefValue L ref :=
  ⟨L.value ref (f.run ref (fun i => refPoint L (xs i))), _,
    f.closed ref _ (fun i => refPoint_domain L (xs i)), rfl⟩

/-- Weak order preservation holds on all participating real sorts. -/
theorem read_le {s t : S} {xs : Fin n → X s} {ys : Fin n → X t}
    (hx : ∀ i, L.Domain s (xs i)) (hy : ∀ i, L.Domain t (ys i))
    (hle : ∀ i, L.value s (xs i) ≤ L.value t (ys i)) :
    L.value s (f.run s xs) ≤ L.value t (f.run t ys) := by
  have h := (listPreserving_iff f.run).mp f.preserves t s (fun c => ¬ L.lessList t s c) ys xs
    (fun i hlt => (not_lt_of_ge (hle i)) ((L.reads t s _ _ (hy i) (hx i)).mpr hlt))
  exact le_of_not_gt (fun hlt => h ((L.reads t s _ _ (f.closed t ys hy) (f.closed s xs hx)).mp hlt))

theorem act_read {t : S} {xs : Fin n → X t} (hx : ∀ i, L.Domain t (xs i))
    (ys : Fin n → RefValue L ref) (he : ∀ i, L.value t (xs i) = (ys i).val) :
    L.value t (f.run t xs) = (f.act ref ys).val := by
  apply le_antisymm
  · apply f.read_le hx (fun i => refPoint_domain L (ys i))
    intro i; rw [refPoint_value]; exact (he i).le
  · apply f.read_le (fun i => refPoint_domain L (ys i)) hx
    intro i; rw [refPoint_value]; exact (he i).ge

theorem act_monotone {xs ys : Fin n → RefValue L ref} (h : ∀ i, xs i ≤ ys i) :
    f.act ref xs ≤ f.act ref ys := by
  change (f.act ref xs).val ≤ (f.act ref ys).val
  apply f.read_le (fun i => refPoint_domain L (xs i)) (fun i => refPoint_domain L (ys i))
  intro i; rw [refPoint_value,refPoint_value]; exact h i

theorem separates {xs ys : Fin n → RefValue L ref} (h : ∀ i, xs i ≠ ys i) :
    f.act ref xs ≠ f.act ref ys := by
  let x := fun i => refPoint L (xs i)
  let y := fun i => refPoint L (ys i)
  have hd := (listPreserving_iff f.run).mp f.preserves ref ref (L.differentList ref ref) x y (by
    intro i
    apply (L.different_iff (refPoint_domain L (xs i)) (refPoint_domain L (ys i))).mpr
    rw [refPoint_value,refPoint_value]
    exact fun he => h i (Subtype.ext he))
  intro he
  exact ((L.different_iff (f.closed ref x (fun i => refPoint_domain L (xs i)))
    (f.closed ref y (fun i => refPoint_domain L (ys i)))).mp hd) (congrArg Subtype.val he)

/-- Pinned ambient operations preserve positive fibre membership. -/
def ofPinned (L : LocalOrder A e Q) {g : Operation X n} (hg : ListPreserving A g) (hp : Pins e g) : Ambient L n where
  run := g
  preserves := hg
  closed := by
    intro t xs hx s j
    have h := (listPreserving_iff g).mp hg s t (L.domainList s t j) (fun _ => e s j) xs (fun i => hx i s j)
    have he : g s (fun _ => e s j) = e s j := hp s j
    rwa [he] at h

end Ambient

section EqualityCode

open CoordinateCharts (RealPair firstEntry secondEntry)

/-- The two real representatives encode equality of ordered values, not
    equality of the representatives themselves. -/
def codeDomain (t : Assignment (RealPair.{0,v} ref) X) : Prop :=
  L.Domain ref (firstEntry t) ∧ L.Domain ref (secondEntry t)

noncomputable def codeBit (t : Assignment (RealPair.{0,v} ref) X) : Bool := by
  classical
  exact decide (L.value ref (firstEntry t) ≠ L.value ref (secondEntry t))

theorem bit_false_iff (t : Assignment (RealPair.{0,v} ref) X) :
    codeBit L ref t = false ↔ L.value ref (firstEntry t) = L.value ref (secondEntry t) := by
  classical
  simp [codeBit]

theorem bit_true_iff (t : Assignment (RealPair.{0,v} ref) X) :
    codeBit L ref t = true ↔ L.value ref (firstEntry t) ≠ L.value ref (secondEntry t) := by
  classical
  simp [codeBit]

noncomputable def equalityCode (hne : ∃ a b : RefValue L ref, a ≠ b) : BooleanCode X (RealPair.{0,v} ref) where
  domain := codeDomain L ref
  bit := codeBit L ref
  onto b := by
    obtain ⟨a,c,hac⟩ := hne
    cases b
    · exact ⟨pairAssignment (refPoint L a,refPoint L a),
        ⟨refPoint_domain L a,refPoint_domain L a⟩,(bit_false_iff L ref _).mpr rfl⟩
    · refine ⟨pairAssignment (refPoint L a,refPoint L c),
        ⟨refPoint_domain L a,refPoint_domain L c⟩,(bit_true_iff L ref _).mpr ?_⟩
      change L.value ref (refPoint L a) ≠ L.value ref (refPoint L c)
      rw [refPoint_value,refPoint_value]
      exact fun he => hac (Subtype.ext he)

theorem code_invariant (hne : ∃ a b : RefValue L ref, a ≠ b) : (equalityCode L ref hne).Invariant A e := by
  intro m hm t ht
  have dom (x : X ref) (hx : L.Domain ref x) : L.Domain ref (m.forward ref x) := by
    intro s j
    rw [← hm s j,m.preserves]
    exact hx s j
  have hx := dom _ ht.1
  have hy := dom _ ht.2
  refine ⟨⟨hx,hy⟩,?_⟩
  let x := firstEntry t
  let y := secondEntry t
  have he : L.value ref (m.forward ref x) ≠ L.value ref (m.forward ref y) ↔ L.value ref x ≠ L.value ref y := by
    rw [← L.different_iff hx hy,m.preserves,L.different_iff ht.1 ht.2]
  change codeBit L ref (fun s i => m.forward s (t s i)) = codeBit L ref t
  cases h : codeBit L ref t with
  | false => apply (bit_false_iff L ref _).mpr; exact not_ne_iff.mp (fun h' => (he.mp h') ((bit_false_iff L ref t).mp h))
  | true => exact (bit_true_iff L ref _).mpr (he.mpr ((bit_true_iff L ref t).mp h))

variable {L} {n : Nat} (f : Ambient L n)

/-- A unary factor is injective, by preservation of disequality on diagonal
    tuples. Its equality read is therefore exactly the chosen projection. -/
theorem essential_eq_iff (i : Fin n) (hi : ∀ xs ys, xs i = ys i → f.act ref xs = f.act ref ys)
    (xs ys : Fin n → RefValue L ref) : f.act ref xs = f.act ref ys ↔ xs i = ys i := by
  refine ⟨?_,hi xs ys⟩
  intro h
  by_contra hn
  have hd := f.separates ref (xs := fun _ => xs i) (ys := fun _ => ys i) (fun _ => hn)
  exact hd ((hi xs (fun _ => xs i) rfl).symm.trans (h.trans (hi ys (fun _ => ys i) rfl)))

theorem code_projection (hne : ∃ a b : RefValue L ref, a ≠ b)
    (hu : ArityReduction.EssentiallyUnary (f.act ref)) : (equalityCode L ref hne).ProjectionAction f.run := by
  obtain ⟨i,hi⟩ := hu
  refine ⟨i,?_⟩
  intro ts ht
  let xs : Fin n → RefValue L ref := fun k => ⟨L.value ref (firstEntry (ts k)),firstEntry (ts k),(ht k).1,rfl⟩
  let ys : Fin n → RefValue L ref := fun k => ⟨L.value ref (secondEntry (ts k)),secondEntry (ts k),(ht k).2,rfl⟩
  have hx := f.closed ref (fun k => firstEntry (ts k)) (fun k => (ht k).1)
  have hy := f.closed ref (fun k => secondEntry (ts k)) (fun k => (ht k).2)
  refine ⟨⟨hx,hy⟩,?_⟩
  have ex := f.act_read ref (fun k => (ht k).1) xs (fun _ => rfl)
  have ey := f.act_read ref (fun k => (ht k).2) ys (fun _ => rfl)
  have he : L.value ref (firstEntry (evaluate (columns ts) f.run)) = L.value ref (secondEntry (evaluate (columns ts) f.run)) ↔
      L.value ref (firstEntry (ts i)) = L.value ref (secondEntry (ts i)) := by
    change L.value ref (f.run ref (fun k => firstEntry (ts k))) = L.value ref (f.run ref (fun k => secondEntry (ts k))) ↔ _
    rw [ex,ey]
    exact Subtype.val_inj.trans ((essential_eq_iff ref f i hi xs ys).trans Subtype.val_inj.symm)
  change codeBit L ref (evaluate (columns ts) f.run) = codeBit L ref (ts i)
  cases hb : codeBit L ref (ts i) with
  | false => exact (bit_false_iff L ref _).mpr (he.mpr ((bit_false_iff L ref _).mp hb))
  | true => exact (bit_true_iff L ref _).mpr (fun h => (bit_true_iff L ref _).mp hb (he.mp h))

end EqualityCode

section Nonhard
open Cslib.Complexity
variable [Finite S] [DecidableEq S] [∀ t, Countable (X t)] [∀ t r, Finite (A.Colour t r)]

/-- Nonhardness supplies a genuine ambient operation with more than one
    essential argument on the chosen actual ordered image. -/
theorem exists_essential (hJ : FiniteFamily J)
    (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hne : ∃ a b : RefValue L ref, a ≠ b) :
    ∃ n, 0 < n ∧ ∃ f : Ambient L n, ¬ ArityReduction.EssentiallyUnary (f.act ref) := by
  classical
  by_contra h
  apply StandardNonhard.no_nae nonhard (fun _ => relocates_of_homogeneous hom)
  let C := equalityCode L ref hne
  refine ⟨J,RealPair.{0,v} ref,e,hJ,pairSlots_finite ref ref,C,?_⟩
  apply C.nae_pp e hJ (pairSlots_finite ref ref) hom (relocates_of_homogeneous hom) (code_invariant L ref hne)
  intro n hn g hp hg
  let f := Ambient.ofPinned L hg hp
  exact code_projection ref f hne (by by_contra hu; exact h ⟨n,hn,f,hu⟩)

end Nonhard
section Minor

variable {L} {n : Nat} (f : Ambient L n)

/-- An ambient binary minor of an ambient operation, with actual binary
    operations as its arguments. -/
def binaryMinor (gs : Fin n → Binary L) : Binary L where
  run := compose f.run (fun i => (gs i).run)
  preserves := compose_preserves f.preserves (fun i => (gs i).preserves)
  closed := fun t x y hx hy => f.closed t _ (fun i => (gs i).closed t x y hx hy)

theorem binaryMinor_act (gs : Fin n → Binary L) (x y : RefValue L ref) :
    (binaryMinor f gs).act ref x y = f.act ref (fun i => (gs i).act ref x y) := by
  apply Subtype.ext
  change L.value ref (f.run ref (fun i => (gs i).run ref (two (refPoint L x) (refPoint L y)))) = _
  exact f.act_read ref (fun i => (gs i).closed _ _ _ (refPoint_domain L x) (refPoint_domain L y)) _ (fun _ => rfl)

/-- One essential position, plus a witness that the operation does not
    factor through that position. The second witness need not change only
    a single other position. -/
theorem witnesses_of_not_unary (hn : 0 < n) (hu : ¬ ArityReduction.EssentiallyUnary (f.act ref)) :
    ∃ (i : Fin n) (a a' b b' : Fin n → RefValue L ref),
      (∀ j, j ≠ i → a j = a' j) ∧ f.act ref a ≠ f.act ref a' ∧ b i = b' i ∧ f.act ref b < f.act ref b' := by
  classical
  have hw : ∃ (i : Fin n) (a a' : Fin n → RefValue L ref), (∀ j, j ≠ i → a j = a' j) ∧ f.act ref a ≠ f.act ref a' := by
    by_contra hn'
    apply hu
    refine ⟨⟨0,hn⟩,fun x y _ => ArityReduction.constant_of_ignores (f.act ref) ?_ x y⟩
    intro i p q he
    by_contra hne
    exact hn' ⟨i,p,q,he,hne⟩
  obtain ⟨i,a,a',haa,hne⟩ := hw
  have hw' : ∃ b b' : Fin n → RefValue L ref, b i = b' i ∧ f.act ref b ≠ f.act ref b' := by
    by_contra h
    apply hu
    refine ⟨i,fun x y he => ?_⟩
    by_contra hne
    exact h ⟨x,y,he,hne⟩
  obtain ⟨b,b',hbb,hbb'⟩ := hw'
  rcases lt_or_gt_of_ne hbb' with hh | hh
  · exact ⟨i,a,a',b,b',haa,hne,hbb,hh⟩
  · exact ⟨i,a,a',b',b,haa,hne,hbb.symm,hh⟩

end Minor
section Enclosing
variable [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q]
variable {geomRef : S} (D : DomainReader L) (P : Geometry L geomRef)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)

include D P normal hom in
/-- Move a real ordered triple, sending its middle representative to a
    prescribed one and enclosing both other prescribed values. The two
    endpoints move in different gaps of the fixed middle frame. -/
theorem enclosing_move (l m h a b c : RefValue L ref) (hlm : l < m) (hmh : m < h) :
    ∃ move : Relabelling A,
      (∀ t (x : X t), L.Domain t x → L.Domain t (move.forward t x)) ∧
      move.forward ref (refPoint L m) = refPoint L a ∧
      L.value ref (move.forward ref (refPoint L l)) < b.val ∧
      L.value ref (move.forward ref (refPoint L l)) < c.val ∧
      b.val < L.value ref (move.forward ref (refPoint L h)) ∧
      c.val < L.value ref (move.forward ref (refPoint L h)) := by
  classical
  obtain ⟨k,hk⟩ := CoordinateForest.sort_transitive (full_edge_transitive hom) ref (refPoint L m) (refPoint L a)
  change k.forward ref (refPoint L m) = refPoint L a at hk
  let link := SafeBandProfiles.fibreLink L D ref
  have kd : ∀ t (x : X t), L.Domain t x → L.Domain t (k.forward t x) :=
    fun _ _ hx => link.transfer L k hx (refPoint_domain L m) (hk ▸ refPoint_domain L a)
  let x := k.forward ref (refPoint L l)
  let z := k.forward ref (refPoint L h)
  have hx : L.Domain ref x := kd _ _ (refPoint_domain L l)
  have hz : L.Domain ref z := kd _ _ (refPoint_domain L h)
  have hxa : L.value ref x < a.val := by
    rw [← refPoint_value L a,← hk]
    apply (L.reads ref ref _ _ hx (kd _ _ (refPoint_domain L m))).mpr
    rw [k.preserves]
    apply (L.reads ref ref _ _ (refPoint_domain L l) (refPoint_domain L m)).mp
    rwa [refPoint_value,refPoint_value]
  have haz : a.val < L.value ref z := by
    rw [← refPoint_value L a,← hk]
    apply (L.reads ref ref _ _ (kd _ _ (refPoint_domain L m)) hz).mpr
    rw [k.preserves]
    apply (L.reads ref ref _ _ (refPoint_domain L m) (refPoint_domain L h)).mp
    rwa [refPoint_value,refPoint_value]
  obtain ⟨lh,hbelow⟩ := exists_lt (min a.val (min b.val c.val))
  obtain ⟨ll,hll⟩ := exists_lt lh
  obtain ⟨rl,habove⟩ := exists_gt (max a.val (max b.val c.val))
  obtain ⟨rh,hrh⟩ := exists_gt rl
  have hla : lh < a.val := lt_of_lt_of_le hbelow (min_le_left _ _)
  have hlb : lh < b.val := lt_of_lt_of_le hbelow ((min_le_right _ _).trans (min_le_left _ _))
  have hlc : lh < c.val := lt_of_lt_of_le hbelow ((min_le_right _ _).trans (min_le_right _ _))
  have hra : a.val < rl := lt_of_le_of_lt (le_max_left _ _) habove
  have hrb : b.val < rl := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) habove
  have hrc : c.val < rl := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) habove
  obtain ⟨lo,hlo⟩ := exists_lt (min (L.value ref x) ll)
  obtain ⟨hi,hhi⟩ := exists_gt (max (L.value ref z) rh)
  let B := ULift.{v} Bool
  let left : B := ⟨false⟩
  let right : B := ⟨true⟩
  let : Finite B := Finite.of_injective (fun i : B => i.down) ULift.down_injective
  let typ : B → S := fun _ => ref
  let w : ∀ i : B, X (typ i) := fun i => if i.down then z else x
  let pos : B → Q := fun i => if i.down then L.value ref z else L.value ref x
  let low : B → Q := fun i => if i.down then a.val else lo
  let high : B → Q := fun i => if i.down then hi else a.val
  let lowTarget : B → Q := fun i => if i.down then rl else ll
  let highTarget : B → Q := fun i => if i.down then rh else lh
  let ftyp : PUnit.{v+1} → S := fun _ => ref
  let frame := pack ftyp (fun _ => refPoint L a)
  have hpos : Function.Injective pos := by
    rintro ⟨i⟩ ⟨j⟩ he
    cases i <;> cases j <;> simp [pos] at he ⊢
    · exact (ne_of_lt (hxa.trans haz) he).elim
    · exact (ne_of_gt (hxa.trans haz) he).elim
  have hdom : ∀ i, L.Domain (typ i) (w i) := by
    rintro ⟨i⟩; cases i <;> simp [typ,w,hx,hz]
  have hread : ∀ i, L.value (typ i) (w i) = pos i := by
    rintro ⟨i⟩; cases i <;> rfl
  have hgaps : ∀ i : B, low i < pos i ∧ pos i < high i := by
    rintro ⟨i⟩; cases i
    · exact ⟨lt_of_lt_of_le hlo (min_le_left _ _),hxa⟩
    · exact ⟨haz,lt_of_le_of_lt (le_max_left _ _) hhi⟩
  have htargets : ∀ i : B, low i ≤ lowTarget i ∧ lowTarget i < highTarget i ∧ highTarget i ≤ high i := by
    rintro ⟨i⟩; cases i
    · exact ⟨(lt_of_lt_of_le hlo (min_le_right _ _)).le,hll,hla.le⟩
    · exact ⟨hra.le,hrh,(lt_of_le_of_lt (le_max_right _ _) hhi).le⟩
  have hdisj : ∀ i j : B, i ≠ j → high i ≤ low j ∨ high j ≤ low i := by
    rintro ⟨i⟩ ⟨j⟩ hn
    cases i <;> cases j <;> first | exact (hn rfl).elim | exact Or.inl le_rfl | exact Or.inr le_rfl
  have hgap : ∀ i (t : S) (j : Slot ftyp t), L.Domain t (frame t j) →
      L.value t (frame t j) ≤ low i ∨ high i ≤ L.value t (frame t j) := by
    rintro ⟨i⟩ t ⟨j,hj⟩ _
    change ref = t at hj
    subst t
    change L.value ref (refPoint L a) ≤ low ⟨i⟩ ∨ high ⟨i⟩ ≤ L.value ref (refPoint L a)
    rw [refPoint_value]
    cases i
    · exact Or.inr le_rfl
    · exact Or.inl le_rfl
  obtain ⟨g,hg,hmove⟩ := L.place_in_gaps frame (slot_finite ftyp) P.link normal hom P.triangles P.colour P.forward P.menu P.dense
    typ w id pos hdom hread hpos id low high lowTarget highTarget hgaps htargets
    (by intro i j he hlt; change i = j at he; subst j; exact (lt_irrefl _ hlt).elim) hdisj hgap
  have hfix : g.forward ref (refPoint L a) = refPoint L a := hg ref (slot ftyp PUnit.unit)
  let move := k.thenMove g
  have hm : move.forward ref (refPoint L m) = refPoint L a := by
    change g.forward ref (k.forward ref (refPoint L m)) = _
    rw [hk,hfix]
  refine ⟨move,fun _ _ hd => link.transfer L move hd (refPoint_domain L m) (hm ▸ refPoint_domain L a),hm,?_,?_,?_,?_⟩
  · exact lt_trans (hmove left).2.2 hlb
  · exact lt_trans (hmove left).2.2 hlc
  · exact lt_trans hrb (hmove right).2.1
  · exact lt_trans hrc (hmove right).2.1

include D P normal hom in
/-- Precompose the second variable by the enclosing fibre-stabilizing
    real relabelling. The operation remains defined on every ambient sort. -/
theorem enclosing_second (l m h a b c : RefValue L ref) (hlm : l < m) (hmh : m < h) :
    ∃ g : Binary L, (∀ x, g.act ref x m = a) ∧
      (∀ x, g.act ref x l < b ∧ g.act ref x l < c) ∧
      ∀ x, b < g.act ref x h ∧ c < g.act ref x h := by
  obtain ⟨move,hd,hm,hlb,hlc,hrb,hrc⟩ := enclosing_move L ref D P normal hom l m h a b c hlm hmh
  let g := (Binary.moved L move hd).mix (Binary.proj L 1) (Binary.proj L 1)
  have read (x y : RefValue L ref) : (g.act ref x y).val = L.value ref (move.forward ref (refPoint L y)) := by
    simp only [g,Binary.act_mix,Binary.act_proj_one,Binary.moved_read]
  refine ⟨g,?_,?_,?_⟩
  · intro x; apply Subtype.ext; rw [read,hm,refPoint_value]
  · intro x; change (g.act ref x l).val < b.val ∧ (g.act ref x l).val < c.val
    rw [read]; exact ⟨hlb,hlc⟩
  · intro x; change b.val < (g.act ref x h).val ∧ c.val < (g.act ref x h).val
    rw [read]; exact ⟨hrb,hrc⟩

include D P normal hom in
/-- The enclosing-triangle arity reduction on the actual selected image.
    No recurrent orbital or connected power hypothesis is needed. -/
theorem essential_binary {n : Nat} (f : Ambient L n) (hn : 0 < n)
    (hu : ¬ ArityReduction.EssentiallyUnary (f.act ref)) :
    ∃ k : Binary L, (∃ x y z, k.act ref x z ≠ k.act ref y z) ∧
      ∃ x y z, k.act ref x y ≠ k.act ref x z := by
  classical
  obtain ⟨i,a,a',b,b',haa,hess,hbb,hlt⟩ := witnesses_of_not_unary ref f hn hu
  let m := a i
  have hdense := image_dense L ref P normal hom ⟨refPoint L m,refPoint_domain L m⟩
  obtain ⟨p,hp⟩ := exists_lt m.val
  obtain ⟨q,hq⟩ := exists_gt m.val
  obtain ⟨x,hx,_,hxm⟩ := hdense p m.val hp
  obtain ⟨y,hy,hmy,_⟩ := hdense m.val q hq
  let l : RefValue L ref := ⟨L.value ref x,x,hx,rfl⟩
  let h : RefValue L ref := ⟨L.value ref y,y,hy,rfl⟩
  have enclose (j : Fin n) := enclosing_second L ref D P normal hom l m h (a j) (b j) (b' j)
    (show l < m from hxm) (show m < h from hmy)
  let gs (j : Fin n) : Binary L := if j = i then Binary.proj L 0 else Classical.choose (enclose j)
  have middle (j : Fin n) (hj : j ≠ i) (x : RefValue L ref) : (gs j).act ref x m = a j := by
    rw [show gs j = Classical.choose (enclose j) by simp [gs,hj]]
    exact (Classical.choose_spec (enclose j)).1 x
  have low (j : Fin n) (hj : j ≠ i) (x : RefValue L ref) :
      (gs j).act ref x l < b j ∧ (gs j).act ref x l < b' j := by
    rw [show gs j = Classical.choose (enclose j) by simp [gs,hj]]
    exact (Classical.choose_spec (enclose j)).2.1 x
  have high (j : Fin n) (hj : j ≠ i) (x : RefValue L ref) :
      b j < (gs j).act ref x h ∧ b' j < (gs j).act ref x h := by
    rw [show gs j = Classical.choose (enclose j) by simp [gs,hj]]
    exact (Classical.choose_spec (enclose j)).2.2 x
  have ei (x y : RefValue L ref) : (gs i).act ref x y = x := by simp [gs]
  let k := binaryMinor f gs
  have ea : (fun j => (gs j).act ref (a i) m) = a := by
    funext j
    by_cases hj : j = i
    · subst j; exact ei _ _
    · exact middle j hj _
  have ea' : (fun j => (gs j).act ref (a' i) m) = a' := by
    funext j
    by_cases hj : j = i
    · subst j; exact ei _ _
    · exact (middle j hj _).trans (haa j hj)
  refine ⟨k,⟨a i,a' i,m,?_⟩,b i,l,h,?_⟩
  · change (binaryMinor f gs).act ref (a i) m ≠ (binaryMinor f gs).act ref (a' i) m
    rw [binaryMinor_act,binaryMinor_act,ea,ea']
    exact hess
  · have hlo : k.act ref (b i) l ≤ f.act ref b := by
      change (binaryMinor f gs).act ref (b i) l ≤ _
      rw [binaryMinor_act]
      apply f.act_monotone ref
      intro j
      by_cases hj : j = i
      · subst j; rw [ei]
      · exact (low j hj _).1.le
    have hhi : f.act ref b' ≤ k.act ref (b i) h := by
      change _ ≤ (binaryMinor f gs).act ref (b i) h
      rw [binaryMinor_act]
      apply f.act_monotone ref
      intro j
      by_cases hj : j = i
      · subst j; rw [ei,hbb]
      · exact (high j hj _).2.le
    exact ne_of_lt (lt_of_le_of_lt hlo (lt_of_lt_of_le hlt hhi))

end Enclosing

section Native
open Cslib.Complexity
variable [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q]
variable [Finite S] [DecidableEq S] [∀ t, Countable (X t)] [∀ t r, Finite (A.Colour t r)]
variable {geomRef : S} (D : DomainReader L) (P : Geometry L geomRef)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include D P normal hom nonhard in
/-- Any inhabited selected reference image has an actual essential binary
    operation on the full ambient template, by nonhardness. -/
theorem seed_of_nonhard (hJ : FiniteFamily J) (inh : ∃ x, L.Domain ref x) :
    ∃ k : Binary L, (∃ x y z, k.act ref x z ≠ k.act ref y z) ∧
      ∃ x y z, k.act ref x y ≠ k.act ref x z := by
  obtain ⟨x,hx⟩ := inh
  let a : RefValue L ref := ⟨L.value ref x,x,hx,rfl⟩
  obtain ⟨r,hr⟩ := exists_gt a.val
  obtain ⟨y,hy,hay,_⟩ := image_dense L ref P normal hom ⟨x,hx⟩ a.val r hr
  let b : RefValue L ref := ⟨L.value ref y,y,hy,rfl⟩
  obtain ⟨n,hn,f,hf⟩ := exists_essential L ref hJ hom nonhard ⟨a,b,ne_of_lt (show a < b from hay)⟩
  exact essential_binary L ref D P normal hom f hn hf

include D P normal hom nonhard in
/-- Discharge the essential binary premise of the multicolour injection. -/
theorem multicolour_injection (hJ : FiniteFamily J) (inh : ∃ x, L.Domain ref x) (multi : Multicolour L ref) :
    ∃ k : Binary L, Function.Injective (fun p : RefInput L ref => k.act ref p.1 p.2) := by
  obtain ⟨f,hfirst,hsecond⟩ := seed_of_nonhard L ref D P normal hom nonhard hJ inh
  exact injection_of_nonhard L ref D P normal hom nonhard hJ multi f hfirst hsecond

include D P normal hom nonhard in
/-- The multicolour reference grid now follows from actual nonhardness and
    the existing placement geometry, with no supplied operation. -/
theorem multicolour_grid (hJ : FiniteFamily J) (inh : ∃ x, L.Domain ref x) (multi : Multicolour L ref) (m : Nat) :
    ∃ k : Binary L, Nonempty (Grid (refOutput L k.run ref) m) := by
  obtain ⟨f,hfirst,hsecond⟩ := seed_of_nonhard L ref D P normal hom nonhard hJ inh
  exact grid_of_nonhard L ref D P normal hom nonhard hJ multi f hfirst hsecond m

end Native
end NspFormalization.StandardNativeRowEssentialSeed
