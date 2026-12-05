import NspFormalization.RootedSquares

namespace NspFormalization.RootedCopy
open RootedSquares OwnerQuotient CutGeometry
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {J I K : S → Type v} (g : Assignment J X)

/-- Keep the given finite diagram internally, but prescribe new spokes to
    the frame using one actual rooted-type representative per index. -/
def labels (A : Palette S X) (g : Assignment J X) (f roots : Assignment I X) :
    Labels A (FrameAnd J I) := fun s t x y =>
  match x, y with
  | .inl x, .inl y => A.colour s t (g s x) (g t y)
  | .inl x, .inr y => A.colour s t (g s x) (roots t y)
  | .inr x, .inl y => A.colour s t (roots s x) (g t y)
  | .inr x, .inr y => A.colour s t (f s x) (f t y)

/-- The two prescribed rooted types jointly exhibit each required pair colour. -/
def Available (f roots : Assignment I X) : Prop :=
  ∀ s t i j, ∃ a : X s, ∃ b : X t,
    SameRoot (A := A) g a (roots s i) ∧ SameRoot (A := A) g b (roots t j) ∧
      A.colour s t a b = A.colour s t (f s i) (f t j)

theorem admissible {f roots : Assignment I X} (hav : Available (A := A) g f roots) :
    Admissible A (labels A g f roots) := by
  let d := labels A g f roots
  have conv (s t : S) (x : FrameAnd J I s) (y : FrameAnd J I t) :
      d t s y x = A.converse s t (d s t x y) := by
    cases x <;> cases y <;> exact A.colour_converse _ _ _ _
  let T (s t r : S) (x : FrameAnd J I s) (y : FrameAnd J I t) (z : FrameAnd J I r) :=
    Triangle A s t r (d s t x y) (d t r y z) (d s r x z)
  have swap₁ : ∀ {s t r} {x : FrameAnd J I s} {y : FrameAnd J I t} {z : FrameAnd J I r},
      T s t r x y z → T t s r y x z := by
    intro s t r x y z h
    unfold T at *
    rw [conv s t x y]
    exact Triangle.swap12 h
  have swap₂ : ∀ {s t r} {x : FrameAnd J I s} {y : FrameAnd J I t} {z : FrameAnd J I r},
      T s t r x y z → T s r t x z y := by
    intro s t r x y z h
    unfold T at *
    rw [conv t r y z]
    exact Triangle.swap23 h
  have mixed (s t r : S) (x : J s) (y : I t) (z : I r) :
      T s t r (.inl x) (.inr y) (.inr z) := by
    obtain ⟨a,b,ha,hb,hc⟩ := hav t r y z
    exact ⟨g s x,a,b,ha s x,hc,hb s x⟩
  refine ⟨?_,conv,?_⟩
  · intro s x
    cases x <;> exact (A.identity_iff _ _ _).mpr rfl
  · intro s t r x y z
    change T s t r x y z
    rcases x with x|x <;> rcases y with y|y <;> rcases z with z|z
    all_goals first
      | exact mixed _ _ _ _ _ _
      | exact swap₁ (mixed _ _ _ _ _ _)
      | exact swap₂ (swap₁ (mixed _ _ _ _ _ _))
      | exact ⟨g _ x,g _ y,g _ z,rfl,rfl,rfl⟩
      | exact ⟨g _ x,g _ y,roots _ z,rfl,rfl,rfl⟩
      | exact ⟨g _ x,roots _ y,g _ z,rfl,rfl,rfl⟩
      | exact ⟨roots _ x,g _ y,g _ z,rfl,rfl,rfl⟩
      | exact ⟨f _ x,f _ y,f _ z,rfl,rfl,rfl⟩

/-- Copy the whole finite diagram with prescribed rooted types, extending
    any matching tuple of already fixed entries. No distinctness condition
    is imposed on the frame, the diagram, or the prescribed entries. -/
theorem copy_over (hJ : FiniteFamily J) (hI : FiniteFamily I) (hK : FiniteFamily K)
    (hn : ∀ L : S → Type v, TriangleNormal A L)
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
    {f roots : Assignment I X} (hav : Available (A := A) g f roots)
    (idx : ∀ s, K s → I s) (pin : Assignment K X)
    (hp : ∀ s i, SameRoot (A := A) g (pin s i) (roots s (idx s i)))
    (hc : ∀ s t i j, A.colour s t (pin s i) (pin t j) =
      A.colour s t (f s (idx s i)) (f t (idx t j))) :
    ∃ t : Assignment I X,
      (∀ s r i j, A.colour s r (t s i) (t r j) = A.colour s r (f s i) (f r j)) ∧
      (∀ s i, SameRoot (A := A) g (t s i) (roots s i)) ∧
      (∀ s i, t s (idx s i) = pin s i) := by
  let d := labels A g f roots
  have hd : Admissible A d := admissible g hav
  let inj (s : S) (i : FrameAnd J K s) : FrameAnd J I s :=
    match i with | .inl i => .inl i | .inr i => .inr (idx s i)
  have agree : ∀ s t x y, A.colour s t (withFrame g pin s x) (withFrame g pin t y) =
      d s t (inj s x) (inj t y) := by
    intro s t x y
    rcases x with x|x <;> rcases y with y|y
    · rfl
    · exact hp t y s x
    · change A.colour s t (pin s x) (g t y) = A.colour s t (roots s (idx s x)) (g t y)
      rw [A.colour_converse t s (g t y) (pin s x),
        A.colour_converse t s (g t y) (roots s (idx s x)),hp s x t y]
    · exact hc s t x y
  obtain ⟨t,ht,hfix⟩ := realize_over_frame hd (hJ.sum hI) (hn _)
    (relocates_of_homogeneous hh) (hJ.sum hK) inj (withFrame g pin) agree
  refine ⟨fun s i => t s (.inr i),fun s r i j => ht s r (.inr i) (.inr j),?_,?_⟩
  · intro s i r j
    have he := ht r s (.inl j) (.inr i)
    change A.colour r s (t r (.inl j)) (t s (.inr i)) = A.colour r s (g r j) (roots s i) at he
    rw [show t r (.inl j) = g r j from hfix r (.inl j)] at he
    exact he
  · intro s i
    exact hfix s (.inr i)

/-- Copy with no extra prescribed points. -/
theorem copy (hJ : FiniteFamily J) (hI : FiniteFamily I)
    (hn : ∀ L : S → Type v, TriangleNormal A L)
    (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
    {f roots : Assignment I X} (hav : Available (A := A) g f roots) :
    ∃ t : Assignment I X,
      (∀ s r i j, A.colour s r (t s i) (t r j) = A.colour s r (f s i) (f r j)) ∧
      (∀ s i, SameRoot (A := A) g (t s i) (roots s i)) := by
  let K : S → Type v := fun _ => PEmpty
  have hK : FiniteFamily K := ⟨[],fun ⟨_,i⟩ => PEmpty.elim i⟩
  obtain ⟨t,ht,hr,_⟩ := copy_over g hJ hI hK hn hh hav
    (fun _ i => PEmpty.elim i) (fun _ i => PEmpty.elim i)
    (fun _ i => PEmpty.elim i) (fun _ _ i _ => PEmpty.elim i)
  exact ⟨t,ht,hr⟩

private theorem finite_only (s : S) (L : Type v) [Finite L] : FiniteFamily (Only s L) := by
  classical
  let : Fintype L := Fintype.ofFinite L
  apply only_finite (I := fun _ : Unit => L)
  refine ⟨(Finset.univ : Finset L).toList.map (fun i => ⟨(),i⟩),?_⟩
  rintro ⟨⟨⟩,i⟩
  exact List.mem_map.mpr ⟨i,by simp,rfl⟩

/-- The one-sort version fixes any selected part of the copied diagram. -/
theorem copy_single_over {s : S} {L M : Type v} [Finite L] [Finite M]
    (hJ : FiniteFamily J)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (f : L → X s) (o : X s)
    (hav : ∀ i j, ∃ a b : X s, SameRoot (A := A) g a o ∧ SameRoot (A := A) g b o ∧
      A.colour s s a b = A.colour s s (f i) (f j))
    (idx : M → L) (pin : M → X s) (hp : ∀ i, SameRoot (A := A) g (pin i) o)
    (hc : ∀ i j, A.colour s s (pin i) (pin j) = A.colour s s (f (idx i)) (f (idx j))) :
    ∃ t : L → X s, (∀ i j, A.colour s s (t i) (t j) = A.colour s s (f i) (f j)) ∧
      (∀ i, SameRoot (A := A) g (t i) o) ∧ ∀ i, t (idx i) = pin i := by
  let f' := onlyAssignment f
  let roots := onlyAssignment (fun _ : L => o)
  let p' := onlyAssignment pin
  let idx' (r : S) (i : Only s M r) : Only s L r := (idx i.1,i.2)
  have hav' : Available (A := A) g f' roots := by
    rintro a b ⟨i,⟨⟨ha⟩⟩⟩ ⟨j,⟨⟨hb⟩⟩⟩
    subst a; subst b
    exact hav i j
  have hp' : ∀ r i, SameRoot (A := A) g (p' r i) (roots r (idx' r i)) := by
    rintro r ⟨i,⟨⟨hr⟩⟩⟩
    subst r
    exact hp i
  have hc' : ∀ a b i j, A.colour a b (p' a i) (p' b j) =
      A.colour a b (f' a (idx' a i)) (f' b (idx' b j)) := by
    rintro a b ⟨i,⟨⟨ha⟩⟩⟩ ⟨j,⟨⟨hb⟩⟩⟩
    subst a; subst b
    exact hc i j
  obtain ⟨t,ht,hr,hfix⟩ := copy_over g hJ (finite_only s L) (finite_only s M)
    hn hh hav' idx' p' hp' hc'
  exact ⟨fun i => t s (slot L i),fun i j => ht s s (slot L i) (slot L j),
    fun i => hr s (slot L i),fun i => hfix s (slot M i)⟩

/-- Copy a finite one-sort diagram, without additional pins. -/
theorem copy_single {s : S} {L : Type v} [Finite L]
    (hJ : FiniteFamily J)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (f : L → X s) (o : X s)
    (hav : ∀ i j, ∃ a b : X s, SameRoot (A := A) g a o ∧ SameRoot (A := A) g b o ∧
      A.colour s s a b = A.colour s s (f i) (f j)) :
    ∃ t : L → X s, (∀ i j, A.colour s s (t i) (t j) = A.colour s s (f i) (f j)) ∧
      ∀ i, SameRoot (A := A) g (t i) o := by
  obtain ⟨t,ht,hr,_⟩ := copy_single_over g hJ hn hh f o hav
    (M := PEmpty) (fun i => PEmpty.elim i) (fun i => PEmpty.elim i)
    (fun i => PEmpty.elim i) (fun i _ => PEmpty.elim i)
  exact ⟨t,ht,hr⟩

/-- The image of a real rooted type in an actual cut quotient. -/
def OwnerOrbit {s : S} (E : Setoid (X s)) (o : X s) :=
  {q : Quotient E // ∃ x : X s, SameRoot (A := A) g x o ∧ Quotient.mk E x = q}

theorem ownerOrbit_iff {s : S} (E : Setoid (X s)) (o : X s) (q : Quotient E)
    (hJ : FiniteFamily J) (hh : ∀ I : S → Type v, Relocates A I) :
    (∃ x : X s, SameRoot (A := A) g x o ∧ Quotient.mk E x = q) ↔
    ∃ a : Relabelling A, (∀ r j, a.forward r (g r j) = g r j) ∧
      Quotient.mk E (a.forward s o) = q := by
  constructor
  · rintro ⟨x,hx,hq⟩
    obtain ⟨a,ha,hm⟩ := (sameRoot_iff_orbit g hJ hh o x).mp (fun r j => (hx r j).symm)
    exact ⟨a,ha,by rw [hm,hq]⟩
  · rintro ⟨a,ha,hq⟩
    have he := (sameRoot_iff_orbit g hJ hh o (a.forward s o)).mpr ⟨a,ha,rfl⟩
    exact ⟨a.forward s o,fun r j => (he r j).symm,hq⟩

/-- Long monochromatic lines can be copied into a single rooted type as
    soon as that type exhibits the forward colour. This includes converse
    and diagonal colours, with no restriction on coincidences with the frame. -/
theorem rooted_line {s : S} (o x : X s) (hx : SameRoot (A := A) g x o)
    (hJ : FiniteFamily J)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    {n : Nat} (f : Fin n → X s)
    (hf : ∀ i j, i < j → A.colour s s (f i) (f j) = A.colour s s o x) :
    ∃ t : Fin n → X s, (∀ i, SameRoot (A := A) g (t i) o) ∧
      ∀ i j, i < j → A.colour s s (t i) (t j) = A.colour s s o x := by
  let f' : ULift.{v} (Fin n) → X s := fun i => f i.down
  have hor : SameRoot (A := A) g o o := fun _ _ => rfl
  have hav : ∀ i j, ∃ a b : X s, SameRoot (A := A) g a o ∧ SameRoot (A := A) g b o ∧
      A.colour s s a b = A.colour s s (f' i) (f' j) := by
    intro i j
    rcases lt_trichotomy i.down j.down with h | h | h
    · exact ⟨o,x,hor,hx,(hf _ _ h).symm⟩
    · refine ⟨o,o,hor,hor,?_⟩
      change A.colour s s o o = A.colour s s (f i.down) (f j.down)
      rw [h,(A.identity_iff s _ _).mpr rfl,(A.identity_iff s _ _).mpr rfl]
    · refine ⟨x,o,hx,hor,?_⟩
      change A.colour s s x o = A.colour s s (f i.down) (f j.down)
      rw [A.colour_converse s s o x,A.colour_converse s s (f j.down) (f i.down),hf _ _ h]
  obtain ⟨t,ht,hr⟩ := copy_single g hJ hn hh f' o hav
  exact ⟨fun i => t ⟨i⟩,fun i => hr ⟨i⟩,fun i j h => (ht ⟨i⟩ ⟨j⟩).trans (hf i j h)⟩

/-- Finite orbits on an actual owner cut are singleton provided every
    colour outside the cut seen in the rooted type has arbitrarily long
    transitive monochromatic lines. -/
theorem finite_owner_orbit_singleton {s : S} (E : Setoid (X s))
    (hE : ColourInvariant (A.colour s s) E) (o : X s)
    (hJ : FiniteFamily J)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (lines : ∀ x, SameRoot (A := A) g x o → ¬ E.r o x → ∀ n : Nat,
      ∃ f : Fin n → X s, ∀ i j, i < j → A.colour s s (f i) (f j) = A.colour s s o x)
    [Finite (OwnerOrbit (A := A) g E o)] :
    ∀ x, SameRoot (A := A) g x o → E.r o x := by
  classical
  intro x hx
  by_contra he
  let O := OwnerOrbit (A := A) g E o
  let : Fintype O := Fintype.ofFinite O
  let n := Fintype.card O + 1
  obtain ⟨f,hf⟩ := lines x hx he n
  obtain ⟨t,hr,ht⟩ := rooted_line g o x hx hJ hn hh f hf
  let lift (i : Fin n) : O := ⟨Quotient.mk E (t i),t i,hr i,rfl⟩
  have inj : Function.Injective lift := by
    intro i j h
    have heq : E.r (t i) (t j) := Quotient.exact (congrArg Subtype.val h)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact he ((hE _ _ _ _ (ht i j hlt)).mp heq)
    · exact he ((hE _ _ _ _ (ht j i hlt)).mp (E.iseqv.symm heq))
  have hcard := Fintype.card_le_of_injective lift inj
  rw [Fintype.card_fin] at hcard
  exact (Nat.not_succ_le_self _ hcard)

open DirectedWalks

/-- The actual finite support of a directed walk, with the walk retained
    on that support. -/
theorem finite_walk_support {α : Type v} {R : α → α → Prop}
    {x y : α} {n : Nat} (h : Directed R x n y) :
    ∃ V : Finset α, ∃ a b : V,
      a.val = x ∧ b.val = y ∧ Directed (fun i j : V => R i.val j.val) a n b := by
  classical
  induction h with
  | nil x =>
    let a : ({x} : Finset α) := ⟨x,by simp⟩
    exact ⟨{x},a,a,rfl,rfl,.nil a⟩
  | @cons x y z n hxy _ ih =>
    obtain ⟨V,a,b,ha,hb,hw⟩ := ih
    let W := insert x V
    let inc (i : V) : W := ⟨i.val,Finset.mem_insert_of_mem i.property⟩
    let c : W := ⟨x,Finset.mem_insert_self _ _⟩
    have he : R c.val (inc a).val := by
      change R x a.val
      rw [ha]
      exact hxy
    exact ⟨W,c,inc b,rfl,hb,.cons he (hw.map inc (fun _ _ h => h))⟩

/-- Copy a walk from a specified actual region into one rooted type, with
    both original endpoints fixed. All chord colours, not just the walk's
    consecutive colours, must be available in the rooted type. -/
theorem copy_walk {s : S} {P : X s → Prop} {R : X s → X s → Prop}
    (hJ : FiniteFamily J)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (o : X s)
    (hav : ∀ a b : X s, P a → P b → ∃ c d : X s,
      SameRoot (A := A) g c o ∧ SameRoot (A := A) g d o ∧
        A.colour s s c d = A.colour s s a b)
    (hinv : ∀ a b c d : X s, A.colour s s a b = A.colour s s c d → R a b → R c d)
    {x y : {a : X s // P a}} {n : Nat}
    (hx : SameRoot (A := A) g x.val o) (hy : SameRoot (A := A) g y.val o)
    (hw : Directed (fun a b : {a : X s // P a} => R a.val b.val) x n y) :
    Directed (fun a b : Root (A := A) g o => R a.val b.val) ⟨x.val,hx⟩ n ⟨y.val,hy⟩ := by
  classical
  obtain ⟨V,a,b,ha,hb,hwalk⟩ := finite_walk_support hw
  let f (i : V) : X s := i.val.val
  let idx (i : ULift.{v} Bool) : V := if i.down then b else a
  let pin (i : ULift.{v} Bool) : X s := if i.down then y.val else x.val
  have hpin (i : ULift.{v} Bool) : pin i = f (idx i) := by
    rcases i with ⟨i⟩
    cases i
    · exact congrArg Subtype.val ha.symm
    · exact congrArg Subtype.val hb.symm
  have hroot (i : ULift.{v} Bool) : SameRoot (A := A) g (pin i) o := by
    rcases i with ⟨i⟩
    cases i <;> first | exact hx | exact hy
  obtain ⟨t,ht,hr,hfix⟩ := copy_single_over g hJ hn hh f o
    (fun i j => hav (f i) (f j) i.val.property j.val.property)
    idx pin hroot (fun i j => by rw [hpin i,hpin j])
  let lift (i : V) : Root (A := A) g o := ⟨t i,hr i⟩
  have he (i j : V) (h : R (f i) (f j)) : R (lift i).val (lift j).val :=
    hinv _ _ _ _ (ht i j).symm h
  have w := hwalk.map (R' := fun a b : Root (A := A) g o => R a.val b.val) lift he
  have e₁ : lift a = (⟨x.val,hx⟩ : Root (A := A) g o) := Subtype.ext (hfix ⟨false⟩)
  have e₂ : lift b = (⟨y.val,hy⟩ : Root (A := A) g o) := Subtype.ext (hfix ⟨true⟩)
  rwa [e₁,e₂] at w

end NspFormalization.RootedCopy
