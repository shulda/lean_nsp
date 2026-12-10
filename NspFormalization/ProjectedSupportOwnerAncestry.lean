import NspFormalization.ProjectedSupportEffectiveOwners

set_option maxHeartbeats 3500000

namespace NspFormalization.ProjectedSupportOwnerAncestry
open AgeExtensionSchedule TopSlice BinaryExtraction ActualCutForest Cslib.Complexity
open HierarchicalProjectionReadout HierarchicalCopiedAge
open ProjectedOwnerReadout ProjectedMixedAlgebraicity CoordinateForest OrbitAvoidance CutGeometry
open ProjectedSupportDescent ProjectedSupportFreshParent ProjectedSupportCutRepresentatives
open ProjectedComparisonBottomRead ProjectedSupportEffectiveOwners
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels)

universe v z
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)

include hom nonhard in
omit [∀ s, Countable (X s)] in
/-- A participating real sort for a proper owner is infinite. -/
theorem participating_infinite (d : CutIndex A) {s : S} (f : SafeParentChart.ParentMap d.invariant s)
    (x : X s) : Infinite (X s) := by
  let : Infinite d.Point := ProjectedComparisonAmalgamation.cut_infinite (hom := hom) (nonhard := nonhard) d
  exact Infinite.of_surjective f (f.surjective (d.transitive (full_edge_transitive hom)) x)

include normal in
/-- Every proper owner map on a nonempty infinite real sort factors through
    the actual selected bottom, not through an independently chosen cut. -/
theorem parent_bottom_factor (d : CutIndex A) {s : S} (hi : Infinite (X s))
    (f : SafeParentChart.ParentMap d.invariant s) (x : X s) :
    ∃ k : CutIndex.Map ((NativeBottomFamily.chooseData s hom nonhard).index hi) d,
      k.comp (TopCuts.toCut (NativeBottomFamily.chooseData s hom nonhard).cut
        (NativeBottomFamily.chooseData s hom nonhard).invariant) = f := by
  let D := NativeBottomFamily.chooseData s hom nonhard
  let b := Quotient.mk D.cut x
  let G := (D.index hi).action.stabilizer b
  have hfin : Finite ((D.index hi).action.Orbit G b) := by
    apply Finite.of_injective (fun _ : (D.index hi).action.Orbit G b => ())
    intro u v _
    have he (z : (D.index hi).action.Orbit G b) : z.val = b := by
      obtain ⟨a,ha,hz⟩ := z.property
      exact hz.symm.trans ha
    exact Subtype.ext ((he u).trans (he v).symm)
  have hf := (HierarchicalBottomAlgebraicity.bottom_orbit_iff D hi G x).mpr hfin
  have hd := HierarchicalBottomAlgebraicity.finite_image f G x hf
  let : Infinite d.Point := ProjectedComparisonAmalgamation.cut_infinite (hom := hom) (nonhard := nonhard) d
  let : Infinite (X d.sort) := Infinite.of_surjective (Quotient.mk d.cut)
    (Quotient.mk_surjective : Function.Surjective (Quotient.mk d.cut))
  obtain ⟨k,hk⟩ := (OwnerFrameAlgebraicity.unary_owner_iff_map normal hom nonhard
    D.cut D.invariant d.cut d.invariant d.floor b (f x)).mp hd
  refine ⟨k,?_⟩
  apply Hom.ext
  intro y
  obtain ⟨a,ha⟩ := sort_transitive (full_edge_transitive hom) s x y
  change a.forward s x = y at ha
  rw [← ha]
  change k ((RootedMaps.cutAction D.cut D.invariant).act a b) = f ((sortAction A s).act a x)
  rw [k.equivariant,f.equivariant,hk]


section Projected
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)

include ha in
/-- Even in a split copied palette, a point carrying an actual proper
    coordinate cannot come from a finite original sort. -/
theorem projected_participating_infinite (d : CutIndex A) (c : Copy P)
    (hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1)) (x : M.Point c) : Infinite (X c.1) := by
  obtain ⟨f,_,_,_⟩ := lift_frame H P M ha [⟨c,x⟩]
  exact participating_infinite (hom := hom) (nonhard := nonhard) d hc.some (f c ⟨x,by simp⟩)

/-- The factor map acts on the actual projected owner values, with the
    same copied representative on both sides. -/
theorem projected_bottom_ancestor (d : CutIndex A) (c : Copy P)
    (hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1)) (x : M.Point c)
    (hi : Infinite (X c.1)) :
    ∃ k : CutIndex.Map ((NativeBottomFamily.chooseData c.1 hom nonhard).index hi) d,
      ownerAncestor H P M ha k (bottomOwner H P M ha c (NativeBottomFamily.chooseData c.1 hom nonhard) hi x) =
        copyOwner H P M ha d c hc x := by
  obtain ⟨f,_,_,_⟩ := lift_frame H P M ha [⟨c,x⟩]
  obtain ⟨k,_⟩ := parent_bottom_factor (hom := hom) (normal := normal) (nonhard := nonhard)
    d hi hc.some (f c ⟨x,by simp⟩)
  exact ⟨k,rfl⟩

/-- An owner determined by a real frame entry is already determined by
    that entry's actual bottom owner, including a nontrivial packet. -/
theorem real_determination_bottom (c : Copy P) (x : M.Point c)
    (d : CutIndex A) (y : Owner H P M ha d)
    (hr : Determines H P M ha (.inl ⟨c,x⟩) (.inr ⟨d,y⟩)) :
    ∃ hi : Infinite (X c.1),
      Determines H P M ha
        (.inr ⟨(NativeBottomFamily.chooseData c.1 hom nonhard).index hi,
          bottomOwner H P M ha c (NativeBottomFamily.chooseData c.1 hom nonhard) hi x⟩)
        (.inr ⟨d,y⟩) := by
  obtain ⟨p,hp,hy⟩ := hr ⟨c,x⟩ rfl
  have hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1) := by
    rw [← show p.val.1 = c from congrArg Sigma.fst hp]
    exact p.property
  have hcy : copyOwner H P M ha d c hc x = y := by
    have he : p = (⟨⟨c,x⟩,hc⟩ : Part H P M d) := Subtype.ext hp
    subst p
    exact hy
  let hi := projected_participating_infinite H P M ha d c hc x
  obtain ⟨k,hk⟩ := projected_bottom_ancestor H P M ha d c hc x hi
  refine ⟨hi,?_⟩
  rw [← hcy,← hk]
  exact ancestor_determines H P M ha k _

/-- Determination is the containment of entire representative fibres. -/
theorem determines_trans {a b d : Entry H P M ha}
    (hab : Determines H P M ha a b) (hbd : Determines H P M ha b d) :
    Determines H P M ha a d := fun z hz => hbd z (hab z hz)

/-- Finite real sorts cannot determine an infinite proper owner. -/
theorem finite_real_no_owner (c : Copy P) (x : M.Point c) (hf : Finite (X c.1))
    (d : CutIndex A) (y : Owner H P M ha d) :
    ¬ Determines H P M ha (.inl ⟨c,x⟩) (.inr ⟨d,y⟩) := by
  intro h
  obtain ⟨hi,_⟩ := real_determination_bottom H P M ha c x d y h
  exact hi.not_finite hf

end Projected


section Generators
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)

/-- Use the retained owner index itself for a coarse slot; take the actual
    bottom only for a real slot. This retains canonical representative fibres. -/
noncomputable def generatorSlot {c : Copy P} (r : Slot H P c) : Slot H P c :=
  match r with
  | .omitted => .omitted
  | .real => bottomSlot H P c
  | .owner d hc => .owner d hc

theorem generator_not_real {c : Copy P} (r : Slot H P c) : generatorSlot H P r ≠ .real := by
  cases r with
  | omitted => simp [generatorSlot]
  | real => exact bottomSlot_not_real H P c
  | owner d hc => simp [generatorSlot]

/-- The selected generator tests exactly the same equality as the effective
    owner cut. A coarse retained slot need not change its representative. -/
theorem generator_agrees {c : Copy P} (r : Slot H P c) (x y : M.Point c) :
    agrees H P M ha (generatorSlot H P r) x y ↔ agrees H P M ha (effective H P r) x y := by
  rw [effective_agrees H P M ha]
  cases r with
  | omitted => simp [generatorSlot,agrees]
  | real =>
    rw [← effective_agrees H P M ha,real_effective H P]
    rfl
  | owner d hc =>
    constructor
    · exact Or.inl
    · rintro (he | hb)
      · exact he
      · have hi := projected_participating_infinite H P M ha d c hc x
        have h : bottomOwner H P M ha c (NativeBottomFamily.chooseData c.1 hom nonhard) hi x =
            bottomOwner H P M ha c (NativeBottomFamily.chooseData c.1 hom nonhard) hi y := by
          unfold bottomSlot at hb
          split at hb
          · exact hb
          · rename_i hn
            exact (hn hi).elim
        obtain ⟨k,hk⟩ := projected_bottom_ancestor H P M ha d c hc x hi
        change copyOwner H P M ha d c hc x = copyOwner H P M ha d c hc y
        exact hk.symm.trans (congrArg (ownerAncestor H P M ha k) h)

/-- Every literal determining entry can be replaced by an actual owner
    generator. A finite real entry disappears only because it cannot
    determine a nontrivial owner. -/
theorem determining_entry_generator {c : Copy P} (r : Slot H P c) (x : M.Point c)
    (a : Entry H P M ha) (ha' : a ∈ entries H P M ha r x)
    (d : CutIndex A) (y : Owner H P M ha d)
    (hd : Determines H P M ha a (.inr ⟨d,y⟩)) :
    ∃ b ∈ entries H P M ha (generatorSlot H P r) x, Determines H P M ha b (.inr ⟨d,y⟩) := by
  cases r with
  | omitted => simp [entries] at ha'
  | owner k hc => exact ⟨a,ha',hd⟩
  | real =>
    have he := List.mem_singleton.mp ha'
    subst a
    obtain ⟨hi,hd'⟩ := real_determination_bottom H P M ha c x d y hd
    refine ⟨.inr ⟨(NativeBottomFamily.chooseData c.1 hom nonhard).index hi,
      bottomOwner H P M ha c (NativeBottomFamily.chooseData c.1 hom nonhard) hi x⟩,?_,hd'⟩
    simp only [generatorSlot]
    unfold bottomSlot
    split
    · simp [entries,bottomOwner]
    · rename_i hn
      exact (hn hi).elim

/-- A generator list has at most one entry, always an owner. -/
theorem generator_entry_owner {c : Copy P} (r : Slot H P c) (x : M.Point c)
    (a : Entry H P M ha) (h : a ∈ entries H P M ha (generatorSlot H P r) x) :
    ∃ d : CutIndex A, ∃ hc : Nonempty (SafeParentChart.ParentMap d.invariant c.1),
      generatorSlot H P r = .owner d hc ∧ a = .inr ⟨d,copyOwner H P M ha d c hc x⟩ := by
  have hn := generator_not_real H P r
  generalize he : generatorSlot H P r = g at h hn ⊢
  cases g with
  | omitted => simp [entries] at h
  | real => exact (hn rfl).elim
  | owner d hc => exact ⟨d,hc,rfl,List.mem_singleton.mp h⟩

end Generators

section Product
open ProjectedSupportProduct SafeBandCorrespondence SiteCyclicDiagram NativeSiteRecurrence
open ProjectedSupportComparisonWitness OrbitalRecurrenceTransfer
universe u
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)
variable {I : Type z} [DecidableEq I] {c e : I → Copy P}
variable (ref : (i : I) → SiteCyclicDiagram.Site M.Point (roles H P (c i) (e i)))
variable (E : Setoid ((i : I) → Sites H P M ref i))
variable (i : I) (r : Reads H P (roles H P (c i) (e i)))

noncomputable def generatorEntries (x : Sites H P M ref i) (j : Bool) : List (Entry H P M ha) :=
  entries H P M ha (generatorSlot H P (r j)) (x.val j)

noncomputable def generatorFrame (x : Sites H P M ref i) : List (Entry H P M ha) :=
  generatorEntries H P M ha ref i r x false ++ generatorEntries H P M ha ref i r x true

omit [DecidableEq I] in
theorem generator_mem_frame (x : Sites H P M ref i) (j : Bool) (a : Entry H P M ha)
    (ha' : a ∈ generatorEntries H P M ha ref i r x j) : a ∈ generatorFrame H P M ha ref i r x := by
  cases j
  · exact List.mem_append_left _ ha'
  · exact List.mem_append_right _ ha'

omit [DecidableEq I] in
theorem generator_unique (x : Sites H P M ref i) (j : Bool) (a b : Entry H P M ha)
    (ha' : a ∈ generatorEntries H P M ha ref i r x j)
    (hb : b ∈ generatorEntries H P M ha ref i r x j) : a = b := by
  unfold generatorEntries at ha' hb
  generalize he : generatorSlot H P (r j) = s at ha' hb
  cases s with
  | omitted => simp [entries] at ha'
  | real => exact (List.mem_singleton.mp ha').trans (List.mem_singleton.mp hb).symm
  | owner d hd => exact (List.mem_singleton.mp ha').trans (List.mem_singleton.mp hb).symm

variable (hroot : Finite H.RootType) (hproper : ∀ p, Finite (H.ProperType p))
variable (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)
variable (hE : ∀ g x y, E.r x y → E.r (piAct (siteAct H P M ref) g x) (piAct (siteAct H P M ref) g y))
variable (hsat : ∀ b x y, same H P M ha r x.val y.val → (slice E i b).r x y)
variable (ht : EffectiveTerminal H P M ha ref E i r)

include hroot hproper homM hE hsat ht in
/-- The actual terminal slice forces determination by another genuine owner
    generator, never merely by a real representative. -/
theorem generator_determined (x y : (l : I) → Sites H P M ref l) (hxy : E.r x y)
    (j k : Bool) (hjk : j ≠ k) (t : Entry H P M ha)
    (ht' : t ∈ generatorEntries H P M ha ref i r (y i) j) :
    ∃ b ∈ generatorFrame H P M ha ref i r (x i) ++ generatorEntries H P M ha ref i r (y i) k,
      Determines H P M ha b t := by
  obtain ⟨d,hc,hgen,rfl⟩ := generator_entry_owner H P M ha (r j) ((y i).val j) t ht'
  let L := siteFrame H P M ha ref i r (x i) ++ entries H P M ha (r k) ((y i).val k)
  let w := copyOwner H P M ha d _ hc ((y i).val j)
  have fixed (g : Relabelling M.palette) (hg : (fixMixed H P M ha L).mem g) :
      (ownerAction H P M ha d).act g w = w := by
    have h := effective_fixed H P M ha ref E i r hE hsat ht x y hxy j k hjk g hg
    have h' := (generator_agrees H P M ha (r j) _ _).mpr h
    rw [hgen] at h'
    exact h'
  have fin : Finite ((ownerAction H P M ha d).Orbit (fixMixed H P M ha L) w) := by
    apply Finite.of_injective (fun _ : (ownerAction H P M ha d).Orbit (fixMixed H P M ha L) w => ())
    intro a b _
    have he (z : (ownerAction H P M ha d).Orbit (fixMixed H P M ha L) w) : z.val = w := by
      obtain ⟨g,hg,hz⟩ := z.property
      exact hz.symm.trans (fixed g hg)
    exact Subtype.ext ((he a).trans (he b).symm)
  obtain ⟨a,ha',hr⟩ := (mixed_frame_iff H P M ha hroot hproper homM d
    (ProjectedComparisonAmalgamation.cut_infinite (hom := hom) (nonhard := nonhard) d) L w).mp fin
  rcases List.mem_append.mp ha' with hx | hy
  · rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨b,hb,hb'⟩ := determining_entry_generator H P M ha (r false) ((x i).val false) a hx d w hr
      exact ⟨b,List.mem_append_left _ (generator_mem_frame H P M ha ref i r (x i) false b hb),hb'⟩
    · obtain ⟨b,hb,hb'⟩ := determining_entry_generator H P M ha (r true) ((x i).val true) a hx d w hr
      exact ⟨b,List.mem_append_left _ (generator_mem_frame H P M ha ref i r (x i) true b hb),hb'⟩
  · obtain ⟨b,hb,hb'⟩ := determining_entry_generator H P M ha (r k) ((y i).val k) a hy d w hr
    exact ⟨b,List.mem_append_right _ hb,hb'⟩

/-- Ancestor closure is the union of the actual representative-fibre
    containments of the individual generators. -/
def Covered (L : List (Entry H P M ha)) (t : Entry H P M ha) : Prop :=
  ∃ b ∈ L, Determines H P M ha b t

theorem covered_trans (L : List (Entry H P M ha)) {a b : Entry H P M ha}
    (h : Covered H P M ha L a) (hab : Determines H P M ha a b) : Covered H P M ha L b := by
  obtain ⟨g,hg,hga⟩ := h
  exact ⟨g,hg,determines_trans H P M ha hga hab⟩

include hroot hproper homM hE hsat ht in
/-- Failure of ancestry from the other site is necessarily a mutually
    determining pair of the two remaining generators. -/
theorem uncovered_mutual (x y : (l : I) → Sites H P M ref l) (hxy : E.r x y)
    (j k : Bool) (hjk : j ≠ k) (t : Entry H P M ha)
    (hm : t ∈ generatorEntries H P M ha ref i r (y i) j)
    (hn : ¬ Covered H P M ha (generatorFrame H P M ha ref i r (x i)) t) :
    ∃ b ∈ generatorEntries H P M ha ref i r (y i) k,
      Determines H P M ha t b ∧ Determines H P M ha b t ∧
        ¬ Covered H P M ha (generatorFrame H P M ha ref i r (x i)) b := by
  obtain ⟨b,hb,hbt⟩ := generator_determined H P M ha ref E i r hroot hproper homM hE hsat ht x y hxy j k hjk t hm
  rcases List.mem_append.mp hb with hx | hy
  · exact (hn ⟨b,hx,hbt⟩).elim
  have hnb : ¬ Covered H P M ha (generatorFrame H P M ha ref i r (x i)) b :=
    fun h => hn (covered_trans H P M ha _ h hbt)
  obtain ⟨a,ha',hab⟩ := generator_determined H P M ha ref E i r hroot hproper homM hE hsat ht x y hxy k j hjk.symm b hy
  rcases List.mem_append.mp ha' with hx | hy'
  · exact (hnb ⟨a,hx,hab⟩).elim
  have he := generator_unique H P M ha ref i r (y i) j a t hy' hm
  subst a
  exact ⟨b,hy,hab,hbt,hnb⟩

include hroot hproper homM hE hsat ht in
/-- In the absence of an uncovered mutual pair, the entire ancestor closure
    of the second site is contained in that of the first. -/
theorem closure_of_no_mutual (x y : (l : I) → Sites H P M ref l) (hxy : E.r x y)
    (hn : ∀ a ∈ generatorEntries H P M ha ref i r (y i) false,
      ∀ b ∈ generatorEntries H P M ha ref i r (y i) true,
      ¬ (Determines H P M ha a b ∧ Determines H P M ha b a ∧
        ¬ Covered H P M ha (generatorFrame H P M ha ref i r (x i)) a ∧
        ¬ Covered H P M ha (generatorFrame H P M ha ref i r (x i)) b)) :
    ∀ t, Covered H P M ha (generatorFrame H P M ha ref i r (y i)) t →
      Covered H P M ha (generatorFrame H P M ha ref i r (x i)) t := by
  intro t ht'
  obtain ⟨a,ha',hat⟩ := ht'
  apply covered_trans H P M ha _ _ hat
  by_contra hna
  rcases List.mem_append.mp ha' with hf | ht''
  · obtain ⟨b,hb,hab,hba,hnb⟩ := uncovered_mutual H P M ha ref E i r hroot hproper homM hE hsat ht x y hxy false true (by decide) a hf hna
    exact hn a hf b hb ⟨hab,hba,hna,hnb⟩
  · obtain ⟨b,hb,hab,hba,hnb⟩ := uncovered_mutual H P M ha ref E i r hroot hproper homM hE hsat ht x y hxy true false (by decide) a ht'' hna
    exact hn b hb a ht'' ⟨hba,hab,hnb,hna⟩

include homM in
omit [DecidableEq I] in
/-- If a literal owner slot is determined by the opposite generator on
    one site, it is literally determined by that opposite read on every
    site of the actual orbit. No corresponding claim for real phases. -/
theorem owner_alias_agrees (x : Sites H P M ref i) (j k : Bool)
    (d : CutIndex A) (hc : Nonempty (SafeParentChart.ParentMap d.invariant (roles H P (c i) (e i) j).1))
    (hj : r j = .owner d hc) (a : Entry H P M ha)
    (ha' : a ∈ generatorEntries H P M ha ref i r x k)
    (hd : Determines H P M ha a (.inr ⟨d,copyOwner H P M ha d _ hc (x.val j)⟩))
    (u v : Sites H P M ref i) (hk : agrees H P M ha (r k) (u.val k) (v.val k)) :
    agrees H P M ha (r j) (u.val j) (v.val j) := by
  obtain ⟨b,hb,hgen,rfl⟩ := generator_entry_owner H P M ha (r k) (x.val k) a ha'
  obtain ⟨f,hf⟩ := determines_ancestor H P M ha homM hd
  have read (z : Sites H P M ref i) :
      ownerAncestor H P M ha f (copyOwner H P M ha b _ hb (z.val k)) =
        copyOwner H P M ha d _ hc (z.val j) := by
    obtain ⟨g,hg⟩ := (pair_data homM (ref i)).transitive x z
    have h₁ : g.forward _ (x.val k) = z.val k := congrArg (fun q : Sites H P M ref i => q.val k) hg
    have h₂ : g.forward _ (x.val j) = z.val j := congrArg (fun q : Sites H P M ref i => q.val j) hg
    rw [← h₁,← h₂]
    change ownerAncestor H P M ha f (copyOwner H P M ha b _ hb ((sortAction M.palette _).act g (x.val k))) =
      copyOwner H P M ha d _ hc ((sortAction M.palette _).act g (x.val j))
    rw [(copyOwner H P M ha b _ hb).equivariant,(copyOwner H P M ha d _ hc).equivariant,
      (ownerAncestor H P M ha f).equivariant,hf]
  have he := (generator_agrees H P M ha (r k) _ _).mpr (literal_effective H P M ha (r k) _ _ hk)
  rw [hgen] at he
  change copyOwner H P M ha b _ hb (u.val k) = copyOwner H P M ha b _ hb (v.val k) at he
  rw [hj]
  exact (read u).symm.trans ((congrArg (ownerAncestor H P M ha f) he).trans (read v))

include homM in
omit [DecidableEq I] in
/-- Omission of such a literally determined owner preserves the entire
    two-slot readout kernel, including every retained real phase. -/
theorem owner_alias_omit (x : Sites H P M ref i) (j k : Bool) (hne : j ≠ k)
    (d : CutIndex A) (hc : Nonempty (SafeParentChart.ParentMap d.invariant (roles H P (c i) (e i) j).1))
    (hj : r j = .owner d hc) (a : Entry H P M ha)
    (ha' : a ∈ generatorEntries H P M ha ref i r x k)
    (hd : Determines H P M ha a (.inr ⟨d,copyOwner H P M ha d _ hc (x.val j)⟩))
    (u v : Sites H P M ref i) :
    same H P M ha (Function.update r j .omitted) u.val v.val ↔ same H P M ha r u.val v.val := by
  constructor
  · intro h l
    by_cases hl : l = j
    · subst l
      exact owner_alias_agrees H P M ha ref i r homM x j k d hc hj a ha' hd u v
        (by simpa only [Function.update_of_ne hne.symm] using h k)
    · simpa only [Function.update_of_ne hl] using h l
  · intro h l
    by_cases hl : l = j
    · subst l
      simp [agrees]
    · simpa only [Function.update_of_ne hl] using h l

end Product


section Kind
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)
variable (homM : ∀ J : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette J)

include homM in
/-- Mutual determination of two genuine owner values identifies their
    original coordinate kinds, rather than only their copied-sort labels. -/
theorem mutual_owner_kind (d e : CutIndex A) (b : Owner H P M ha d) (y : Owner H P M ha e)
    (h : Determines H P M ha (.inr ⟨d,b⟩) (.inr ⟨e,y⟩))
    (h' : Determines H P M ha (.inr ⟨e,y⟩) (.inr ⟨d,b⟩)) :
    d.kind = e.kind := by
  obtain ⟨k,_⟩ := determines_ancestor H P M ha homM h
  obtain ⟨l,_⟩ := determines_ancestor H P M ha homM h'
  exact (CutIndex.kind_eq_iff d e).mpr ⟨⟨k⟩,⟨l⟩⟩

end Kind

section Full
open ProjectedSupportProduct SafeBandCorrespondence SiteCyclicDiagram NativeSiteRecurrence
open ProjectedComparisonMasks ProjectedSupportComparisonWitness OrbitalRecurrenceTransfer HierarchicalRankCoverage
variable {n' : (allHierarchy hom normal nonhard).Rank → Nat} (P' : Scheme S n')
variable (M' : Model.{0,v,0} (copyLanguage P' A))
variable (ha' : ExactAge (allHierarchy hom normal nonhard) P' M')
variable {I : Type z} [DecidableEq I] {c e : I → Copy P'}
variable (ref' : (i : I) → SiteCyclicDiagram.Site M'.Point (roles (allHierarchy hom normal nonhard) P' (c i) (e i)))
variable (E' : Setoid ((i : I) → Sites (allHierarchy hom normal nonhard) P' M' ref' i))
local notation "H'" => allHierarchy hom normal nonhard

/-- Actual full-hierarchy terminal reads yield ancestor-closure inclusion,
    or an uncovered mutually determining pair of genuine owner generators.
    No general assertion about the remaining common-owner slice is used. -/
theorem full_generator_readouts
    (homM : ∀ J : Copy P' → Type v, ExtendsFiniteIsomorphisms M'.palette J)
    (hE : ∀ g x y, E'.r x y → E'.r (piAct (siteAct H' P' M' ref') g x) (piAct (siteAct H' P' M' ref') g y))
    (i : I) (p : ProjectedComparisonMasks.Site H' P' (c i) (e i))
    (hp : SiteCyclicDiagram.Read M'.palette (ref' i) (ref' i) false true = p.label) (hne : c i ≠ e i) :
    ∃ r : Reads H' P' (roles H' P' (c i) (e i)),
      (∀ b x y, same H' P' M' ha' r x.val y.val → (slice E' i b).r x y) ∧
      (∀ x y, E'.r x y →
        (∀ t, Covered H' P' M' ha' (generatorFrame H' P' M' ha' ref' i r (y i)) t →
          Covered H' P' M' ha' (generatorFrame H' P' M' ha' ref' i r (x i)) t) ∨
        (∃ a ∈ generatorEntries H' P' M' ha' ref' i r (y i) false,
          ∃ b ∈ generatorEntries H' P' M' ha' ref' i r (y i) true,
          Determines H' P' M' ha' a b ∧ Determines H' P' M' ha' b a ∧
          ¬ Covered H' P' M' ha' (generatorFrame H' P' M' ha' ref' i r (x i)) a ∧
          ¬ Covered H' P' M' ha' (generatorFrame H' P' M' ha' ref' i r (x i)) b)) := by
  classical
  obtain ⟨N,haN,_,r,_,hs,ht⟩ := ProjectedSupportOwnerTerminal.full_terminal_readouts P' M' ha' ref' E' homM hE i p hp hne
  refine ⟨r,hs,?_⟩
  intro x y he
  let L := generatorFrame H' P' M' ha' ref' i r (x i)
  by_cases h : ∃ a ∈ generatorEntries H' P' M' ha' ref' i r (y i) false,
      ∃ b ∈ generatorEntries H' P' M' ha' ref' i r (y i) true,
      Determines H' P' M' ha' a b ∧ Determines H' P' M' ha' b a ∧
      ¬ Covered H' P' M' ha' L a ∧ ¬ Covered H' P' M' ha' L b
  · exact Or.inr h
  · left
    apply closure_of_no_mutual H' P' M' ha' ref' E' i r (all_root_finite hom normal nonhard)
      (all_proper_finite hom normal nonhard) homM hE hs
      (terminal_effective H' P' M' ha' ref' E' i r p N haN ht) x y he
    intro a ha b hb hab
    exact h ⟨a,ha,b,hb,hab⟩

end Full

end NspFormalization.ProjectedSupportOwnerAncestry
