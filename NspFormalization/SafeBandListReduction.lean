import NspFormalization.SafeBandProjectedAge
import NspFormalization.StandardCertificateTime

set_option maxHeartbeats 1500000

namespace NspFormalization.SafeBandListReduction
open AgeExtensionSchedule SafeBandCorrespondence SafeBandProjectedAP SafeBandProjectedAge
open TopSlice OrbitAvoidance CoordinateForest BinaryExtraction
open OrderPlacement OrderPlacement.LocalOrder SafeBandProfiles ExteriorProfiles SafeBandUniform
open Cslib.Complexity

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y T : Type v} {C : Chart A Y} {n : T → Nat}
attribute [local instance] Atlas.order

section Pairs
variable (H : Atlas C T)

/-- The order on each chart is transported without reversing its orientation. -/
def OrderCoherent : Prop :=
  ∀ t q r (a : Relabelling A), C.action.act a q = r →
    ∀ s u (x : X s) (y : X u), (H.chart t q).Domain s x → (H.chart t q).Domain u y →
      ((H.chart t r).value s (a.forward s x) < (H.chart t r).value u (a.forward u y) ↔
        (H.chart t q).value s x < (H.chart t q).value u y)

theorem coherent_order (q₀ : Y) (trans : Hom.Transitive C.action) :
    OrderCoherent (coherentAtlas H q₀ trans) := by
  intro t q r a ha s u x y hx hy
  exact coherent_lt H q₀ trans t q r a ha hx hy

def PairValid (l m : T → Nat) {s u : S} (x : X s) (y : X u) : Prop :=
  ∀ k : T × Y, (H.chart k.1 k.2).Domain s x → (H.chart k.1 k.2).Domain u y →
    l k.1 < m k.1 → (H.chart k.1 k.2).value s x < (H.chart k.1 k.2).value u y

def PairMaximal (l m : T → Nat) {s u : S} (x : X s) (y : X u) : Prop :=
  ∀ k : T × Y, H.HiddenAt k l m x y →
    TwoBlockRepair.BlockPair.Maximal (C := H.chart k.1 k.2)
      (R := exteriorRule (H.chart k.1 k.2) (H.reader k.1 k.2)) (level := ()) (A.colour s u x y)

def PairGood (l m : T → Nat) {s u : S} (x : X s) (y : X u) : Prop :=
  PairValid H l m x y ∧ PairMaximal H l m x y

theorem pair_valid_move (hc : OrderCoherent H) (a : Relabelling A)
    {l m : T → Nat} {s u : S} {x : X s} {y : X u} (hv : PairValid H l m x y) :
    PairValid H l m (a.forward s x) (a.forward u y) := by
  rintro ⟨t,q⟩ hx hy hlt
  let r := C.action.act a⁻¹ q
  have hr : C.action.act a r = q := C.action.act_inv a q
  let M := H.motion t r q a hr
  have hx' := (M.domain s x).mp hx
  have hy' := (M.domain u y).mp hy
  exact (hc t r q a hr s u x y hx' hy').mpr (hv (t,r) hx' hy' hlt)

theorem pair_maximal_move (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (a : Relabelling A) {l m : T → Nat} {s u : S} {x : X s} {y : X u}
    (hm : PairMaximal H l m x y) :
    PairMaximal H l m (a.forward s x) (a.forward u y) := by
  rintro ⟨t,q⟩ hk
  let r := C.action.act a⁻¹ q
  have hr : C.action.act a r = q := C.action.act_inv a q
  have he : H.HiddenAt (t,r) l m x y := hidden_preimage H a hk
  have hs : StrictPalette (H.chart t r) s u (A.colour s u x y) :=
    ⟨x,y,he.1,he.2.1,he.2.2.1,rfl⟩
  rw [a.preserves]
  exact (maximal_between (H.chart t r) (H.chart t q) (H.reader t r) (H.reader t q)
    a (H.motion t r q a hr) hom hs).mp (hm (t,r) he)

/-- Exact fine preimage, including band inequalities and maximality.
    Unrealized fine colours do not enter the preimage. -/
def fineMask {s u : S} (l m : T → Nat) (L : Atlas.ProjectedColour (A := A) s u → Prop)
    (p : A.Colour s u) : Prop :=
  ∃ x : X s, ∃ y : X u, A.colour s u x y = p ∧ PairGood H l m x y ∧ L (H.project l m x y)

theorem fineMask_iff (hc : OrderCoherent H)
    (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    {s u : S} (l m : T → Nat) (L : Atlas.ProjectedColour (A := A) s u → Prop)
    (x : X s) (y : X u) :
    fineMask H l m L (A.colour s u x y) ↔ PairGood H l m x y ∧ L (H.project l m x y) := by
  constructor
  · rintro ⟨z,w,he,⟨hv,hm⟩,hL⟩
    obtain ⟨a,_,ha⟩ := full_edge_transitive hom s u (z,w) (x,y) he
    have hx : a.forward s z = x := congrArg Prod.fst ha
    have hy : a.forward u w = y := congrArg Prod.snd ha
    rw [← hx,← hy]
    exact ⟨⟨pair_valid_move H hc a hv,pair_maximal_move H hom a hm⟩,
      (project_move H a hom l m z w).symm ▸ hL⟩
  · intro h
    exact ⟨x,y,rfl,h.1,h.2⟩

end Pairs

section Finite
variable (P : Scheme S n) (H : Atlas C T)
variable (M : Model.{0,v,0} (copyLanguage P A))

/-- Every ordered pair of displayed variables is tested, even if the input
    lists omit that pair. -/
theorem good_iff {V : Copy P → Type v} (f : Lift (X := X) P V) :
    (Valid P H f ∧ Maximal P H f) ↔ ∀ (c d : Copy P) (x : V c) (y : V d),
      PairGood H (copyLabels P c) (copyLabels P d) (f c x) (f d y) := by
  constructor
  · rintro ⟨hv,hm⟩ ⟨s,b⟩ ⟨u,e⟩ x y
    exact ⟨fun k => hv k ⟨s,⟨b,x⟩⟩ ⟨u,⟨e,y⟩⟩,
      fun k => hm k (⟨s,⟨b,x⟩⟩,⟨u,⟨e,y⟩⟩)⟩
  · intro h
    constructor
    · rintro k ⟨s,⟨b,x⟩⟩ ⟨u,⟨e,y⟩⟩
      exact (h ⟨s,b⟩ ⟨u,e⟩ x y).1 k
    · rintro k ⟨⟨s,⟨b,x⟩⟩,⟨u,⟨e,y⟩⟩⟩
      exact (h ⟨s,b⟩ ⟨u,e⟩ x y).2 k

/-- The finite age is exact; it is not assumed to be triangle-normal. -/
def ExactAge : Prop := ∀ B : Model.{0,v,0} (copyLanguage P A), FiniteFamily B.Point →
  (Nonempty (Emb B M) ↔ ∃ a : Index P H, Nonempty (Iso B (model P H a)))

/-- Any finite assignment, including one with repeated values, has a valid
    maximal real lift with exactly the same projected pair colours. -/
theorem lift_assignment (ha : ExactAge P H M) {V : Copy P → Type v}
    (hV : FiniteFamily V) (g : Assignment V M.Point) :
    ∃ f : Lift (X := X) P V, Valid P H f ∧ Maximal P H f ∧
      ∀ c d x y, H.project (copyLabels P c) (copyLabels P d) (f c x) (f d y) =
        M.colour c d (g c x) (g d y) := by
  let R (c : Copy P) := {y : M.Point c // ∃ x : V c, g c x = y}
  let into (c : Copy P) (x : V c) : R c := ⟨g c x,⟨x,rfl⟩⟩
  have hR : FiniteFamily R := by
    let : Finite (Sigma V) := hV.to_finite
    let : Finite (Sigma R) := Finite.of_surjective (fun i : Sigma V => (⟨i.1,into i.1 i.2⟩ : Sigma R)) (by
      rintro ⟨c,⟨y,⟨x,hx⟩⟩⟩
      exact ⟨⟨c,x⟩,Sigma.ext rfl (heq_of_eq (Subtype.ext hx))⟩)
    exact FiniteFamily.of_finite
  let B := M.induced R (fun _ x => x.val) (fun _ _ _ h => Subtype.ext h)
  obtain ⟨F,⟨e⟩⟩ := (ha B hR).mp ⟨M.inducedEmb R _ _⟩
  let f : Lift (X := X) P V := fun c x => (e.emb.map c (into c x)).val
  have hv := valid_pull P H (read P F.val) f (fun c x => e.emb.map c (into c x)) (fun _ _ => rfl) F.property.1
  have hm := maximal_pull P H (read P F.val) f (fun c x => e.emb.map c (into c x)) (fun _ _ => rfl) F.property.2
  exact ⟨f,hv,hm,fun c d x y => e.emb.preserves c d (into c x) (into d y)⟩

/-- Conversely any actual finite valid maximal lift realizes its projected
    diagram in the limit, with no injectivity restriction on assignments. -/
theorem realize_assignment (ha : ExactAge P H M) {V : Copy P → Type v}
    (hV : FiniteFamily V) (f : Lift (X := X) P V) (hv : Valid P H f) (hm : Maximal P H f) :
    ∃ g : Assignment V M.Point, ∀ c d x y,
      M.colour c d (g c x) (g d y) = H.project (copyLabels P c) (copyLabels P d) (f c x) (f d y) := by
  let F := imageIndex P H f hV hv hm
  obtain ⟨e⟩ := (ha (model P H F) (model_finite P H F)).mpr ⟨F,⟨⟨Emb.id _,fun _ => Function.surjective_id⟩⟩⟩
  exact ⟨fun c x => e.map c (imagePoint P f hV c x),fun c d x y => e.preserves c d _ _⟩

variable (N : FiniteListNetwork M.palette)

def FineSat : Prop := ∃ f : Lift (X := X) P N.Var, Valid P H f ∧ Maximal P H f ∧
  ∀ c ∈ N.constraints, c.allowed (H.project (copyLabels P c.s) (copyLabels P c.t) (f c.s c.left) (f c.t c.right))

theorem sat_iff_fine (ha : ExactAge P H M) : N.Sat ↔ FineSat P H M N := by
  have hV : FiniteFamily N.Var := ⟨N.varEnum,N.covers⟩
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨f,hv,hm,hcol⟩ := lift_assignment P H M ha hV g
    refine ⟨f,hv,hm,fun c hc => ?_⟩
    rw [hcol]
    exact hg c hc
  · rintro ⟨f,hv,hm,hf⟩
    obtain ⟨g,hg⟩ := realize_assignment P H M ha hV f hv hm
    refine ⟨g,fun c hc => ?_⟩
    change c.allowed (M.colour c.s c.t (g c.s c.left) (g c.t c.right))
    rw [hg]
    exact hf c hc

/-- Pull all input lists back and add the band/maximality mask on every
    pair of occurring variables. The variables are only regrouped. -/
def fineConstraint (c : BinaryConstraint M.palette N.Var) : BinaryConstraint A (Grouped P N.Var) where
  s := c.s.1
  t := c.t.1
  left := ⟨c.s.2,c.left⟩
  right := ⟨c.t.2,c.right⟩
  allowed := fineMask H (copyLabels P c.s) (copyLabels P c.t) c.allowed

def pairConstraint (i j : Sigma N.Var) : BinaryConstraint A (Grouped P N.Var) where
  s := i.1.1
  t := j.1.1
  left := ⟨i.1.2,i.2⟩
  right := ⟨j.1.2,j.2⟩
  allowed := fineMask H (copyLabels P i.1) (copyLabels P j.1) (fun _ => True)

def fineNetwork : FiniteListNetwork A where
  Var := Grouped P N.Var
  varEnum := N.varEnum.map (fun i => ⟨i.1.1,⟨i.1.2,i.2⟩⟩)
  covers := by
    rintro ⟨s,⟨b,x⟩⟩
    exact List.mem_map.mpr ⟨⟨⟨s,b⟩,x⟩,N.covers _,rfl⟩
  constraints := N.constraints.map (fineConstraint P H M N) ++
    N.varEnum.flatMap (fun i => N.varEnum.map (pairConstraint P H M N i))

theorem fineNetwork_correct (hc : OrderCoherent H)
    (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I) :
    (fineNetwork P H M N).Sat ↔ FineSat P H M N := by
  constructor
  · rintro ⟨g,hg⟩
    let f : Lift (X := X) P N.Var := fun c x => g c.1 ⟨c.2,x⟩
    have hp : ∀ c d x y, PairGood H (copyLabels P c) (copyLabels P d) (f c x) (f d y) := by
      intro c d x y
      have he := hg (pairConstraint P H M N ⟨c,x⟩ ⟨d,y⟩) (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨⟨c,x⟩,N.covers _,List.mem_map_of_mem (N.covers ⟨d,y⟩)⟩))
      exact ((fineMask_iff H hc hom (copyLabels P c) (copyLabels P d) (fun _ => True) (f c x) (f d y)).mp he).1
    obtain ⟨hv,hm⟩ := (good_iff P H f).mpr hp
    refine ⟨f,hv,hm,fun c h => ?_⟩
    have he := hg (fineConstraint P H M N c) (List.mem_append_left _ (List.mem_map_of_mem h))
    exact ((fineMask_iff H hc hom _ _ _ (f c.s c.left) (f c.t c.right)).mp he).2
  · rintro ⟨f,hv,hm,hf⟩
    let g := groupAssign P f
    have hp := (good_iff P H f).mp ⟨hv,hm⟩
    refine ⟨g,fun c he => ?_⟩
    rcases List.mem_append.mp he with he|he
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
      exact (fineMask_iff H hc hom _ _ _ (f b.s b.left) (f b.t b.right)).mpr
        ⟨hp b.s b.t b.left b.right,hf b hb⟩
    · obtain ⟨i,_,he⟩ := List.mem_flatMap.mp he
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
      exact (fineMask_iff H hc hom (copyLabels P i.1) (copyLabels P j.1) (fun _ => True) (f i.1 i.2) (f j.1 j.2)).mpr
        ⟨hp i.1 j.1 i.2 j.2,trivial⟩

theorem network_correct (hc : OrderCoherent H)
    (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I) (ha : ExactAge P H M) :
    N.Sat ↔ (fineNetwork P H M N).Sat :=
  (sat_iff_fine P H M N ha).trans (fineNetwork_correct P H M N hc hom).symm

end Finite

section NativeCompiler
open Cslib.Logic.PL
variable (P : Scheme S n) (H : Atlas C T)
variable (M : Model.{0,v,0} (copyLanguage P A))

abbrev Input := CSP (StandardNetwork.Rel M.palette) Nat
abbrev Output (A : Palette.{0,v,0} S X) := CSP (StandardNetwork.Rel A) Nat
abbrev Occurrence := Copy P × Nat

/-- The mask on one source relation is a fixed finite table. -/
noncomputable def pullRel : StandardNetwork.Rel M.palette → StandardNetwork.Rel A := by
  classical
  exact fun r => match r with
    | .inl c => .inl c.1
    | .inr ⟨c,d,L⟩ => .inr ⟨c.1,d.1,fun p => decide
        (fineMask H (copyLabels P c) (copyLabels P d) (fun z => L z = true) p)⟩

noncomputable def pullConstraint (c : Constraint (StandardNetwork.Rel M.palette) Nat) :
    Constraint (StandardNetwork.Rel A) Nat :=
  ⟨pullRel P H M c.rel,c.scope⟩

@[simp] theorem pull_arity (r : StandardNetwork.Rel M.palette) :
    StandardNetwork.arity A (pullRel P H M r) = StandardNetwork.arity M.palette r := by
  cases r <;> rfl

/-- On equal numerical names incompatible copied sort requirements must
    reject even when the two original real sorts coincide. -/
noncomputable def pairRel (c d : Copy P) (ok : Bool) : StandardNetwork.Rel A := by
  classical
  exact .inr ⟨c.1,d.1,fun p => ok && decide
    (fineMask H (copyLabels P c) (copyLabels P d) (fun _ => True) p)⟩

variable [DecidableEq S]

noncomputable def pairCheck (i j : Occurrence P) : Constraint (StandardNetwork.Rel A) Nat :=
  ⟨pairRel P H i.1 j.1 (StandardCertificateTime.compatible i j),[i.2,j.2]⟩

/-- The native compiler adds all ordered-pair constraints on occurrences,
    never allocating up to the maximum numerical name. -/
noncomputable def compile (F : Input P M) : Output A :=
  F.map (pullConstraint P H M) ++
    (StandardCertificateTime.tags F).flatMap (fun i => (StandardCertificateTime.tags F).map (pairCheck P H i))

theorem compile_wellFormed (F : Input P M) :
    (compile P H M F).WellFormed (StandardNetwork.arity A) ↔ F.WellFormed (StandardNetwork.arity M.palette) := by
  constructor
  · intro h c hc
    have he := h (pullConstraint P H M c) (List.mem_append_left _ (List.mem_map_of_mem hc))
    simpa [pullConstraint] using he
  · intro h c hc
    rcases List.mem_append.mp hc with he|he
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
      simpa [pullConstraint] using h d hd
    · obtain ⟨i,_,he⟩ := List.mem_flatMap.mp he
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
      rfl

section Semantics
variable (hc : OrderCoherent H) (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)

include hc hom in
/-- The guard checks both the copied sort coherence and the actual
    pair's admissibility. -/
theorem pair_eval (i j : Occurrence P) (f : Nat → Sigma X) :
    (pairCheck P H i j).eval (StandardNetwork.sem A) f = true ↔
      ∃ (x : X i.1.1) (y : X j.1.1),
        f i.2 = ⟨i.1.1,x⟩ ∧ f j.2 = ⟨j.1.1,y⟩ ∧
          StandardCertificateTime.compatible i j = true ∧
          PairGood H (copyLabels P i.1) (copyLabels P j.1) x y := by
  classical
  change StandardNetwork.sem A (.inr ⟨i.1.1,j.1.1,fun p =>
    StandardCertificateTime.compatible i j && decide (fineMask H (copyLabels P i.1) (copyLabels P j.1) (fun _ => True) p)⟩)
    [f i.2,f j.2] = true ↔ _
  rw [StandardNetwork.edge_iff]
  simp only [Bool.and_eq_true,decide_eq_true_eq,fineMask_iff H hc hom,and_true]

theorem pull_guard_eval (c : Copy P) (i : Nat) (f : Nat → Sigma X) :
    (pullConstraint P H M (StandardNetwork.Atom.guard c i).toConstraint).eval (StandardNetwork.sem A) f = true ↔
      (f i).1 = c.1 := by
  exact StandardNetwork.guard_iff A _ _

include hc hom in
theorem pull_edge_eval (c d : Copy P) (L : M.palette.Colour c d → Bool) (i j : Nat)
    (f : Nat → Sigma X) :
    (pullConstraint P H M (StandardNetwork.Atom.edge c d L i j).toConstraint).eval (StandardNetwork.sem A) f = true ↔
      ∃ (x : X c.1) (y : X d.1), f i = ⟨c.1,x⟩ ∧ f j = ⟨d.1,y⟩ ∧
        PairGood H (copyLabels P c) (copyLabels P d) x y ∧
          L (H.project (copyLabels P c) (copyLabels P d) x y) = true := by
  classical
  change StandardNetwork.sem A (.inr ⟨c.1,d.1,fun p => decide
    (fineMask H (copyLabels P c) (copyLabels P d) (fun z => L z = true) p)⟩) [f i,f j] = true ↔ _
  rw [StandardNetwork.edge_iff]
  simp only [decide_eq_true_eq,fineMask_iff H hc hom]

variable (as : List (StandardNetwork.Atom M.palette))

abbrev AtomVar := StandardNetwork.Var as

omit [DecidableEq S] in
theorem tags_atoms : StandardCertificateTime.tags (as.map StandardNetwork.Atom.toConstraint) = StandardNetwork.tags as := by
  simp [StandardCertificateTime.tags,StandardNetwork.tags,List.flatMap_map]

theorem compile_atoms (f : Nat → Sigma X) :
    (compile P H M (as.map StandardNetwork.Atom.toConstraint)).eval (StandardNetwork.sem A) f = true ↔
      (∀ a ∈ as, (pullConstraint P H M a.toConstraint).eval (StandardNetwork.sem A) f = true) ∧
      (∀ i ∈ StandardNetwork.tags as, ∀ j ∈ StandardNetwork.tags as,
        (pairCheck P H i j).eval (StandardNetwork.sem A) f = true) := by
  rw [StandardNetwork.eval_iff,compile,tags_atoms]
  simp only [List.mem_append,List.mem_map,List.mem_flatMap]
  constructor
  · intro h
    constructor
    · intro a ha
      exact h _ (Or.inl ⟨a.toConstraint,⟨a,ha,rfl⟩,rfl⟩)
    · intro i hi j hj
      exact h _ (Or.inr ⟨i,hi,j,hj,rfl⟩)
  · rintro ⟨h₁,h₂⟩ _ (⟨_,⟨a,ha,rfl⟩,rfl⟩|⟨i,hi,j,hj,rfl⟩)
    · exact h₁ a ha
    · exact h₂ i hi j hj

include hc hom in
theorem compiled_coherent (f : Nat → Sigma X)
    (h : ∀ i ∈ StandardNetwork.tags as, ∀ j ∈ StandardNetwork.tags as,
      (pairCheck P H i j).eval (StandardNetwork.sem A) f = true) :
    StandardNetwork.Coherent as := by
  intro c d i hi hj
  obtain ⟨_,_,_,_,hok,_⟩ := (pair_eval P H hc hom (c,i) (d,i) f).mp (h _ hi _ hj)
  simpa [StandardCertificateTime.compatible] using hok

include hc hom in
theorem compiled_sort (f : Nat → Sigma X)
    (h : ∀ i ∈ StandardNetwork.tags as, ∀ j ∈ StandardNetwork.tags as,
      (pairCheck P H i j).eval (StandardNetwork.sem A) f = true) (c : Copy P) (i : Nat)
    (hi : (c,i) ∈ StandardNetwork.tags as) : (f i).1 = c.1 := by
  obtain ⟨_,_,he,_,_,_⟩ := (pair_eval P H hc hom (c,i) (c,i) f).mp (h _ hi _ hi)
  exact congrArg Sigma.fst he

def lifted (f : Nat → Sigma X)
    (h : ∀ c i, (c,i) ∈ StandardNetwork.tags as → (f i).1 = c.1) :
    Lift (X := X) P (StandardNetwork.Var as) :=
  fun c x => h c x.down.val x.down.property ▸ (f x.down.val).2

omit [DecidableEq S] in
theorem lifted_tag (f : Nat → Sigma X)
    (h : ∀ c i, (c,i) ∈ StandardNetwork.tags as → (f i).1 = c.1)
    (c : Copy P) (x : StandardNetwork.Var as c) : f x.down.val = ⟨c.1,lifted P M as f h c x⟩ :=
  StandardNetwork.tag_cast (f x.down.val) c.1 (h c x.down.val x.down.property)

include hc hom in
theorem fine_of_compile (f : Nat → Sigma X)
    (hf : (compile P H M (as.map StandardNetwork.Atom.toConstraint)).eval (StandardNetwork.sem A) f = true) :
    StandardNetwork.Coherent as ∧ FineSat P H M (StandardNetwork.decodeAtoms as) := by
  obtain ⟨h₁,h₂⟩ := (compile_atoms P H M as f).mp hf
  have hco := compiled_coherent P H M hc hom as f h₂
  let hs := compiled_sort P H M hc hom as f h₂
  let g := lifted P M as f hs
  have htag (c : Copy P) (x : StandardNetwork.Var as c) : f x.down.val = ⟨c.1,g c x⟩ := lifted_tag P M as f hs c x
  have hp (c d : Copy P) (x : StandardNetwork.Var as c) (y : StandardNetwork.Var as d) :
      PairGood H (copyLabels P c) (copyLabels P d) (g c x) (g d y) := by
    obtain ⟨a,b,ha,hb,_,hgood⟩ := (pair_eval P H hc hom (c,x.down.val) (d,y.down.val) f).mp
      (h₂ _ x.down.property _ y.down.property)
    have he₁ : a = g c x := eq_of_heq (Sigma.mk.inj (ha.symm.trans (htag c x))).2
    have he₂ : b = g d y := eq_of_heq (Sigma.mk.inj (hb.symm.trans (htag d y))).2
    rwa [he₁,he₂] at hgood
  obtain ⟨hv,hm⟩ := (good_iff P H g).mpr hp
  refine ⟨hco,⟨g,hv,hm,?_⟩⟩
  intro con hmem
  obtain ⟨⟨a,ha⟩,_,he⟩ := List.mem_filterMap.mp hmem
  cases a with
  | guard c i => simp [StandardNetwork.binaryOf] at he
  | edge c d L i j =>
    simp only [StandardNetwork.binaryOf] at he
    have he' := Option.some.inj he
    subst con
    let x := StandardNetwork.varOf as c i (StandardNetwork.mem_tags ha (by simp [StandardNetwork.Atom.tags]))
    let y := StandardNetwork.varOf as d j (StandardNetwork.mem_tags ha (by simp [StandardNetwork.Atom.tags]))
    obtain ⟨a,b,ha',hb',_,hL⟩ := (pull_edge_eval P H M hc hom c d L i j f).mp (h₁ _ ha)
    have he₁ : a = g c x := eq_of_heq (Sigma.mk.inj (ha'.symm.trans (htag c x))).2
    have he₂ : b = g d y := eq_of_heq (Sigma.mk.inj (hb'.symm.trans (htag d y))).2
    exact he₁ ▸ he₂ ▸ hL

variable [Nonempty (Sigma X)]

include hc hom in
/-- A satisfying sorted lift extends to a total native assignment on names. -/
theorem compile_of_fine (hco : StandardNetwork.Coherent as)
    (h : FineSat P H M (StandardNetwork.decodeAtoms as)) :
    (compile P H M (as.map StandardNetwork.Atom.toConstraint)).Satisfiable (StandardNetwork.sem A) := by
  classical
  obtain ⟨g,hv,hm,hg⟩ := h
  let f : Nat → Sigma X := fun k => if h : ∃ x : Sigma (StandardNetwork.Var as), StandardNetwork.nameOf as x = k then
    ⟨(Classical.choose h).1.1,g (Classical.choose h).1 (Classical.choose h).2⟩ else Classical.choice inferInstance
  have hf (x : Sigma (StandardNetwork.Var as)) : f (StandardNetwork.nameOf as x) = ⟨x.1.1,g x.1 x.2⟩ := by
    unfold f
    split
    · rename_i h
      rw [StandardNetwork.nameOf_injective as hco (Classical.choose_spec h)]
    · rename_i h
      exact (h ⟨x,rfl⟩).elim
  have htag (c : Copy P) (k : Nat) (hk : (c,k) ∈ StandardNetwork.tags as) :
      f k = ⟨c.1,g c (StandardNetwork.varOf as c k hk)⟩ := hf ⟨c,StandardNetwork.varOf as c k hk⟩
  have hp := (good_iff P H g).mp ⟨hv,hm⟩
  refine ⟨f,(compile_atoms P H M as f).mpr ⟨?_,?_⟩⟩
  · intro a ha
    cases a with
    | guard c i =>
      exact (pull_guard_eval P H M c i f).mpr
        (congrArg Sigma.fst (htag c i (StandardNetwork.mem_tags ha (by simp [StandardNetwork.Atom.tags]))))
    | edge c d L i j =>
      let x := StandardNetwork.varOf as c i (StandardNetwork.mem_tags ha (by simp [StandardNetwork.Atom.tags]))
      let y := StandardNetwork.varOf as d j (StandardNetwork.mem_tags ha (by simp [StandardNetwork.Atom.tags]))
      refine (pull_edge_eval P H M hc hom c d L i j f).mpr ⟨g c x,g d y,htag c i _,htag d j _,hp c d x y,?_⟩
      exact hg {s:=c,t:=d,left:=x,right:=y,allowed:=fun z => L z = true}
        (List.mem_filterMap.mpr ⟨⟨StandardNetwork.Atom.edge c d L i j,ha⟩,List.mem_attach _ _,rfl⟩)
  · rintro ⟨c,i⟩ hi ⟨d,j⟩ hj
    let x := StandardNetwork.varOf as c i hi
    let y := StandardNetwork.varOf as d j hj
    refine (pair_eval P H hc hom (c,i) (d,j) f).mpr ⟨g c x,g d y,htag c i hi,htag d j hj,?_,hp c d x y⟩
    simp only [StandardCertificateTime.compatible,decide_eq_true_eq]
    intro h
    subst j
    exact hco c d i hi hj

end Semantics

variable [Nonempty (Sigma X)] [Nonempty (Sigma M.Point)]

theorem compile_correct (hc : OrderCoherent H)
    (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I) (ha : ExactAge P H M)
    (F : Input P M) : F ∈ StandardNetwork.problem M.palette ↔ compile P H M F ∈ StandardNetwork.problem A := by
  rw [StandardNetwork.problem,StandardNetwork.problem,ExactCSPSAT.mem_iff,ExactCSPSAT.mem_iff,compile_wellFormed]
  apply and_congr_right
  intro hw
  rw [← StandardNetwork.atoms_roundtrip F hw,StandardNetwork.atoms_correct]
  constructor
  · rintro ⟨hco,hSat⟩
    exact compile_of_fine P H M hc hom _ hco ((sat_iff_fine P H M _ ha).mp hSat)
  · rintro ⟨f,hf⟩
    obtain ⟨hco,hSat⟩ := fine_of_compile P H M hc hom _ f hf
    exact ⟨hco,(sat_iff_fine P H M _ ha).mpr hSat⟩

end NativeCompiler


section Time
open Cslib.Logic.PL Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
variable (P : Scheme S n) (H : Atlas C T)
variable (M : Model.{0,v,0} (copyLanguage P A))
variable [DecidableEq S] [Finite S] [∀ s t, Finite (A.Colour s t)]

local instance copySortFinite : Finite (Copy P) := copy_finite P
local instance copyColourFinite (c d : Copy P) : Finite (M.palette.Colour c d) :=
  projected_finite c.1 d.1

noncomputable abbrev inEnc := StandardCertificateTime.encInC (A := M.palette)
noncomputable abbrev outEnc := StandardCertificateTime.encInC (A := A)
noncomputable abbrev tagEnc := StandardCertificateTime.encTag (A := M.palette)

omit [DecidableEq S] in
theorem pull_time : ComputableInPolyTime (pullConstraint P H M)
    (inEnc P M) (outEnc (A := A)) := by
  unfold pullConstraint
  apply encConstraint_mk_polyTime
  · exact (of_finite (pullRel P H M)).comp (encConstraint_rel_polyTime id')
  · exact encConstraint_scope_polyTime id'

omit [DecidableEq S] in
theorem tagsC_time : ComputableInPolyTime (StandardCertificateTime.tagsC (A := M.palette))
    (inEnc P M) (encList (tagEnc P M)) := by
  let e := StandardCertificateTime.encSlot (A := M.palette)
  unfold StandardCertificateTime.tagsC
  have hslots : ComputableInPolyTime (fun c : Constraint (StandardNetwork.Rel M.palette) Nat => StandardCertificateTime.slots c.rel)
      (inEnc P M) (encList e) := (of_finite StandardCertificateTime.slots).comp (encConstraint_rel_polyTime id')
  apply mapWithInput hslots
  change ComputableInPolyTime
    (fun p : Constraint (StandardNetwork.Rel M.palette) Nat × (Copy P × Bool) =>
      (p.2.1, if p.2.2 then p.1.scope.tail.headD 0 else p.1.scope.headD 0))
    (encProd (inEnc P M) e) (tagEnc P M)
  have h₁ := fst (inEnc P M) e
  have h₂ := snd (inEnc P M) e
  have hn₀ := listHeadDWithInput (encConstraint_scope_polyTime (encRel := StandardNetwork.encRel M.palette) (encV := encNat) id') (const 0)
  have hn₁ := listHeadDWithInput ((listTail encNat).comp (encConstraint_scope_polyTime (encRel := StandardNetwork.encRel M.palette) (encV := encNat) id')) (const 0)
  exact h₂.fst'.prod (ite h₂.snd' (hn₁.comp h₁) (hn₀.comp h₁))

private theorem flatMap_time {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {f : α → List β} (hf : ComputableInPolyTime f ea (encList eb)) :
    ComputableInPolyTime (List.flatMap f) (encList ea) (encList eb) := by
  simpa only [Function.comp_def,List.flatten_eq_flatMap,List.flatMap_map,id_eq] using
    (flatten eb).comp (map hf)

omit [DecidableEq S] in
theorem tags_time : ComputableInPolyTime (StandardCertificateTime.tags (A := M.palette))
    (StandardNetwork.encoding M.palette) (encList (tagEnc P M)) := flatMap_time (tagsC_time P M)

theorem pair_time : ComputableInPolyTime (fun p : Occurrence P × Occurrence P => pairCheck P H p.1 p.2)
    (encProd (tagEnc P M) (tagEnc P M)) (outEnc (A := A)) := by
  have h₁ := fst (tagEnc P M) (tagEnc P M)
  have h₂ := snd (tagEnc P M) (tagEnc P M)
  have hn := decide_eq' h₁.snd' h₂.snd'
  have hs := decide_eq' h₁.fst' h₂.fst'
  have he : (fun p : Occurrence P × Occurrence P => StandardCertificateTime.compatible p.1 p.2) =
      fun p => !(decide (p.1.2 = p.2.2)) || decide (p.1.1 = p.2.1) := by
    funext p
    by_cases h : p.1.2 = p.2.2 <;> simp [StandardCertificateTime.compatible,h]
  have hok : ComputableInPolyTime (fun p : Occurrence P × Occurrence P => StandardCertificateTime.compatible p.1 p.2)
      (encProd (tagEnc P M) (tagEnc P M)) encBool := by
    rw [he]
    exact bool_or.comp ((bool_not.comp hn).prod hs)
  unfold pairCheck
  apply encConstraint_mk_polyTime
  · exact (of_finite (fun p : (Copy P × Copy P) × Bool => pairRel P H p.1.1 p.1.2 p.2)).comp
      ((h₁.fst'.prod h₂.fst').prod hok)
  · exact (cons encNat).comp (h₁.snd'.prod ((cons encNat).comp (h₂.snd'.prod (const []))))

private theorem pairs_time {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {f : α × α → β} (hf : ComputableInPolyTime f (encProd ea ea) eb) :
    ComputableInPolyTime (fun xs : List α => xs.flatMap fun p => xs.map fun q => f (p,q))
      (encList ea) (encList eb) := by
  apply flatMapWithInput id'
  exact mapWith hf (snd (encList ea) ea) (fst (encList ea) ea)

/-- The extra constraints use a quadratic traversal of occurrences and
    all colour masks are constant tables for the fixed finite template. -/
theorem compile_time : ComputableInPolyTime (compile P H M)
    (StandardNetwork.encoding M.palette) (StandardNetwork.encoding A) := by
  unfold compile
  exact listAppend' (map (pull_time P H M))
    ((pairs_time (pair_time P H M)).comp (tags_time P M))

omit [DecidableEq S] [Finite S] [∀ s t, Finite (A.Colour s t)] in
/-- The source limit can be nonempty only if the real template is. -/
theorem real_nonempty (ha : ExactAge P H M) (h : Nonempty (Sigma M.Point)) : Nonempty (Sigma X) := by
  obtain ⟨z⟩ := h
  let V (c : Copy P) := {x : M.Point c // (⟨c,x⟩ : Sigma M.Point) = z}
  let : Subsingleton {x : Sigma M.Point // x = z} := ⟨fun x y => Subtype.ext (x.property.trans y.property.symm)⟩
  let : Finite (Sigma V) := Finite.of_injective
    (fun i : Sigma V => (⟨⟨i.1,i.2.val⟩,i.2.property⟩ : {x : Sigma M.Point // x = z})) (by
      rintro ⟨c,x⟩ ⟨d,y⟩ h
      have he := congrArg Subtype.val h
      obtain ⟨hd,hxy⟩ := Sigma.mk.inj he
      change c = d at hd
      subst d
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (eq_of_heq hxy))))
  obtain ⟨f,_,_,_⟩ := lift_assignment P H M ha (V := V) FiniteFamily.of_finite (fun _ x => x.val)
  exact ⟨⟨z.1.1,f z.1 ⟨z.2,rfl⟩⟩⟩

omit [Finite S] [∀ s t, Finite (A.Colour s t)] in
theorem rejection_exists : ∃ R : Output A, R ∉ StandardNetwork.problem A := by
  classical
  by_cases h : Nonempty (Sigma X)
  · obtain ⟨x⟩ := h
    let R : Output A := [⟨.inl x.1,[]⟩]
    refine ⟨R,fun hr => ?_⟩
    rw [StandardNetwork.problem,ExactCSPSAT.mem_iff] at hr
    have hw := hr.1 ⟨.inl x.1,[]⟩ (by simp [R])
    simp [StandardNetwork.arity] at hw
  · exact ⟨[],by rw [StandardNetwork.empty_problem h]; simp⟩

/-- A fixed finite copied-sort template reduces to the real list problem
    under the native encoding, including the empty total-carrier cases. -/
theorem polyTimeReducible (hc : OrderCoherent H)
    (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I) (ha : ExactAge P H M) :
    PolyTimeReducible (StandardNetwork.encoding M.palette) (StandardNetwork.encoding A)
      (StandardNetwork.problem M.palette) (StandardNetwork.problem A) := by
  classical
  by_cases hM : Nonempty (Sigma M.Point)
  · let : Nonempty (Sigma M.Point) := hM
    let : Nonempty (Sigma X) := real_nonempty P H M ha hM
    exact ⟨compile P H M,compile_time P H M,compile_correct P H M hc hom ha⟩
  · obtain ⟨R,hR⟩ := rejection_exists (A := A)
    refine ⟨fun _ => R,const _,?_⟩
    intro F
    rw [StandardNetwork.empty_problem hM]
    simp [hR]

theorem coherent_reducible (q₀ : Y) (trans : Hom.Transitive C.action)
    (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (ha : ExactAge P (coherentAtlas H q₀ trans) M) :
    PolyTimeReducible (StandardNetwork.encoding M.palette) (StandardNetwork.encoding A)
      (StandardNetwork.problem M.palette) (StandardNetwork.problem A) :=
  polyTimeReducible P _ M (coherent_order H q₀ trans) hom ha

theorem coherent_nonhard (q₀ : Y) (trans : Hom.Transitive C.action)
    (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (ha : ExactAge P (coherentAtlas H q₀ trans) M)
    (hn : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)) :
    ¬ NPHard (StandardNetwork.encoding M.palette) (StandardNetwork.problem M.palette) :=
  fun h => hn (h.trans (coherent_reducible P H M q₀ trans hom ha))

section Native
open ActualCutForest SafeBandGeometry SafeBandCharts SafeNativeRowCompiler
variable [Finite T] [∀ s, Countable (X s)]
variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (normal : ∀ I : S → Type v, TriangleNormal A I)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (positive : ∀ t, 0 < n t)

/-- The actual native projected limit at a canonical parent, including
    the polynomial reduction and the consequent nonhardness. -/
theorem canonical_limit_reducible (c : CutIndex A) (q₀ : c.Point)
    (R : T → SelectedRank (SafeParentChart.chart c.invariant) q₀)
    (hd : DistinctTypes R hom (parentTrans c hom) normal nonhard) :
    let H' := canonicalAtlas hom normal nonhard c q₀ R hd
    let P' := nativeScheme H' positive
    ∃ B : Model.{0,v,0} (copyLanguage P' A),
      Countable (Sigma B.Point) ∧ B.FiniteExtension ∧
      (∀ J : Copy P' → Type v, ExtendsFiniteIsomorphisms B.palette J) ∧
      ExactAge P' H' B ∧
      PolyTimeReducible (StandardNetwork.encoding B.palette) (StandardNetwork.encoding A)
        (StandardNetwork.problem B.palette) (StandardNetwork.problem A) ∧
      ¬ NPHard (StandardNetwork.encoding B.palette) (StandardNetwork.problem B.palette) := by
  dsimp only
  obtain ⟨B,hcount,hext,hhom,ha⟩ := canonical_limit hom normal nonhard positive c q₀ R hd
  have hred := polyTimeReducible _ _ B
    (coherent_order (nativeAtlas R hom (parentTrans c hom) normal nonhard hd) q₀ (parentTrans c hom)) hom ha
  exact ⟨B,hcount,hext,hhom,ha,hred,fun hb => nonhard (hb.trans hred)⟩

/-- The corresponding complete reduction statement at the universal root. -/
theorem root_limit_reducible (q₀ : ULift.{v} Unit)
    (R : T → SelectedRank (rootChart A) q₀)
    (hd : DistinctTypes R hom (root_trans A) normal nonhard) :
    let H' := rootAtlas hom normal nonhard q₀ R hd
    let P' := nativeScheme H' positive
    ∃ B : Model.{0,v,0} (copyLanguage P' A),
      Countable (Sigma B.Point) ∧ B.FiniteExtension ∧
      (∀ J : Copy P' → Type v, ExtendsFiniteIsomorphisms B.palette J) ∧
      ExactAge P' H' B ∧
      PolyTimeReducible (StandardNetwork.encoding B.palette) (StandardNetwork.encoding A)
        (StandardNetwork.problem B.palette) (StandardNetwork.problem A) ∧
      ¬ NPHard (StandardNetwork.encoding B.palette) (StandardNetwork.problem B.palette) := by
  dsimp only
  obtain ⟨B,hcount,hext,hhom,ha⟩ := root_limit hom normal nonhard positive q₀ R hd
  have hred := polyTimeReducible _ _ B
    (coherent_order (nativeAtlas R hom (root_trans A) normal nonhard hd) q₀ (root_trans A)) hom ha
  exact ⟨B,hcount,hext,hhom,ha,hred,fun hb => nonhard (hb.trans hred)⟩

end Native

end Time

end NspFormalization.SafeBandListReduction
