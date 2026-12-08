import NspFormalization.SafeBandDisjointAge

set_option maxHeartbeats 1500000

namespace NspFormalization.SafeBandComparisonLists
open AgeExtensionSchedule Cslib.Complexity Cslib.Logic.PL
universe v


section Compiler
variable {K : Type} {L : Language.{0,0} K}
variable (M N : Model.{0,v,0} L)

abbrev Mask := ∀ c d : K, L.Colour c d → Prop
abbrev Input := CSP (StandardNetwork.Rel M.palette) Nat

def Allowed {V : K → Type v} (R : Mask (L := L)) (f : Assignment V M.Point) : Prop :=
  ∀ c d i j, R c d (M.colour c d (f c i) (f d j))

/-- The mask tests the whole finite display, not just its specified edges.
    Repetitions and isolated variables are included. -/
def ExactRestriction (R : Mask (L := L)) : Prop :=
  ∀ V : K → Type v, FiniteFamily V →
    (∀ g : Assignment V N.Point, ∃ f : Assignment V M.Point,
      Allowed M R f ∧ ∀ c d i j, M.colour c d (f c i) (f d j) = N.colour c d (g c i) (g d j)) ∧
    (∀ f : Assignment V M.Point, Allowed M R f → ∃ g : Assignment V N.Point,
      ∀ c d i j, N.colour c d (g c i) (g d j) = M.colour c d (f c i) (f d j))

abbrev tags (F : Input M) := StandardCertificateTime.tags (A := M.palette) F
abbrev Var (F : Input M) (c : K) := ULift.{v} {i : Nat // (c,i) ∈ tags M F}

def name {F : Input M} (i : Sigma (Var M F)) : Nat := i.2.down.val

theorem var_finite (F : Input M) : FiniteFamily (Var M F) := by
  refine ⟨(tags M F).attach.map (fun p => ⟨p.val.1,⟨⟨p.val.2,p.property⟩⟩⟩),?_⟩
  rintro ⟨c,⟨⟨i,hi⟩⟩⟩
  exact List.mem_map.mpr ⟨⟨(c,i),hi⟩,List.mem_attach _ _,rfl⟩

noncomputable def pairRel (R : Mask (L := L)) (c d : K) : StandardNetwork.Rel M.palette := by
  classical
  exact .inr ⟨c,d,fun p => decide (R c d p)⟩

noncomputable def pairCheck (R : Mask (L := L)) (i j : K × Nat) :
    Constraint (StandardNetwork.Rel M.palette) Nat :=
  ⟨pairRel M R i.1 j.1,[i.2,j.2]⟩

noncomputable def compile (R : Mask (L := L)) (F : Input M) : Input M :=
  F ++ (tags M F).flatMap (fun i => (tags M F).map (pairCheck M R i))

theorem compile_wellFormed (R : Mask (L := L)) (F : Input M) :
    (compile M R F).WellFormed (StandardNetwork.arity M.palette) ↔
      F.WellFormed (StandardNetwork.arity N.palette) := by
  have har : StandardNetwork.arity N.palette = StandardNetwork.arity M.palette := by
    funext c
    cases c <;> rfl
  rw [har]
  constructor
  · intro h c hc
    exact h c (List.mem_append_left _ hc)
  · intro h c hc
    rcases List.mem_append.mp hc with he|he
    · exact h c he
    · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp he
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      rfl

variable [DecidableEq K]

theorem solution_sort (F : Input M) (hw : F.WellFormed (StandardNetwork.arity N.palette))
    (f : Nat → Sigma N.Point) (hf : F.eval (StandardNetwork.sem N.palette) f = true)
    (c : K) (i : Nat) (hi : (c,i) ∈ tags M F) : (f i).1 = c := by
  have ht := StandardCertificateTime.tags_eq (A := N.palette) F hw
  have hi' : (c,i) ∈ StandardNetwork.tags (StandardNetwork.atoms (A := N.palette) F) := by
    rw [← ht]
    have he : StandardCertificateTime.tags (A := N.palette) F = tags M F := by
      unfold tags StandardCertificateTime.tags
      congr 1
      funext con
      rcases con with ⟨r,vs⟩
      cases r <;> rfl
    exact he.symm ▸ hi
  exact StandardNetwork.tag_of_solution (A := N.palette) _ f (by rw [StandardNetwork.atoms_roundtrip (A := N.palette) F hw]; exact hf) c i hi'

def restrictAssignment (F : Input M) (f : Nat → Sigma N.Point)
    (hs : ∀ c i, (c,i) ∈ tags M F → (f i).1 = c) : Assignment (Var M F) N.Point :=
  fun c x => hs c x.down.val x.down.property ▸ (f x.down.val).2

omit [DecidableEq K] in
theorem restrict_tag (F : Input M) (f : Nat → Sigma N.Point)
    (hs : ∀ c i, (c,i) ∈ tags M F → (f i).1 = c) (c : K) (x : Var M F c) :
    f x.down.val = ⟨c,restrictAssignment M N F f hs c x⟩ :=
  StandardNetwork.tag_cast (f x.down.val) c (hs c x.down.val x.down.property)

omit [DecidableEq K] in
theorem name_injective {F : Input M} (f : Nat → Sigma N.Point)
    (hs : ∀ c i, (c,i) ∈ tags M F → (f i).1 = c) : Function.Injective (name M (F := F)) := by
  rintro ⟨c,⟨⟨i,hi⟩⟩⟩ ⟨d,⟨⟨j,hj⟩⟩⟩ he
  change i = j at he
  subst j
  have h := (hs c i hi).symm.trans (hs d i hj)
  subst d
  rfl

variable [Nonempty (Sigma N.Point)]

noncomputable def extendAssignment (F : Input M) (g : Assignment (Var M F) N.Point) : Nat → Sigma N.Point := by
  classical
  exact fun k => if h : ∃ x : Sigma (Var M F), name M x = k then
    ⟨(Classical.choose h).1,g (Classical.choose h).1 (Classical.choose h).2⟩ else Classical.choice inferInstance

omit [DecidableEq K] in
theorem extend_tag (F : Input M) (g : Assignment (Var M F) N.Point)
    (hinj : Function.Injective (name M (F := F))) (c : K) (x : Var M F c) :
    extendAssignment M N F g x.down.val = ⟨c,g c x⟩ := by
  classical
  change extendAssignment M N F g (name M ⟨c,x⟩) = _
  unfold extendAssignment
  split
  · rename_i h
    rw [hinj (Classical.choose_spec h)]
  · rename_i h
    exact (h ⟨⟨c,x⟩,rfl⟩).elim

omit [Nonempty (Sigma N.Point)] in
/-- Exact evaluation is determined by the sorted finite display. -/
theorem eval_transfer (F : Input M) (hw : F.WellFormed (StandardNetwork.arity M.palette))
    (f : Nat → Sigma M.Point) (g : Nat → Sigma N.Point)
    (a : Assignment (Var M F) M.Point) (b : Assignment (Var M F) N.Point)
    (hf : ∀ c (i : Var M F c), f i.down.val = ⟨c,a c i⟩)
    (hg : ∀ c (i : Var M F c), g i.down.val = ⟨c,b c i⟩)
    (he : ∀ c d i j, M.colour c d (a c i) (a d j) = N.colour c d (b c i) (b d j)) :
    F.eval (StandardNetwork.sem M.palette) f = true ↔ F.eval (StandardNetwork.sem N.palette) g = true := by
  have hEval (con : Constraint (StandardNetwork.Rel M.palette) Nat) (hc : con ∈ F) :
      StandardNetwork.sem M.palette con.rel (con.scope.map f) = true ↔
      StandardNetwork.sem N.palette con.rel (con.scope.map g) = true := by
    obtain ⟨at',_,rfl⟩ := StandardNetwork.Atom.parse_of_arity con (hw con hc)
    have ht (p : K × Nat) (hp : p ∈ at'.tags) : p ∈ tags M F :=
      List.mem_flatMap.mpr ⟨at'.toConstraint,hc,by rwa [StandardCertificateTime.tagsC_atom]⟩
    cases at' with
    | guard c i =>
      let x : Var M F c := ⟨⟨i,ht (c,i) (by simp [StandardNetwork.Atom.tags])⟩⟩
      have hx := hf c x
      have hy := hg c x
      change f i = _ at hx
      change g i = _ at hy
      change StandardNetwork.sem M.palette (.inl c) [f i] = true ↔ StandardNetwork.sem N.palette (.inl c) [g i] = true
      simp [hx,hy,StandardNetwork.sem]
    | edge c d R i j =>
      let x : Var M F c := ⟨⟨i,ht (c,i) (by simp [StandardNetwork.Atom.tags])⟩⟩
      let y : Var M F d := ⟨⟨j,ht (d,j) (by simp [StandardNetwork.Atom.tags])⟩⟩
      have hx := hf c x
      have hy := hf d y
      have hx' := hg c x
      have hy' := hg d y
      change f i = _ at hx
      change f j = _ at hy
      change g i = _ at hx'
      change g j = _ at hy'
      change StandardNetwork.sem M.palette (.inr ⟨c,d,R⟩) [f i,f j] = true ↔
        StandardNetwork.sem N.palette (.inr ⟨c,d,R⟩) [g i,g j] = true
      rw [hx,hy,hx',hy']
      simp only [StandardNetwork.sem]
      change R (M.colour c d (a c x) (a d y)) = true ↔ R (N.colour c d (b c x) (b d y)) = true
      rw [he]
  exact ⟨fun h => (StandardNetwork.eval_iff N.palette F g).mpr (fun con hc => (hEval con hc).mp ((StandardNetwork.eval_iff M.palette F f).mp h con hc)),
    fun h => (StandardNetwork.eval_iff M.palette F f).mpr (fun con hc => (hEval con hc).mpr ((StandardNetwork.eval_iff N.palette F g).mp h con hc))⟩

omit [Nonempty (Sigma N.Point)] in
theorem eval_compile (R : Mask (L := L)) (F : Input M) (f : Nat → Sigma M.Point)
    (a : Assignment (Var M F) M.Point) (hf : ∀ c (i : Var M F c), f i.down.val = ⟨c,a c i⟩) :
    (compile M R F).eval (StandardNetwork.sem M.palette) f = true ↔
      F.eval (StandardNetwork.sem M.palette) f = true ∧ Allowed M R a := by
  classical
  have hpair (c d : K) (i : Var M F c) (j : Var M F d) :
      (pairCheck M R (c,i.down.val) (d,j.down.val)).eval (StandardNetwork.sem M.palette) f = true ↔
        R c d (M.colour c d (a c i) (a d j)) := by
    change StandardNetwork.sem M.palette (.inr ⟨c,d,fun p => decide (R c d p)⟩) [f i.down.val,f j.down.val] = true ↔ _
    rw [hf,hf]
    simp [StandardNetwork.sem,Model.palette]
    constructor
    · exact of_decide_eq_true
    · exact decide_eq_true
  rw [StandardNetwork.eval_iff,StandardNetwork.eval_iff]
  constructor
  · intro h
    refine ⟨fun con hc => h con (List.mem_append_left _ hc),?_⟩
    intro c d i j
    exact (hpair c d i j).mp (h _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨(c,i.down.val),i.down.property,List.mem_map.mpr ⟨(d,j.down.val),j.down.property,rfl⟩⟩)))
  · rintro ⟨h,hR⟩ con hc
    rcases List.mem_append.mp hc with he|he
    · exact h con he
    · obtain ⟨⟨c,i⟩,hi,hj⟩ := List.mem_flatMap.mp he
      obtain ⟨⟨d,j⟩,hmem,rfl⟩ := List.mem_map.mp hj
      exact (hpair c d ⟨⟨i,hi⟩⟩ ⟨⟨j,hmem⟩⟩).mpr (hR c d _ _)

variable [Nonempty (Sigma M.Point)]

theorem compile_correct (R : Mask (L := L)) (hr : ExactRestriction M N R) (F : Input M) :
    F ∈ StandardNetwork.problem N.palette ↔ compile M R F ∈ StandardNetwork.problem M.palette := by
  rw [show (F ∈ StandardNetwork.problem N.palette) ↔ F.WellFormed (StandardNetwork.arity N.palette) ∧ F.Satisfiable (StandardNetwork.sem N.palette) from ExactCSPSAT.mem_iff _ _ _,
    show (compile M R F ∈ StandardNetwork.problem M.palette) ↔ (compile M R F).WellFormed (StandardNetwork.arity M.palette) ∧ (compile M R F).Satisfiable (StandardNetwork.sem M.palette) from ExactCSPSAT.mem_iff _ _ _,
    compile_wellFormed M N]
  apply and_congr_right
  intro hw
  have hwM : F.WellFormed (StandardNetwork.arity M.palette) := by
    intro c hc
    rcases c with ⟨r,vs⟩
    cases r <;> exact hw _ hc
  constructor
  · rintro ⟨g,hg⟩
    let hs := solution_sort M N F hw g hg
    let b := restrictAssignment M N F g hs
    obtain ⟨a,ha,he⟩ := (hr _ (var_finite M F)).1 b
    let f := extendAssignment M M F a
    have hf := extend_tag M M F a (name_injective M N g hs)
    exact ⟨f,(eval_compile M R F f a hf).mpr ⟨(eval_transfer M N F hwM f g a b hf (restrict_tag M N F g hs) he).mpr hg,ha⟩⟩
  · rintro ⟨f,hf⟩
    have hf' : F.eval (StandardNetwork.sem M.palette) f = true := by
      apply (StandardNetwork.eval_iff M.palette F f).mpr
      intro con hc
      exact (StandardNetwork.eval_iff M.palette _ f).mp hf con (List.mem_append_left _ hc)
    let hs := solution_sort M M F hwM f hf'
    let a := restrictAssignment M M F f hs
    have ha := ((eval_compile M R F f a (restrict_tag M M F f hs)).mp hf).2
    obtain ⟨b,hb⟩ := (hr _ (var_finite M F)).2 a ha
    let g := extendAssignment M N F b
    have hg := extend_tag M N F b (name_injective M M f hs)
    exact ⟨g,(eval_transfer M N F hwM f g a b (restrict_tag M M F f hs) hg (fun c d i j => (hb c d i j).symm)).mp hf'⟩

end Compiler

local instance modelColourFinite {K : Type} {L : Language.{0,0} K}
    [h : ∀ c d, Finite (L.Colour c d)] (M : Model.{0,v,0} L) (c d : K) :
    Finite (M.palette.Colour c d) := h c d

section Time
open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
variable {K : Type} {L : Language.{0,0} K}
variable (M N : Model.{0,v,0} L)
variable [Finite K] [∀ c d, Finite (L.Colour c d)]

noncomputable abbrev inEnc := StandardCertificateTime.encInC (A := M.palette)
noncomputable abbrev tagEnc := StandardCertificateTime.encTag (A := M.palette)

theorem tagsC_time : ComputableInPolyTime (StandardCertificateTime.tagsC (A := M.palette))
    (inEnc M) (encList (tagEnc M)) := by
  let e := StandardCertificateTime.encSlot (A := M.palette)
  unfold StandardCertificateTime.tagsC
  have hslots : ComputableInPolyTime (fun c : Constraint (StandardNetwork.Rel M.palette) Nat => StandardCertificateTime.slots c.rel)
      (inEnc M) (encList e) := (of_finite StandardCertificateTime.slots).comp (encConstraint_rel_polyTime id')
  apply mapWithInput hslots
  change ComputableInPolyTime
    (fun p : Constraint (StandardNetwork.Rel M.palette) Nat × (K × Bool) =>
      (p.2.1, if p.2.2 then p.1.scope.tail.headD 0 else p.1.scope.headD 0))
    (encProd (inEnc M) e) (tagEnc M)
  have h₁ := fst (inEnc M) e
  have h₂ := snd (inEnc M) e
  have hn₀ := listHeadDWithInput (encConstraint_scope_polyTime (encRel := StandardNetwork.encRel M.palette) (encV := encNat) id') (const 0)
  have hn₁ := listHeadDWithInput ((listTail encNat).comp (encConstraint_scope_polyTime (encRel := StandardNetwork.encRel M.palette) (encV := encNat) id')) (const 0)
  exact h₂.fst'.prod (ite h₂.snd' (hn₁.comp h₁) (hn₀.comp h₁))

private theorem flatMap_time {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {f : α → List β} (hf : ComputableInPolyTime f ea (encList eb)) :
    ComputableInPolyTime (List.flatMap f) (encList ea) (encList eb) := by
  simpa only [Function.comp_def,List.flatten_eq_flatMap,List.flatMap_map,id_eq] using
    (flatten eb).comp (map hf)

theorem tags_time : ComputableInPolyTime (tags M)
    (StandardNetwork.encoding M.palette) (encList (tagEnc M)) := flatMap_time (tagsC_time M)

theorem pair_time (R : Mask (L := L)) : ComputableInPolyTime (fun p : (K × Nat) × (K × Nat) => pairCheck M R p.1 p.2)
    (encProd (tagEnc M) (tagEnc M)) (inEnc M) := by
  have h₁ := fst (tagEnc M) (tagEnc M)
  have h₂ := snd (tagEnc M) (tagEnc M)
  unfold pairCheck
  apply encConstraint_mk_polyTime
  · exact (of_finite (fun p : K × K => pairRel M R p.1 p.2)).comp (h₁.fst'.prod h₂.fst')
  · exact (cons encNat).comp (h₁.snd'.prod ((cons encNat).comp (h₂.snd'.prod (const []))))

private theorem pairs_time {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {f : α × α → β} (hf : ComputableInPolyTime f (encProd ea ea) eb) :
    ComputableInPolyTime (fun xs : List α => xs.flatMap fun p => xs.map fun q => f (p,q))
      (encList ea) (encList eb) := by
  apply flatMapWithInput id'
  exact mapWith hf (snd (encList ea) ea) (fst (encList ea) ea)

/-- The mask is a fixed finite table; only the list of occurrences grows. -/
theorem compile_time (R : Mask (L := L)) : ComputableInPolyTime (compile M R)
    (StandardNetwork.encoding N.palette) (StandardNetwork.encoding M.palette) := by
  change ComputableInPolyTime (compile M R) (StandardNetwork.encoding M.palette) (StandardNetwork.encoding M.palette)
  unfold compile
  exact listAppend' id' ((pairs_time (pair_time M R)).comp (tags_time M))

variable [DecidableEq K]

omit [Finite K] [∀ c d, Finite (L.Colour c d)] [DecidableEq K] in
theorem nonempty_of_restriction (R : Mask (L := L)) (hr : ExactRestriction M N R)
    (hn : Nonempty (Sigma N.Point)) : Nonempty (Sigma M.Point) := by
  obtain ⟨⟨c,x⟩⟩ := hn
  let I := ULift.{v} Unit
  let f : Assignment (SafeBandRecurrence.Single c I) N.Point := SafeBandRecurrence.display (fun _ : I => x)
  obtain ⟨g,_,_⟩ := (hr _ (SafeBandRecurrence.single_finite c I)).1 f
  exact ⟨⟨c,g c (SafeBandRecurrence.slot c (⟨()⟩ : I))⟩⟩

omit [Finite K] [∀ c d, Finite (L.Colour c d)] in
theorem rejection_exists : ∃ F : Input M, F ∉ StandardNetwork.problem M.palette := by
  classical
  by_cases h : Nonempty (Sigma M.Point)
  · obtain ⟨x⟩ := h
    let F : Input M := [⟨.inl x.1,[]⟩]
    refine ⟨F,fun hF => ?_⟩
    rw [StandardNetwork.problem,ExactCSPSAT.mem_iff] at hF
    have hw := hF.1 ⟨.inl x.1,[]⟩ (by simp [F])
    simp [StandardNetwork.arity] at hw
  · exact ⟨[],by rw [StandardNetwork.empty_problem h]; simp⟩

theorem polyTimeReducible (R : Mask (L := L)) (hr : ExactRestriction M N R) :
    PolyTimeReducible (StandardNetwork.encoding N.palette) (StandardNetwork.encoding M.palette)
      (StandardNetwork.problem N.palette) (StandardNetwork.problem M.palette) := by
  classical
  by_cases h : Nonempty (Sigma N.Point)
  · let : Nonempty (Sigma N.Point) := h
    let : Nonempty (Sigma M.Point) := nonempty_of_restriction M N R hr h
    exact ⟨compile M R,compile_time M N R,compile_correct M N R hr⟩
  · obtain ⟨F,hF⟩ := rejection_exists M
    refine ⟨fun _ => F,const _,?_⟩
    intro D
    rw [StandardNetwork.empty_problem h]
    simp [hF]

theorem nonhard (R : Mask (L := L)) (hr : ExactRestriction M N R)
    (h : ¬ NPHard (StandardNetwork.encoding M.palette) (StandardNetwork.problem M.palette)) :
    ¬ NPHard (StandardNetwork.encoding N.palette) (StandardNetwork.problem N.palette) :=
  fun hN => h (hN.trans (polyTimeReducible M N R hr))

end Time

section Comparisons
open SafeBandCorrespondence SafeBandProjectedAP SafeBandProjectedAge SafeBandComparisonAges
open SafeBandDisjointAge SafeBandListReduction TopSlice BinaryExtraction
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y T : Type v} {C : Chart A Y} {n : T → Nat}
variable (P : Scheme S n) (H : Atlas C T) (B : OneBand P H)
variable (M N : Model.{0,v,0} (copyLanguage P A))

/-- The exact one-child restriction is a unary sort selection and a visible
    colour mask. Every pair, including a diagonal, is tested. -/
def visibleMask : Mask (L := copyLanguage P A) := fun c d p =>
  B.active c ∧ B.active d ∧ ∃ q : A.Colour c.1 d.1, p = Sum.inl q

/-- Disjoint parents are detected by the projected colour itself. -/
def disjointMask : Mask (L := copyLanguage P A) := fun c d p =>
  B.active c ∧ B.active d ∧ ∃ (x : X c.1) (y : X d.1),
    H.project (copyLabels P c) (copyLabels P d) x y = p ∧ (SameParent C x y → c = d)

theorem visible_exact (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (haM : ExactAge P H M) (haN : ExactVisibleAge P H B N) :
    ExactRestriction M N (visibleMask P H B) := by
  intro V hV
  constructor
  · intro g
    obtain ⟨z,hs,hv,hz⟩ := comparison_lift P H B N haN hV g
    obtain ⟨hv',hm⟩ := visible_good P H B hom hs z hv
    obtain ⟨f,hf⟩ := realize_assignment P H M haM hV z hv' hm
    refine ⟨f,?_,fun c d i j => (hf c d i j).trans (hz c d i j)⟩
    intro c d i j
    exact ⟨hs c ⟨i⟩,hs d ⟨j⟩,A.colour c.1 d.1 (z c i) (z d j),
      (hf c d i j).trans (H.project_visible (hv c d i j))⟩
  · intro f hf
    obtain ⟨z,_,_,hz⟩ := lift_assignment P H M haM hV f
    have hs : Supported P H B (V := V) := by
      intro c ⟨i⟩
      exact (hf c c i i).1
    have hv : Visible P H z := by
      intro c d i j
      obtain ⟨_,_,p,hp⟩ := hf c d i j
      exact (SafeBandRecurrence.visible_read H ((hz c d i j).trans hp)).1
    obtain ⟨g,hg⟩ := comparison_realize P H B N hom haN hV z hs hv
    exact ⟨g,fun c d i j => (hg c d i j).trans (hz c d i j)⟩

theorem disjoint_exact (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (haM : ExactAge P H M) (haN : ExactDisjointAge P H B N) :
    ExactRestriction M N (disjointMask P H B) := by
  intro V hV
  constructor
  · intro g
    obtain ⟨z,hs,hv,hm,hd,hz⟩ := disjoint_lift P H B N haN hV g
    obtain ⟨f,hf⟩ := realize_assignment P H M haM hV z hv hm
    refine ⟨f,?_,fun c d i j => (hf c d i j).trans (hz c d i j)⟩
    intro c d i j
    exact ⟨hs c ⟨i⟩,hs d ⟨j⟩,z c i,z d j,(hf c d i j).symm,hd c d i j⟩
  · intro f hf
    obtain ⟨z,hv,hm,hz⟩ := lift_assignment P H M haM hV f
    have hs : Supported P H B (V := V) := by
      intro c ⟨i⟩
      exact (hf c c i i).1
    have hd : DisjointParents (C := C) P z := by
      intro c d i j he
      obtain ⟨_,_,x,y,hxy,hp⟩ := hf c d i j
      exact hp ((H.match_parent (full_edge_transitive hom) ((hz c d i j).trans hxy.symm)).mp he)
    obtain ⟨g,hg⟩ := disjoint_realize P H B N haN hV z hs hv hm hd
    exact ⟨g,fun c d i j => (hg c d i j).trans (hz c d i j)⟩

variable [Finite S] [DecidableEq S] [∀ c d, Finite (A.Colour c d)]
local instance copySortFinite : Finite (Copy P) := copy_finite P
local instance copyColourFinite (c d : Copy P) : Finite ((copyLanguage P A).Colour c d) := projected_finite c.1 d.1

theorem visible_reducible (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (haM : ExactAge P H M) (haN : ExactVisibleAge P H B N) :
    PolyTimeReducible (StandardNetwork.encoding N.palette) (StandardNetwork.encoding M.palette)
      (StandardNetwork.problem N.palette) (StandardNetwork.problem M.palette) :=
  polyTimeReducible M N (visibleMask P H B) (visible_exact P H B M N hom haM haN)

theorem disjoint_reducible (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (haM : ExactAge P H M) (haN : ExactDisjointAge P H B N) :
    PolyTimeReducible (StandardNetwork.encoding N.palette) (StandardNetwork.encoding M.palette)
      (StandardNetwork.problem N.palette) (StandardNetwork.problem M.palette) :=
  polyTimeReducible M N (disjointMask P H B) (disjoint_exact P H B M N hom haM haN)

theorem visible_nonhard (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (haM : ExactAge P H M) (haN : ExactVisibleAge P H B N)
    (hM : ¬ NPHard (StandardNetwork.encoding M.palette) (StandardNetwork.problem M.palette)) :
    ¬ NPHard (StandardNetwork.encoding N.palette) (StandardNetwork.problem N.palette) :=
  fun hN => hM (hN.trans (visible_reducible P H B M N hom haM haN))

theorem disjoint_nonhard (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (haM : ExactAge P H M) (haN : ExactDisjointAge P H B N)
    (hM : ¬ NPHard (StandardNetwork.encoding M.palette) (StandardNetwork.problem M.palette)) :
    ¬ NPHard (StandardNetwork.encoding N.palette) (StandardNetwork.problem N.palette) :=
  fun hN => hM (hN.trans (disjoint_reducible P H B M N hom haM haN))

end Comparisons

end NspFormalization.SafeBandComparisonLists
