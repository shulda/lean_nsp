import NspFormalization.CoordinateForest
import NspFormalization.ModuleFactors

namespace NspFormalization.TopSlice

open OrbitAvoidance CoordinateForest CutGeometry BinaryExtraction
universe u v w y
variable {S : Type u} {X : S → Type v} {A : Palette S X} {Y : Type y}

/-- A common coordinate on selected sorts. Unselected sorts have no value. -/
structure Chart (A : Palette S X) (Y : Type y) where
  action : Action (Relabelling A) Y
  value : ∀ s, X s → Option Y
  equivariant : ∀ a s x, value s (a.forward s x) = (value s x).map (action.act a)

namespace Chart
variable (C : Chart A Y)

abbrev Point (q : Y) (s : S) := {x : X s // C.value s x = some q}

def palette (q : Y) : Palette S (C.Point q) where
  Colour := A.Colour
  colour s t x z := A.colour s t x.val z.val
  identity := A.identity
  identity_iff s x z := (A.identity_iff s x.val z.val).trans ⟨Subtype.ext,congrArg Subtype.val⟩
  converse := A.converse
  colour_converse s t x z := A.colour_converse s t x.val z.val

instance finiteColour (q : Y) (s t : S) [Finite (A.Colour s t)] : Finite ((C.palette q).Colour s t) :=
  inferInstanceAs (Finite (A.Colour s t))

theorem forward_value (a : Relabelling A) {q : Y} {s : S} {x : X s}
    (hx : C.value s x = some q) : C.value s (a.forward s x) = some (C.action.act a q) := by
  rw [C.equivariant,hx]; rfl

theorem backward_value (a : Relabelling A) {q : Y} {s : S} {x : X s}
    (hx : C.value s x = some q) : C.value s (a.backward s x) = some (C.action.act a⁻¹ q) := by
  change C.value s ((a⁻¹).forward s x) = _
  exact C.forward_value a⁻¹ hx

/-- Actual automorphisms transport whole mixed fibres, not just individual sorts. -/
def move (a : Relabelling A) (q : Y) (s : S) : C.Point q s ≃ C.Point (C.action.act a q) s where
  toFun x := ⟨a.forward s x.val,C.forward_value a x.property⟩
  invFun x := ⟨a.backward s x.val,by rw [C.backward_value a x.property,C.action.inv_act]⟩
  left_inv x := Subtype.ext (a.backward_forward s x.val)
  right_inv x := Subtype.ext (a.forward_backward s x.val)

theorem move_preserves (a : Relabelling A) (q : Y) (s t : S) (x : C.Point q s) (z : C.Point q t) :
    (C.palette (C.action.act a q)).colour s t (C.move a q s x) (C.move a q t z) =
      (C.palette q).colour s t x z := a.preserves s t x.val z.val

/-- An automorphism fixing the common value restricts to an automorphism of the fibre. -/
def restrict (a : Relabelling A) {q : Y} (h : C.action.act a q = q) : Relabelling (C.palette q) where
  forward s x := ⟨a.forward s x.val,by rw [C.forward_value a x.property,h]⟩
  backward s x := ⟨a.backward s x.val,by
    rw [C.backward_value a x.property]
    exact congrArg some ((C.action.stabilizer q).inv_mem h)⟩
  backward_forward s x := Subtype.ext (a.backward_forward s x.val)
  forward_backward s x := Subtype.ext (a.forward_backward s x.val)
  preserves s t x z := a.preserves s t x.val z.val

/-- If a pair has a colour seen inside the fibre, its actual points share
    some common value, by ambient homogeneity. -/
theorem pair_same_value (hh : (full A).EdgeTransitive) {q : Y} {s t : S}
    (x : C.Point q s) (z : C.Point q t) (b : X s) (d : X t)
    (he : A.colour s t x.val z.val = A.colour s t b d) :
    ∃ r : Y, C.value s b = some r ∧ C.value t d = some r := by
  obtain ⟨a,_,ha⟩ := hh s t (x.val,z.val) (b,d) he
  have h₁ : a.forward s x.val = b := congrArg Prod.fst ha
  have h₂ : a.forward t z.val = d := congrArg Prod.snd ha
  exact ⟨C.action.act a q,h₁ ▸ C.forward_value a x.property,h₂ ▸ C.forward_value a z.property⟩

/-- The selected mixed real fibre inherits triangle normality.
    Empty index families and inactive sorts require no nonemptiness assumption. -/
theorem triangleNormal (ht : Hom.Transitive C.action)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : (full A).EdgeTransitive) (q : Y) (I : S → Type v) : TriangleNormal (C.palette q) I := by
  classical
  intro d hI hd hs
  have hd' : Admissible A d := ⟨hd.diagonal,hd.converse,by
    intro s t r i j k
    obtain ⟨a,b,c,h₁,h₂,h₃⟩ := hd.triangles s t r i j k
    exact ⟨a.val,b.val,c.val,h₁,h₂,h₃⟩⟩
  obtain ⟨f,hf⟩ := hn I d hI hd' hs
  by_cases h : Nonempty (Sigma I)
  · obtain ⟨s,i⟩ := h.some
    obtain ⟨a,b,_,hab,_,_⟩ := hd.triangles s s s i i i
    obtain ⟨r,hr,_⟩ := C.pair_same_value hh a b (f s i) (f s i) (hab.trans (hf s s i i).symm)
    have hcommon : ∀ t j, C.value t (f t j) = some r := by
      intro t j
      obtain ⟨x,z,_,hx,_,_⟩ := hd.triangles s t t i j j
      obtain ⟨r',hr',hz⟩ := C.pair_same_value hh x z (f s i) (f t j) (hx.trans (hf s t i j).symm)
      exact hz.trans (hr'.symm.trans hr)
    obtain ⟨g,hg⟩ := ht r q
    refine ⟨fun t j => ⟨g.forward t (f t j),by rw [C.forward_value g (hcommon t j),hg]⟩,?_⟩
    intro t k j l
    exact (g.preserves t k (f t j) (f k l)).trans (hf t k j l)
  · refine ⟨fun s i => (h ⟨⟨s,i⟩⟩).elim,?_⟩
    intro s t i j
    exact (h ⟨⟨s,i⟩⟩).elim

/-- The fibre's finite partial isomorphisms extend to actual automorphisms
    of the fibre; the extending ambient map fixes the common value. -/
theorem homogeneous (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (q : Y) (I : S → Type v) : ExtendsFiniteIsomorphisms (C.palette q) I := by
  classical
  intro hI f g hf hg he
  by_cases h : Nonempty (Sigma I)
  · obtain ⟨s,i⟩ := h.some
    obtain ⟨a,ha⟩ := hh I hI (fun t j => (f t j).val) (fun t j => (g t j).val)
      (fun t x z h => hf t x z (Subtype.ext h)) (fun t x z h => hg t x z (Subtype.ext h)) he
    have hv := C.forward_value a (f s i).property
    rw [ha s i,(g s i).property] at hv
    have hq : C.action.act a q = q := (Option.some.inj hv).symm
    exact ⟨C.restrict a hq,fun t j => Subtype.ext (ha t j)⟩
  · refine ⟨⟨fun _ x => x,fun _ x => x,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩,?_⟩
    intro s i
    exact (h ⟨⟨s,i⟩⟩).elim

/-- Equality of coordinate values (including the absent value) is invariant
    under the original fine colours. -/
def optionAction : Action (Relabelling A) (Option Y) where
  act a x := x.map (C.action.act a)
  one_act := by intro x; cases x with
    | none => rfl
    | some q => exact congrArg some (C.action.one_act q)
  mul_act := by intro a b x; cases x with
    | none => rfl
    | some q => exact congrArg some (C.action.mul_act a b q)

def valueHom (s : S) : Hom (sortAction A s) C.optionAction :=
  ⟨C.value s, fun a x => C.equivariant a s x⟩

abbrev kernel (s : S) : Setoid (X s) := Hom.kernel (C.valueHom s)

theorem kernel_invariant (hh : (full A).EdgeTransitive) (s : S) :
    ColourInvariant (A.colour s s) (C.kernel s) := real_kernel_invariant _ _ hh

/-- A nonempty selected fibre is a class of the original invariant kernel. -/
def classEquiv {q : Y} {s : S} (o : C.Point q s) : C.Point q s ≃ CutClass (C.kernel s) o.val where
  toFun x := ⟨x.val,o.property.trans x.property.symm⟩
  invFun x := ⟨x.val,x.property.symm.trans o.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Invariant cuts of a fibre extend to original cuts refining the coordinate
    kernel; restriction back to this fibre recovers the original relation. -/
noncomputable def liftCut (hh : (full A).EdgeTransitive) {q : Y} {s : S}
    (o : C.Point q s) (F : ModuleFactors.Factor.Cuts ((C.palette q).colour s s)) : ModuleFactors.Factor.Cuts (A.colour s s) := by
  let e := C.classEquiv o
  let G : Setoid (CutClass (C.kernel s) o.val) :=
    ⟨fun x z => F.val.r (e.symm x) (e.symm z),
      ⟨fun _ => F.val.iseqv.refl _,fun h => F.val.iseqv.symm h,fun h k => F.val.iseqv.trans h k⟩⟩
  have hG : ColourInvariant (fun x z : CutClass (C.kernel s) o.val => A.colour s s x.val z.val) G := by
    intro a b c d h
    exact F.property (e.symm a) (e.symm b) (e.symm c) (e.symm d) h
  have ha : PointAlign (A.colour s s) := by
    intro x z
    obtain ⟨a,ha⟩ := sort_transitive hh s x z
    exact ⟨⟨a.forward s,a.backward s,a.backward_forward s,a.forward_backward s⟩,ha,a.preserves s s⟩
  exact ⟨liftSetoid ha (C.kernel_invariant hh s) o.val G hG,
    lift_invariant ha (C.kernel_invariant hh s) o.val G hG⟩

theorem liftCut_refines (hh : (full A).EdgeTransitive) {q : Y} {s : S}
    (o : C.Point q s) (F : ModuleFactors.Factor.Cuts ((C.palette q).colour s s)) :
    Refines (C.liftCut hh o F).val (C.kernel s) := fun _ _ h => h.1

theorem liftCut_restrict (hh : (full A).EdgeTransitive) {q : Y} {s : S}
    (o : C.Point q s) (F : ModuleFactors.Factor.Cuts ((C.palette q).colour s s)) (x z : C.Point q s) :
    (C.liftCut hh o F).val.r x.val z.val ↔ F.val.r x z := by
  constructor
  · intro h
    rcases h with ⟨_,a,b,hab,he⟩
    exact (F.property x z ((C.classEquiv o).symm a) ((C.classEquiv o).symm b) he).mpr hab
  · intro h
    exact ⟨x.property.trans z.property.symm,C.classEquiv o x,C.classEquiv o z,h,rfl⟩

theorem liftCut_injective (hh : (full A).EdgeTransitive) {q : Y} {s : S}
    (o : C.Point q s) : Function.Injective (C.liftCut hh o) := by
  intro F G he
  apply Subtype.ext
  apply Setoid.ext
  intro x z
  have h := congrArg Subtype.val he
  exact (C.liftCut_restrict hh o F x z).symm.trans
    ((show (C.liftCut hh o F).val.r x.val z.val ↔ (C.liftCut hh o G).val.r x.val z.val by rw [h]).trans
      (C.liftCut_restrict hh o G x z))

/-- The nonempty fibre of a proper cut loses at least the universal cut.
    No ordering or normality of any quotient is used for the descent. -/
theorem cutCount_decreases (hh : (full A).EdgeTransitive) {q : Y} {s : S}
    [Finite (A.Colour s s)] (o : C.Point q s) (hproper : ∃ x z : X s, C.value s x ≠ C.value s z) :
    ModuleFactors.Factor.cutCount ((C.palette q).colour s s) < ModuleFactors.Factor.cutCount (A.colour s s) := by
  classical
  let : Finite (ModuleFactors.Factor.Cuts ((C.palette q).colour s s)) := CutChain.finite_cuts _
  let : Finite (ModuleFactors.Factor.Cuts (A.colour s s)) := CutChain.finite_cuts _
  let : Fintype (ModuleFactors.Factor.Cuts ((C.palette q).colour s s)) := Fintype.ofFinite _
  let : Fintype (ModuleFactors.Factor.Cuts (A.colour s s)) := Fintype.ofFinite _
  unfold ModuleFactors.Factor.cutCount
  apply Fintype.card_lt_of_injective_not_surjective (C.liftCut hh o) (C.liftCut_injective hh o)
  intro hs
  let D : ModuleFactors.Factor.Cuts (A.colour s s) := ⟨⟨fun _ _ => True,⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩⟩,fun _ _ _ _ _ => Iff.rfl⟩
  obtain ⟨F,hF⟩ := hs D
  obtain ⟨x,z,hxz⟩ := hproper
  apply hxz
  apply C.liftCut_refines hh o F x z
  rw [hF]
  trivial

/-- Inactive sorts become empty and also cannot increase the cut count. -/
theorem cutCount_le (hh : (full A).EdgeTransitive) (q : Y) (s : S)
    [Finite (A.Colour s s)] :
    ModuleFactors.Factor.cutCount ((C.palette q).colour s s) ≤ ModuleFactors.Factor.cutCount (A.colour s s) := by
  classical
  let : Finite (ModuleFactors.Factor.Cuts ((C.palette q).colour s s)) := CutChain.finite_cuts _
  let : Finite (ModuleFactors.Factor.Cuts (A.colour s s)) := CutChain.finite_cuts _
  let : Fintype (ModuleFactors.Factor.Cuts ((C.palette q).colour s s)) := Fintype.ofFinite _
  let : Fintype (ModuleFactors.Factor.Cuts (A.colour s s)) := Fintype.ofFinite _
  unfold ModuleFactors.Factor.cutCount
  by_cases h : Nonempty (C.Point q s)
  · exact Fintype.card_le_of_injective (C.liftCut hh h.some) (C.liftCut_injective hh h.some)
  · let D : ModuleFactors.Factor.Cuts (A.colour s s) := ⟨⟨fun _ _ => True,⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩⟩,fun _ _ _ _ _ => Iff.rfl⟩
    apply Fintype.card_le_of_injective (fun _ : ModuleFactors.Factor.Cuts ((C.palette q).colour s s) => D)
    intro F G _
    apply Subtype.ext
    apply Setoid.ext
    intro x _
    exact (h ⟨x⟩).elim

/-- Sum over a finite list of sorts, allowing a repeated enumeration. -/
noncomputable def totalCutCount (B : Palette S X) [∀ s, Finite (B.Colour s s)] (L : List S) : Nat :=
  (L.map (fun s => ModuleFactors.Factor.cutCount (B.colour s s))).sum

private theorem sum_map_le {L : List S} {f g : S → Nat} (h : ∀ s, f s ≤ g s) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons s L ih => simpa only [List.map_cons,List.sum_cons] using Nat.add_le_add (h s) ih

private theorem sum_map_lt {L : List S} {f g : S → Nat} (h : ∀ s, f s ≤ g s)
    {t : S} (ht : t ∈ L) (hlt : f t < g t) : (L.map f).sum < (L.map g).sum := by
  induction L with
  | nil => simp at ht
  | cons s L ih =>
    rcases List.mem_cons.mp ht with he|hm
    · subst s
      simpa only [List.map_cons,List.sum_cons] using Nat.add_lt_add_of_lt_of_le hlt (sum_map_le (L := L) h)
    · simpa only [List.map_cons,List.sum_cons] using Nat.add_lt_add_of_le_of_lt (h s) (ih hm)

/-- A slice induction on the sum of cut counts terminates even when the slice
    discards entire inactive sorts. -/
theorem totalCutCount_decreases [∀ s, Finite (A.Colour s s)]
    (hh : (full A).EdgeTransitive) (q : Y) (L : List S) {t : S} (ht : t ∈ L)
    (o : C.Point q t) (hproper : ∃ x z : X t, C.value t x ≠ C.value t z) :
    totalCutCount (C.palette q) L < totalCutCount A L := by
  unfold totalCutCount
  exact sum_map_lt (fun s => C.cutCount_le hh q s) ht (C.cutCount_decreases hh o hproper)

end Chart
end NspFormalization.TopSlice
