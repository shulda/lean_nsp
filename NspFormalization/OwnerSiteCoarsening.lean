import NspFormalization.OwnerSupportStabilizers
import NspFormalization.SiteCoarseningWitness
import NspFormalization.RootedQuotientDescent

namespace NspFormalization.OwnerSiteCoarsening
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance OwnerFrameAlgebraicity CutGeometry BinaryExtraction Cslib.Complexity
open SiteCoarseningWitness
universe v u
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

/-- The extra root represents the universal cut, not another infinite
    owner kind. All other points retain their actual cut quotient. -/
inductive Point (A : Palette.{0,v,0} S X)
    (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A) where
  | root
  | value (x : OwnerSupportStabilizers.Value A)

variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
local notation "P" => Point A ht hf
local notation "V" => OwnerSupportStabilizers.Value A
local notation "VA" => OwnerSupportStabilizers.action A

def lePoint : P → P → Prop
  | _, .root => True
  | .root, .value _ => False
  | .value x, .value y => OwnerSupportStabilizers.Ancestor x y

instance [∀ s t, Finite (A.Colour s t)] : PartialOrder P where
  le := lePoint ht hf
  le_refl x := by
    cases x with
    | root => trivial
    | value x => exact OwnerSupportStabilizers.ancestor_refl x
  le_trans x y z h k := by
    cases x <;> cases y <;> cases z <;> first
      | exact trivial
      | exact False.elim h
      | exact False.elim k
      | exact OwnerSupportStabilizers.ancestor_trans h k
  le_antisymm x y h k := by
    cases x <;> cases y <;> first
      | rfl
      | exact False.elim h
      | exact False.elim k
      | exact congrArg Point.value (OwnerSupportStabilizers.ancestor_antisymm ht hf h k)

def action : Action (Relabelling A) P where
  act g x := match x with
    | .root => .root
    | .value x => .value ((VA).act g x)
  one_act x := by cases x <;> simp only [(VA).one_act]
  mul_act g h x := by cases x <;> simp only [(VA).mul_act]

@[simp] theorem act_root (g : Relabelling A) : (action ht hf).act g (.root : P) = .root := rfl
@[simp] theorem act_value (g : Relabelling A) (x : V) :
    (action ht hf).act g (.value x) = .value ((VA).act g x) := rfl

omit ht hf in
theorem value_move (g : Relabelling A) {x y : V}
    (h : OwnerSupportStabilizers.Ancestor x y) :
    OwnerSupportStabilizers.Ancestor ((VA).act g x) ((VA).act g y) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f,?_⟩
  change f ((OwnerSupportStabilizers.index x).action.act g x.2) =
    (OwnerSupportStabilizers.index y).action.act g y.2
  rw [f.equivariant,hf]

variable [∀ s t, Finite (A.Colour s t)]

omit [∀ s t, Finite (A.Colour s t)] in
theorem value_fixed (g : Relabelling A) {x y : V}
    (h : OwnerSupportStabilizers.Ancestor x y) (hx : (VA).act g x = x) : (VA).act g y = y := by
  rcases x with ⟨a,x⟩
  rcases y with ⟨b,y⟩
  change Sigma.mk a ((OwnerSupportStabilizers.pick a.val).action.act g x) = (Sigma.mk a x : V) at hx
  change Sigma.mk b ((OwnerSupportStabilizers.pick b.val).action.act g y) = (Sigma.mk b y : V)
  apply congrArg (fun q => (Sigma.mk b q : V))
  apply OwnerSupportStabilizers.ancestor_fixed (x := ⟨a,x⟩) (y := ⟨b,y⟩) h g
  exact eq_of_heq (Sigma.mk.inj_iff.mp hx).2

theorem order_move (g : Relabelling A) (x y : P) :
    (action ht hf).act g x ≤ (action ht hf).act g y ↔ x ≤ y := by
  have forward (g : Relabelling A) (x y : P) (h : x ≤ y) :
      (action ht hf).act g x ≤ (action ht hf).act g y := by
    cases x <;> cases y <;> first
      | exact trivial
      | exact False.elim h
      | exact value_move g h
  exact ⟨fun h => by simpa only [(action ht hf).inv_act] using forward g⁻¹ _ _ h,forward g x y⟩

theorem fixed_of_le {x y : P} (h : x ≤ y) (g : Relabelling A)
    (hx : (action ht hf).act g x = x) : (action ht hf).act g y = y := by
  cases x <;> cases y <;> first
    | rfl
    | exact False.elim h
    | exact congrArg Point.value (value_fixed g h (Point.value.inj hx))

theorem upper_chain {x y z : P} (hy : x ≤ y) (hz : x ≤ z) : y ≤ z ∨ z ≤ y := by
  cases y with
  | root => exact Or.inr trivial
  | value y =>
    cases z with
    | root => exact Or.inl trivial
    | value z =>
      cases x with
      | root => exact False.elim hy
      | value x =>
        obtain ⟨f,hf'⟩ := hy
        obtain ⟨g,hg⟩ := hz
        rcases CutIndex.factor_alternatives ht hf f g with ⟨k,hk⟩ | ⟨k,hk⟩
        · left
          refine ⟨k,?_⟩
          rw [← hf',← hg]
          exact congrArg (fun m : CutIndex.Map (OwnerSupportStabilizers.index x) (OwnerSupportStabilizers.index z) => m x.2) hk
        · right
          refine ⟨k,?_⟩
          rw [← hf',← hg]
          exact congrArg (fun m : CutIndex.Map (OwnerSupportStabilizers.index x) (OwnerSupportStabilizers.index y) => m x.2) hk

variable [Finite S]

def kindRead : P → Option (OwnerSupportStabilizers.InfiniteKind A)
  | .root => none
  | .value x => some x.1

omit [Finite S] in
theorem upper_kind_injective (x : P) : Function.Injective
    (fun y : {y : P // x ≤ y} => kindRead ht hf y.val) := by
  rintro ⟨y,hy⟩ ⟨z,hz⟩ h
  apply Subtype.ext
  cases y with
  | root =>
    cases z with
    | root => rfl
    | value z =>
      change none = some z.1 at h
      contradiction
  | value y =>
    cases z with
    | root =>
      change some y.1 = none at h
      contradiction
    | value z =>
      cases x with
      | root => exact False.elim hy
      | value x =>
        change some y.1 = some z.1 at h
        exact congrArg Point.value (OwnerSupportStabilizers.ancestor_unique ht hf hy hz (Option.some.inj h))

theorem finite_upper (x : P) : Finite {y : P // x ≤ y} := by
  let : Finite (CutIndex.Kind A) := CutIndex.kind_finite
  let : Finite (OwnerSupportStabilizers.InfiniteKind A) := Finite.of_injective Subtype.val Subtype.val_injective
  let : Fintype (OwnerSupportStabilizers.InfiniteKind A) := Fintype.ofFinite _
  exact Finite.of_injective _ (upper_kind_injective ht hf x)

variable [DecidableEq S] [∀ s, Countable (X s)]
variable (hn : ∀ L : S → Type v, TriangleNormal A L)
variable (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include hn hh hno in
/-- Unary algebraicity for the actual common forest with a constant root. -/
theorem unary (L : List P) (hne : L ≠ []) (y : P)
    (halg : Finite ((action ht hf).Orbit ((action ht hf).fixing (· ∈ L)) y)) :
    ∃ x ∈ L, x ≤ y := by
  classical
  cases y with
  | root =>
    cases L with
    | nil => exact (hne rfl).elim
    | cons x L => exact ⟨x,by simp,trivial⟩
  | value y =>
    let I := {x : V // (Point.value x : P) ∈ L}
    let : Finite I := Finite.of_injective
      (fun x : I => (⟨Point.value x.val,List.mem_toFinset.mpr x.property⟩ : ↥L.toFinset))
      (fun _ _ h => Subtype.ext (Point.value.inj (congrArg Subtype.val h)))
    let z : I → V := Subtype.val
    let H := OwnerSupportStabilizers.fixing z
    let T := (OwnerSupportStabilizers.index y).action
    let W := action ht hf
    have incl (a : Relabelling A) (ha : H.mem a) : (W.fixing (· ∈ L)).mem a := by
      intro x hx
      cases x with
      | root => rfl
      | value x => exact congrArg (fun q => (Point.value (Sigma.mk x.1 q) : P)) (ha ⟨x,hx⟩)
    let f (x : T.Orbit H y.2) : W.Orbit (W.fixing (· ∈ L)) (.value y) :=
      ⟨Point.value (Sigma.mk y.1 x.val),by
        obtain ⟨a,ha,hx⟩ := x.property
        exact ⟨a,incl a ha,congrArg (fun q => (Point.value (Sigma.mk y.1 q) : P)) hx⟩⟩
    have fin : OwnerSupportStabilizers.Alg z y := @Finite.of_injective _ _ halg f (by
      intro x x' h
      apply Subtype.ext
      have he := Point.value.inj (congrArg Subtype.val h)
      exact eq_of_heq (Sigma.mk.inj_iff.mp he).2)
    obtain ⟨i,hi⟩ := (OwnerSupportStabilizers.alg_iff hn hh hno z y).mp fin
    exact ⟨.value i.val,i.property,hi⟩

variable {Z : Type u} (T : Action (Relabelling A) Z)

/-- Actual coordinate readouts give the finite-ancestor geometry. There is
    no separate algebraicity or finite-chain hypothesis. -/
def geometry (slot : Fin 2 → Hom T (action ht hf))
    (joint : ∀ x y, (∀ i, slot i x = slot i y) → x = y) :
    Geometry T (action ht hf) where
  slot := slot
  jointly_injective := joint
  finite_upper := finite_upper ht hf
  upper_chain := upper_chain ht hf
  order_move := order_move ht hf
  ancestor_fixed := fixed_of_le ht hf
  unary := unary ht hf hn hh hno

end
end NspFormalization.OwnerSiteCoarsening

namespace NspFormalization.OwnerSiteCoarsening
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance OwnerFrameAlgebraicity CutGeometry BinaryExtraction Cslib.Complexity
open SiteCoarseningWitness
universe v u
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
local notation "P" => Point A ht hf
local notation "W" => action ht hf
variable [∀ s t, Finite (A.Colour s t)]

/-- The actual orbit of a pair of owner values, with the original
    simultaneous relabelling action. Coarsened slots can include the root. -/
def pairAction : Action (Relabelling A) (Fin 2 → P) where
  act g x i := (W).act g (x i)
  one_act x := funext (fun i => (W).one_act (x i))
  mul_act g h x := funext (fun i => (W).mul_act g h (x i))

abbrev Site (p : Fin 2 → P) := (pairAction ht hf).Orbit SubgroupData.top p

def siteAction (p : Fin 2 → P) : Action (Relabelling A) (Site ht hf p) where
  act g x := ⟨(pairAction ht hf).act g x.val,by
    obtain ⟨a,_,ha⟩ := x.property
    exact ⟨g*a,trivial,by rw [(pairAction ht hf).mul_act,ha]⟩⟩
  one_act x := Subtype.ext ((pairAction ht hf).one_act x.val)
  mul_act g h x := Subtype.ext ((pairAction ht hf).mul_act g h x.val)

def siteSlot (p : Fin 2 → P) (i : Fin 2) : Hom (siteAction ht hf p) (W) :=
  ⟨fun x => x.val i,fun _ _ => rfl⟩

omit [∀ s t, Finite (A.Colour s t)] in
theorem site_transitive (p : Fin 2 → P) : Hom.Transitive (siteAction ht hf p) := by
  intro x y
  obtain ⟨g,_,hg⟩ := x.property
  obtain ⟨h,_,hh⟩ := y.property
  refine ⟨h*g⁻¹,Subtype.ext ?_⟩
  change (pairAction ht hf).act (h*g⁻¹) x.val = y.val
  rw [(pairAction ht hf).mul_act,← hg,(pairAction ht hf).inv_act,hh]

section NativeSite
variable [Finite S] [DecidableEq S] [∀ s, Countable (X s)]
variable (hn : ∀ L : S → Type v, TriangleNormal A L)
variable (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

/-- Native finite-ancestor geometry on the actual pair orbit. -/
def siteGeometry (p : Fin 2 → P) : Geometry (siteAction ht hf p) (W) :=
  geometry ht hf hn hh hno _ (siteSlot ht hf p) (fun _ _ h => Subtype.ext (funext h))

end NativeSite

section Coarsening
variable {Z : Type u} (T : Action (Relabelling A) Z)
variable (htrans : Hom.Transitive T) (D : Geometry T (action ht hf))
variable (K : Setoid Z) (hK : Invariant T K) (s : Z)

/-- Extend an actual ancestor value at one base site equivariantly. -/
def readout (i : Fin 2) (b : P) (hb : D.slot i s ≤ b) : Hom T (W) :=
  Hom.ofFixed htrans s b (fun g hg => fixed_of_le ht hf hb g ((D.slot i).fixed s g hg))

theorem readout_base (i : Fin 2) (b : P) (hb : D.slot i s ≤ b) :
    readout ht hf T htrans D s i b hb s = b :=
  Hom.ofFixed_apply htrans s b _

theorem readout_ancestor (i : Fin 2) (b : P) (hb : D.slot i s ≤ b) (x : Z) :
    D.slot i x ≤ readout ht hf T htrans D s i b hb x := by
  obtain ⟨g,rfl⟩ := htrans s x
  rw [(D.slot i).equivariant,(readout ht hf T htrans D s i b hb).equivariant,readout_base]
  exact (order_move ht hf g _ _).mpr hb

include htrans in
/-- Comparable actual readouts have comparable equality kernels. -/
theorem kernel_mono (f d : Hom T (W)) (h : f s ≤ d s) :
    ∀ x y, f x = f y → d x = d y := by
  intro x y he
  obtain ⟨a,rfl⟩ := htrans x y
  obtain ⟨g,hg⟩ := htrans s x
  have hxd : f x ≤ d x := by
    rw [← hg,f.equivariant,d.equivariant]
    exact (order_move ht hf g _ _).mpr h
  rw [d.equivariant]
  apply Eq.symm
  apply fixed_of_le ht hf hxd a
  exact ((f.equivariant a x).symm.trans he.symm)

/-- Every pair has a least common actual ancestor, possibly the root. -/
theorem common_ancestor (i j : Fin 2) :
    ∃ c : P, D.slot i s ≤ c ∧ D.slot j s ≤ c ∧
      ∀ x, D.slot i s ≤ x → D.slot j s ≤ x → c ≤ x := by
  let E (x : P) := D.slot i s ≤ x ∧ D.slot j s ≤ x
  let : Finite {x : P // D.slot i s ≤ x} := D.finite_upper _
  have finite : Finite {x : P // E x} := Finite.of_injective
    (fun x : {x : P // E x} => (⟨x.val,x.property.1⟩ : {x : P // D.slot i s ≤ x}))
    (fun _ _ h => Subtype.ext (congrArg (fun z : {x : P // D.slot i s ≤ x} => z.val) h))
  obtain ⟨c,hc,hm⟩ := finite_least E finite ⟨Point.root,trivial,trivial⟩
    (fun _ _ hx hy => D.upper_chain hx.1 hy.1)
  exact ⟨c,hc.1,hc.2,fun x hi hj => hm x ⟨hi,hj⟩⟩

/-- A slice classified by a cut readout of the varying coordinate.
    `opp` may already have been coarsened. -/
def SliceClassification (opp var : Hom T (W)) : Prop :=
  ∀ t : Z, ∃ d : Hom T (W), var t ≤ d t ∧
    ∀ x y, opp x = opp t → opp y = opp t → (K.r x y ↔ d x = d y)

/-- Use a genuine related slice witness and a cut classification to
    obtain the global kernel of the selected coarsening. In particular
    the opposite readout can be an ancestor of the original opposite
    slot, as needed for the second coarsening. -/
theorem coarsen (i j : Fin 2) (c b : P)
    (hc : D.slot j s ≤ c) (hb0 : D.slot i s ≤ b) (hbc : b ≤ c)
    (hcommon : ∀ x, D.slot i s ≤ x → D.slot j s ≤ x → c ≤ x)
    (hb : Alg (W) (classStab T K hK s) b ∨ b = c)
    (hmin : ∀ x, D.slot i s ≤ x → Alg (W) (classStab T K hK s) x → b ≤ x)
    (opp : Hom T (W)) (hopp : D.slot j s ≤ opp s)
    (classify : SliceClassification ht hf T K opp (D.slot i)) :
    ∀ x y, opp x = opp y →
      readout ht hf T htrans D s i b hb0 x = readout ht hf T htrans D s i b hb0 y → K.r x y := by
  let B := readout ht hf T htrans D s i b hb0
  have hBs : B s = b := readout_base ht hf T htrans D s i b hb0
  have finish (t : Z) (d : Hom T (W)) (hbd : b ≤ d s)
      (hd : ∀ x y, opp x = opp t → opp y = opp t → (K.r x y ↔ d x = d y)) :
      ∀ x y, opp x = opp y → B x = B y → K.r x y := by
    apply propagate T (W) K hK opp B htrans t
    intro x y hx hy he
    apply (hd x y hx hy).mpr
    exact kernel_mono ht hf T htrans s B d (by rwa [hBs]) x y he
  by_cases he : D.slot i s = b
  · obtain ⟨d,hde,hd⟩ := classify s
    exact finish s d (he ▸ hde) hd
  have hlt : D.slot i s < b := lt_of_le_of_ne hb0 he
  obtain ⟨u,hu,hub,hual,hpred⟩ := predecessor T (W) D K hK s i b hlt hmin
  obtain ⟨t,g,_,hrel,_,hfixed,a,ha,_,hmove⟩ :=
    coarsening_witness T (W) D K hK s i j c b u hc hu hub hbc hcommon hb hual
  have hjo : D.slot j t ≤ opp t := by
    rw [ha,(D.slot j).equivariant,opp.equivariant]
    exact (order_move ht hf a _ _).mpr hopp
  have hgo : opp (T.act g t) = opp t := by
    rw [opp.equivariant]
    apply fixed_of_le ht hf hjo g
    rwa [← (D.slot j).equivariant]
  obtain ⟨d,hd0,hd⟩ := classify t
  have hfixd : (W).act g (d t) = d t := by
    rw [← d.equivariant]
    exact ((hd t (T.act g t) rfl hgo).mp hrel).symm
  have hds : D.slot i s ≤ d s := by
    rw [ha,(D.slot i).equivariant,d.equivariant] at hd0
    exact (order_move ht hf a _ _).mp hd0
  have hbd : b ≤ d s := by
    by_contra hn
    have hlt' : d s < b := lt_of_le_of_ne ((D.upper_chain hds hb0).resolve_right hn) (fun e => hn e.ge)
    have hdu := hpred (d s) hds hlt'
    have hdt : d t ≤ (W).act a u := by
      rw [ha,d.equivariant]
      exact (order_move ht hf a _ _).mpr hdu
    exact hmove (fixed_of_le ht hf hdt g hfixd)
  exact finish t d hbd hd

end Coarsening
end
end NspFormalization.OwnerSiteCoarsening

namespace NspFormalization.OwnerSiteCoarsening
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance OwnerFrameAlgebraicity CutGeometry BinaryExtraction
universe v u
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
local notation "P" => Point A ht hf
local notation "W" => action ht hf
variable [∀ s t, Finite (A.Colour s t)]

/-- Fold an actual quotient into its canonical representative kind. -/
def canonicalEquiv (c : CutIndex A) :
    TopCuts.CutEquiv c.invariant (OwnerSupportStabilizers.pick c.kind).invariant := by
  have h := (CutIndex.kind_eq_iff c (OwnerSupportStabilizers.pick c.kind)).mp
    (OwnerSupportStabilizers.pick_kind c.kind).symm
  exact CutIndex.cutEquiv_of_maps ht hf h.1.some h.2.some

def canonicalKind (c : CutIndex A) [Infinite c.Point] : OwnerSupportStabilizers.InfiniteKind A :=
  ⟨c.kind,Infinite.of_injective (canonicalEquiv ht hf c).equiv (canonicalEquiv ht hf c).equiv.injective⟩

/-- The actual quotient embeds equivariantly into the folded owner forest. -/
def encode (c : CutIndex A) [Infinite c.Point] : Hom c.action (W) where
  toFun x := Point.value ⟨canonicalKind ht hf c,(canonicalEquiv ht hf c).equiv x⟩
  equivariant g x :=
    congrArg (fun q : (OwnerSupportStabilizers.pick c.kind).Point =>
      (Point.value ⟨canonicalKind ht hf c,q⟩ : P)) ((canonicalEquiv ht hf c).equivariant g x)

theorem encode_injective (c : CutIndex A) [Infinite c.Point] : Function.Injective (encode ht hf c) := by
  intro x y he
  have h := Point.value.inj he
  exact (canonicalEquiv ht hf c).equiv.injective (eq_of_heq (Sigma.mk.inj_iff.mp h).2)

theorem encode_ancestor (c d : CutIndex A) [Infinite c.Point] [Infinite d.Point]
    (f : CutIndex.Map c d) (x : c.Point) : encode ht hf c x ≤ encode ht hf d (f x) := by
  let ec := canonicalEquiv ht hf c
  let ed := canonicalEquiv ht hf d
  let g : CutIndex.Map (OwnerSupportStabilizers.pick c.kind) (OwnerSupportStabilizers.pick d.kind) :=
    ed.hom.comp (f.comp ec.symm.hom)
  refine ⟨g,?_⟩
  change ed.equiv (f (ec.equiv.symm (ec.equiv x))) = ed.equiv (f x)
  rw [ec.equiv.symm_apply_apply]

/-- Every actual invariant coarser cut of an infinite owner quotient
    has a native ancestor readout. A nonproper cut is exactly the root. -/
theorem cut_readout (c : CutIndex A) [Infinite c.Point]
    (F : Setoid (X c.sort)) (hF : ColourInvariant (A.colour c.sort c.sort) F) (hEF : Refines c.cut F) :
    ∃ r : Hom c.action (W), (∀ x, encode ht hf c x ≤ r x) ∧
      ∀ x y, r x = r y ↔ TopCuts.project c.invariant hF hEF x = TopCuts.project c.invariant hF hEF y := by
  classical
  by_cases hp : TopCuts.Proper F
  · have floor : TopCuts.AboveFloor A c.sort F := fun D hD hTwo x y h => hEF _ _ (c.floor D hD hTwo x y h)
    let d : CutIndex A := ⟨⟨c.sort,⟨F,hF⟩⟩,floor,hp⟩
    let : Infinite (X c.sort) := Infinite.of_surjective (Quotient.mk c.cut) Quotient.mk_surjective
    have align : PointAlign (A.colour c.sort c.sort) := by
      intro a b
      obtain ⟨r,hr⟩ := sort_transitive ht c.sort a b
      exact ⟨⟨r.forward _,r.backward _,r.backward_forward _,r.forward_backward _⟩,hr,r.preserves _ _⟩
    let : Infinite d.Point := TopCuts.proper_quotient_infinite hf align F hF hp
    let f : CutIndex.Map c d := TopCuts.project c.invariant hF hEF
    refine ⟨(encode ht hf d).comp f,fun x => encode_ancestor ht hf c d f x,?_⟩
    intro x y
    exact ⟨fun h => encode_injective ht hf d h,congrArg (encode ht hf d)⟩
  · have all (x y : X c.sort) : F.r x y := by
      by_contra he
      exact hp ⟨x,y,he⟩
    refine ⟨⟨fun _ => Point.root,fun _ _ => rfl⟩,fun _ => trivial,?_⟩
    intro x y
    obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Quotient.mk_surjective y
    exact ⟨fun _ => Quotient.sound (all a b),fun _ => rfl⟩

end
end NspFormalization.OwnerSiteCoarsening

namespace NspFormalization.OwnerSiteCoarsening
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance OwnerFrameAlgebraicity CutGeometry BinaryExtraction
open SiteCoarseningWitness RootedQuotientDescent
universe v u
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
local notation "P" => Point A ht hf
local notation "W" => action ht hf
variable [∀ s t, Finite (A.Colour s t)]
variable {Z : Type u} (T : Action (Relabelling A) Z)
variable (htrans : Hom.Transitive T) (K : Setoid Z) (hK : Invariant T K)

include htrans hK in
/-- The cut classification of a rooted owner orbit yields a slice
    classification on actual sites, even after the opposite slot has
    been coarsened. The kernel inclusion is exactly what is needed to
    descend from sites to the varying owner orbit. -/
theorem rooted_slice (c : CutIndex A) [Infinite c.Point] (ρ : Hom T c.action) (opp : Hom T (W))
    (ker : ∀ x y, opp x = opp y → ρ x = ρ y → K.r x y)
    (classify : ∀ t (L : Setoid (c.action.Orbit ((W).stabilizer (opp t)) (ρ t))),
      OrbitInvariant c.action ((W).stabilizer (opp t)) (ρ t) L →
      ∃ (F : Setoid (X c.sort)) (hF : ColourInvariant (A.colour c.sort c.sort) F) (hEF : Refines c.cut F),
        ∀ x y, L.r x y ↔ TopCuts.project c.invariant hF hEF x.val = TopCuts.project c.invariant hF hEF y.val) :
    SliceClassification ht hf T K opp ((encode ht hf c).comp ρ) := by
  intro t
  let H := (W).stabilizer (opp t)
  let U := {x : Z // opp x = opp t}
  let Q := c.action.Orbit H (ρ t)
  let p (x : U) : Q := ⟨ρ x.val,by
    obtain ⟨a,ha⟩ := htrans t x.val
    refine ⟨a,?_,?_⟩
    · change (W).act a (opp t) = opp t
      rw [← opp.equivariant,ha]
      exact x.property
    · rw [← ρ.equivariant,ha]⟩
  have onto : Function.Surjective p := by
    intro q
    obtain ⟨a,ha,hq⟩ := q.property
    let x : U := ⟨T.act a t,by rw [opp.equivariant]; exact ha⟩
    exact ⟨x,Subtype.ext ((ρ.equivariant a t).trans hq)⟩
  let L : Setoid U := ⟨fun x y => K.r x.val y.val,
    ⟨fun _ => K.iseqv.refl _,K.iseqv.symm,K.iseqv.trans⟩⟩
  have pker (x y : U) (he : p x = p y) : L.r x y :=
    ker x.val y.val (x.property.trans y.property.symm) (congrArg Subtype.val he)
  let R := descendSetoid L p onto
  have inv : OrbitInvariant c.action H (ρ t) R := by
    intro a ha x y x' y' hx hy hr
    obtain ⟨b,rfl⟩ := onto x
    obtain ⟨d,rfl⟩ := onto y
    let move (z : U) : U := ⟨T.act a z.val,by rw [opp.equivariant,z.property]; exact ha⟩
    have hb : p (move b) = x' := Subtype.ext ((ρ.equivariant a b.val).trans hx)
    have hd : p (move d) = y' := Subtype.ext ((ρ.equivariant a d.val).trans hy)
    rw [← hb,← hd]
    apply (descend_iff L p onto pker _ _).mpr
    exact hK a b.val d.val ((descend_iff L p onto pker _ _).mp hr)
  obtain ⟨F,hF,hEF,hcut⟩ := classify t R inv
  obtain ⟨r,hr,hker⟩ := cut_readout ht hf c F hF hEF
  refine ⟨r.comp ρ,hr (ρ t),?_⟩
  intro x y hx hy
  let a : U := ⟨x,hx⟩
  let b : U := ⟨y,hy⟩
  exact (descend_iff L p onto pker a b).symm.trans
    ((hcut (p a) (p b)).trans (hker (ρ x) (ρ y)).symm)

variable (D : Geometry T (action ht hf)) (s : Z)

include htrans in
/-- Select the actual two bounds, coarsen the first slot and then the
    second. The second rooted classification is used only after the
    first kernel inclusion has been established. -/
theorem two_coarsenings
    (first : SliceClassification ht hf T K (D.slot 1) (D.slot 0))
    (second : ∀ B : Hom T (W), (∀ x, D.slot 0 x ≤ B x) →
      (∀ x y, B x = B y → D.slot 1 x = D.slot 1 y → K.r x y) →
      SliceClassification ht hf T K B (D.slot 1)) :
    ∃ c : P, ∃ B : Fin 2 → Hom T (W),
      (∀ i, D.slot i s ≤ c) ∧
      (∀ x, D.slot 0 s ≤ x → D.slot 1 s ≤ x → c ≤ x) ∧
      (∀ i, D.slot i s ≤ B i s ∧ B i s ≤ c ∧
        (Alg (W) (classStab T K hK s) (B i s) ∨ B i s = c) ∧
        ∀ x, D.slot i s ≤ x → Alg (W) (classStab T K hK s) x → B i s ≤ x) ∧
      (∀ x y, B 0 x = B 0 y → B 1 x = B 1 y → K.r x y) := by
  obtain ⟨c,hc0,hc1,hc⟩ := common_ancestor ht hf T D s 0 1
  have hci (i : Fin 2) : D.slot i s ≤ c := by
    have he : i = 0 ∨ i = 1 := by omega
    rcases he with rfl | rfl
    · exact hc0
    · exact hc1
  let b (i : Fin 2) : P := Classical.choose (choose_bound T (W) D K hK s i c (hci i))
  have hb (i : Fin 2) := Classical.choose_spec (choose_bound T (W) D K hK s i c (hci i))
  let B (i : Fin 2) := readout ht hf T htrans D s i (b i) (hb i).1
  have base (i : Fin 2) : B i s = b i := readout_base ht hf T htrans D s i _ _
  have ker0 : ∀ x y, B 0 x = B 0 y → D.slot 1 x = D.slot 1 y → K.r x y := by
    intro x y hB hslot
    exact coarsen ht hf T htrans D K hK s 0 1 c (b 0) hc1 (hb 0).1 (hb 0).2.1
      hc (hb 0).2.2.1 (fun z hz ha => (hb 0).2.2.2 z hz (Or.inl ha)) (D.slot 1) le_rfl first x y hslot hB
  have hB (x : Z) : D.slot 0 x ≤ B 0 x := readout_ancestor ht hf T htrans D s 0 _ _ x
  have ker1 : ∀ x y, B 0 x = B 0 y → B 1 x = B 1 y → K.r x y :=
    coarsen ht hf T htrans D K hK s 1 0 c (b 1) hc0 (hb 1).1 (hb 1).2.1
      (fun z h1 h0 => hc z h0 h1) (hb 1).2.2.1
      (fun z hz ha => (hb 1).2.2.2 z hz (Or.inl ha)) (B 0) (hB s) (second _ hB ker0)
  refine ⟨c,B,hci,hc,?_,ker1⟩
  intro i
  rw [base]
  exact ⟨(hb i).1,(hb i).2.1,(hb i).2.2.1,fun x hx ha => (hb i).2.2.2 x hx (Or.inl ha)⟩

end
end NspFormalization.OwnerSiteCoarsening
