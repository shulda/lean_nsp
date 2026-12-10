import NspFormalization.ProjectedSelfCutExhaustion
import NspFormalization.ProjectedComparisonAmalgamation
import NspFormalization.CanonicalCutOperations
import NspFormalization.ParentFolding

namespace NspFormalization.ProjectedParentInjection

open ActualCutForest CoordinateForest OrbitAvoidance BinaryExtraction CutGeometry
open AgeExtensionSchedule HierarchicalProjectionReadout HierarchicalCopiedAge
open ProjectedOwnerReadout DirectedWalks TransversalRecurrence Cslib.Complexity
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels copy_finite projected_finite)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I}
variable {normal : ∀ I : S → Type v, TriangleNormal A I}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard)
variable {n : H.Rank → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A)) (ha : ExactAge H P M)
variable (d : CutIndex A)

/-- Only nonempty participating copies are needed for a solution's parent
    values; empty copies need no point-coordinate injection. -/
abbrev Participating := {c : Copy P // Nonempty (SafeParentChart.ParentMap d.invariant c.1) ∧ Nonempty (M.Point c)}

variable (c : Participating H P M d)

noncomputable def value : M.Point c.val → Owner H P M ha d :=
  copyOwner H P M ha d c.val c.property.1

noncomputable def kernel : Setoid (M.Point c.val) :=
  Hom.kernel (copyOwner H P M ha d c.val c.property.1)

theorem kernel_read (a b : M.Point c.val) :
    (kernel H P M ha d c).r a b ↔ Read H P M d ⟨c.val,a⟩ ⟨c.val,b⟩ :=
  owner_eq H P M ha d _ _

variable (homM : ∀ I : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette I)

include homM in
theorem kernel_invariant : ColourInvariant (M.colour c.val c.val) (kernel H P M ha d c) :=
  CoordinateForest.real_kernel_invariant (ownerAction H P M ha d) _ (full_edge_transitive homM)

/-- Every original parent inequality remains a parent inequality after
    normalization of a one-copy display. -/
theorem correspondence_read {a b : X c.val.1} {x y : M.Point c.val}
    (h : ProjectedSelfCutExhaustion.Corresponds H P M c.val a b (M.colour c.val c.val x y)) :
    Read H P M d ⟨c.val,x⟩ ⟨c.val,y⟩ ↔ c.property.1.some a = c.property.1.some b := by
  obtain ⟨u,z,hu,_,he⟩ := h
  have hk : ColourInvariant (A.colour c.val.1 c.val.1) (Hom.kernel c.property.1.some) :=
    CoordinateForest.real_kernel_invariant d.action _ (full_edge_transitive hom)
  exact (read_iff H P M d he).trans
    ((same_parent_iff H P d c.property.1 c.property.1 u z).trans
      (ProjectedSelfCutExhaustion.same_cut H hk hu).symm)

/-- Each nonempty participating copy carries a genuinely proper cut. -/
theorem kernel_proper : TopCuts.Proper (kernel H P M ha d c) := by
  let x := c.property.2.some
  obtain ⟨f,_,_,_⟩ := lift_frame H P M ha [⟨c.val,x⟩]
  let a := f c.val ⟨x,by simp⟩
  have onto := c.property.1.some.surjective (d.transitive (full_edge_transitive hom)) a
  obtain ⟨u,v,huv⟩ := d.proper
  obtain ⟨a₀,h₀⟩ := onto (Quotient.mk d.cut u)
  obtain ⟨a₁,h₁⟩ := onto (Quotient.mk d.cut v)
  let I := ULift.{v} Bool
  obtain ⟨g,hg⟩ := ProjectedSelfCutExhaustion.realize_display H P M c.val ha
    (fun i : I => if i.down then a₀ else a₁)
  have he : ProjectedSelfCutExhaustion.Corresponds H P M c.val a₀ a₁
      (M.colour c.val c.val (g ⟨true⟩) (g ⟨false⟩)) := by simpa using hg ⟨true⟩ ⟨false⟩
  refine ⟨g ⟨true⟩,g ⟨false⟩,?_⟩
  intro hk
  have h := (correspondence_read H P M d c he).mp ((kernel_read H P M ha d c _ _).mp hk)
  rw [h₀,h₁] at h
  exact huv (Quotient.exact h)

variable (hroot : Finite H.RootType) (hproper : ∀ p, Finite (H.ProperType p))

include hroot hproper homM in
/-- A projected two-point matching cannot separate any actual infinite
    owner. Fixing one of its points fixes its unique mate, so the owner of
    the mate is algebraic over a one-point real frame. -/
theorem kernel_floor : TopCuts.AboveFloor M.palette c.val (kernel H P M ha d c) := by
  intro F hF htwo x y hxy
  by_cases he : x = y
  · subst y; exact (kernel H P M ha d c).iseqv.refl _
  let p : ProjectedOwnerReadout.Part H P M d := ⟨⟨c.val,y⟩,c.property.1⟩
  let q : ProjectedOwnerReadout.Part H P M d := ⟨⟨c.val,x⟩,c.property.1⟩
  let L : List (Sigma M.Point) := [q.val]
  let T := ownerAction H P M ha d
  let fix := (realAction M.palette).fixing (fun z => z ∈ L)
  let O := T.Orbit fix (owner H P M ha d p)
  have fixed (g : Relabelling M.palette) (hg : fix.mem g) : g.forward c.val y = y := by
    have hx : g.forward c.val x = x := by
      have h := hg q.val (by simp [L])
      change (Sigma.mk c.val (g.forward c.val x) : Sigma M.Point) = Sigma.mk c.val x at h
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have hy : F.r x (g.forward c.val y) := by
      rw [← hx]
      exact (hF _ _ _ _ (g.preserves _ _ _ _)).mpr hxy
    obtain ⟨z,_,_,hz⟩ := htwo x
    have hyz := (hz y hxy).resolve_left (Ne.symm he)
    have hne : g.forward c.val y ≠ x := fun h => he (((sortAction M.palette c.val).act_injective g (hx.trans h.symm)))
    exact ((hz _ hy).resolve_left hne).trans hyz.symm
  have hfin : Finite O := by
    have hconst (o : O) : o.val = owner H P M ha d p := by
      obtain ⟨g,hg,h⟩ := o.property
      rw [← h]
      change (ownerAction H P M ha d).act g (copyOwner H P M ha d c.val c.property.1 y) = _
      rw [← (copyOwner H P M ha d c.val c.property.1).equivariant]
      change copyOwner H P M ha d c.val c.property.1 (g.forward c.val y) = copyOwner H P M ha d c.val c.property.1 y
      rw [fixed g hg]
    exact Finite.of_injective (fun _ : O => ()) (fun u z _ => Subtype.ext ((hconst u).trans (hconst z).symm))
  have hd := ProjectedComparisonAmalgamation.cut_infinite (hom := hom) (nonhard := nonhard) d
  obtain ⟨r,hr,hread⟩ := (real_frame_iff H P M ha hroot hproper homM d hd L p).mp hfin
  have hr' : r.val = q.val := List.mem_singleton.mp hr
  rw [hr'] at hread
  exact (kernel_read H P M ha d c _ _).mpr ((read_equivalence H P M ha d).symm hread)

include hroot hproper homM in
/-- A genuine cut index in the actual projected model, with the original
    matching-floor premise now derived. -/
noncomputable def cut : CutIndex M.palette :=
  ⟨⟨c.val,⟨kernel H P M ha d c,kernel_invariant H P M ha d c homM⟩⟩,
    kernel_floor H P M ha d c homM hroot hproper,kernel_proper H P M ha d c⟩


section Orbital
open CanonicalCutOperations CoordinateCharts

/-- Crossing returns suffice: diagonal orbitals have the empty returning
    walk, and every other quotient edge lifts to a crossing real edge. -/
theorem recurrent
    (hret : ∀ a b : M.Point c.val, ¬ Read H P M d ⟨c.val,a⟩ ⟨c.val,b⟩ →
      Returns (fun x y : M.Point c.val => M.colour c.val c.val x y = M.colour c.val c.val a b)) :
    ∀ x y : (cut H P M ha d c homM hroot hproper).Point, ∃ k,
      Directed (fun a b => (orbitPalette (cut H P M ha d c homM hroot hproper) (full_edge_transitive homM)).colour () () a b =
        (orbitPalette (cut H P M ha d c homM hroot hproper) (full_edge_transitive homM)).colour () () x y) y k x := by
  let C := cut H P M ha d c homM hroot hproper
  let ht := full_edge_transitive homM
  intro x y
  by_cases he : x = y
  · subst y; exact ⟨0,.nil _⟩
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Quotient.mk_surjective y
  have hn : ¬ Read H P M d ⟨c.val,a⟩ ⟨c.val,b⟩ := fun hr =>
    he (Quotient.sound ((kernel_read H P M ha d c _ _).mpr hr))
  let D : SiteReturnRamsey.PairData (fun (g : Relabelling M.palette) (x : M.Point c.val) => g.forward c.val x)
      (M.colour c.val c.val) := {
    transitive := sort_transitive ht c.val
    invariant := fun g x y => g.preserves _ _ _ _
    align := fun x y z w hc => by
      obtain ⟨g,_,hg⟩ := ht c.val c.val (x,y) (z,w) hc
      exact ⟨g,congrArg Prod.fst hg,congrArg Prod.snd hg⟩ }
  obtain ⟨k,hk⟩ := SiteReturnRamsey.back_of_return D (hret a b hn) (x := a) (y := b) rfl
  refine ⟨k,hk.map (Quotient.mk C.cut) ?_⟩
  intro x y hxy
  change colourOf C (Quotient.mk C.cut x) (Quotient.mk C.cut y) =
    colourOf C (Quotient.mk C.cut a) (Quotient.mk C.cut b)
  rw [CanonicalCutOperations.reads C ht,CanonicalCutOperations.reads C ht]
  exact congrArg (CanonicalCutOperations.read C) hxy

/-- Embedding one real copy quotient in the common actual parent carrier.
    Other copies need not have the same image. -/
noncomputable def embed : (cut H P M ha d c homM hroot hproper).Point → Owner H P M ha d :=
  Quotient.lift (value H P M ha d c) (fun _ _ h => h)

@[simp] theorem embed_mk (x : M.Point c.val) :
    embed H P M ha d c homM hroot hproper (Quotient.mk _ x) = value H P M ha d c x := rfl

theorem embed_injective : Function.Injective (embed H P M ha d c homM hroot hproper) := by
  intro x y h
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Quotient.mk_surjective y
  exact Quotient.sound h

/-- The actual orbit palettes of all nonempty participating copies. -/
noncomputable def family : CoordinateCharts.Family M.palette (Participating H P M d) where
  sort c := c.val
  carrier c := (cut H P M ha d c homM hroot hproper).Point
  palette c := orbitPalette (cut H P M ha d c homM hroot hproper) (full_edge_transitive homM)
  coord c := coordinate (cut H P M ha d c homM hroot hproper) (full_edge_transitive homM)

/-- Cross-copy equality is read by an actual list of projected colours. -/
noncomputable def parentReadout : ParentReadout (family H P M ha d homM hroot hproper) (Owner H P M ha d) where
  embed c := embed H P M ha d c homM hroot hproper
  injective c := embed_injective H P M ha d c homM hroot hproper
  equalList c e p := ∃ x : M.Point c.val, ∃ y : M.Point e.val,
    M.colour c.val e.val x y = p ∧ Read H P M d ⟨c.val,x⟩ ⟨e.val,y⟩
  reads c e x y := by
    change value H P M ha d c x = value H P M ha d e y ↔ _
    rw [show value H P M ha d c x = value H P M ha d e y ↔
      Read H P M d ⟨c.val,x⟩ ⟨e.val,y⟩ from owner_eq H P M ha d _ _]
    constructor
    · intro h; exact ⟨x,y,rfl,h⟩
    · rintro ⟨a,b,he,hread⟩
      unfold Read at hread ⊢
      rwa [he] at hread

@[simp] theorem parentReadout_value (x : M.Point c.val) :
    (parentReadout H P M ha d homM hroot hproper).value c x = value H P M ha d c x := rfl

local instance copiedSortFinite : Finite (Copy P) := copy_finite P
local instance copiedColourFinite (c e : Copy P) : Finite (M.palette.Colour c e) :=
  projected_finite c.1 e.1

variable [∀ e, Countable (M.Point e)]
variable (hnoM : ¬ NPHard (StandardNetwork.encoding M.palette) (StandardNetwork.problem M.palette))

include hnoM in
/-- The actual finite collection of nonempty copied parent coordinates has
    a common binary polymorphism injective on each of its orbital quotients. -/
theorem common_injection
    (hret : ∀ c : Participating H P M d, ∀ a b : M.Point c.val,
      ¬ Read H P M d ⟨c.val,a⟩ ⟨c.val,b⟩ →
      Returns (fun x y : M.Point c.val => M.colour c.val c.val x y = M.colour c.val c.val a b)) :
    ∃ f : Operation M.Point 2, ListPreserving M.palette f ∧ Canonical M.palette f ∧
      ∀ c : Participating H P M d, Function.Injective (((family H P M ha d homM hroot hproper).coord c).induced f ()) := by
  classical
  let ht := full_edge_transitive homM
  let F := family H P M ha d homM hroot hproper
  let : Finite (Participating H P M d) := Finite.of_injective Subtype.val Subtype.val_injective
  let : Fintype (Participating H P M d) := Fintype.ofFinite _
  let : ∀ c, Finite ((F.palette c).Colour () ()) := fun c =>
    finite_colours (cut H P M ha d c homM hroot hproper) ht
  have hn (c : Participating H P M d) : ∃ a b : F.carrier c, a ≠ b := by
    obtain ⟨a,b,hab⟩ := (cut H P M ha d c homM hroot hproper).proper
    exact ⟨Quotient.mk _ a,Quotient.mk _ b,fun h => hab (Quotient.exact h)⟩
  let hfree := StandardNonhard.obstructionFree hnoM homM
  have hs (c : Participating H P M d) : Coordinate.NoFiniteSections (F.palette c) :=
    noFiniteSections (cut H P M ha d c homM hroot hproper) ht hfree
      (BinarySections.pointAlign_of_homogeneous homM c.val)
  rcases F.recurrent_common_or_obstruction homM (Finset.univ.toList)
      (fun c _ => hn c) (fun c _ => hs c)
      (fun c _ => recurrent H P M ha d c homM hroot hproper (hret c)) with h | h
  · obtain ⟨f,hf,hcan,hi⟩ := h
    exact ⟨f,hf,hcan,fun c => hi c (by simp)⟩
  · exact (hfree.noNAE h).elim

include ha homM hroot hproper hnoM in
/-- The intersection of all feasible parent equality patterns is attained
    on the actual homogeneous selected projection. -/
theorem least_partition
    (hret : ∀ c : Participating H P M d, ∀ a b : M.Point c.val,
      ¬ Read H P M d ⟨c.val,a⟩ ⟨c.val,b⟩ →
      Returns (fun x y : M.Point c.val => M.colour c.val c.val x y = M.colour c.val c.val a b))
    (N : FiniteListNetwork M.palette) {I : Type v}
    (pick : I → Participating H P M d) (node : ∀ i, N.Var (pick i).val)
    (is : List I) (hall : ∀ i, i ∈ is) (base : N.Solution) :
    ∃ a : N.Solution, ∀ j l,
      Read H P M d ⟨(pick j).val,a.val _ (node j)⟩ ⟨(pick l).val,a.val _ (node l)⟩ ↔
      ∀ b : N.Solution, Read H P M d ⟨(pick j).val,b.val _ (node j)⟩ ⟨(pick l).val,b.val _ (node l)⟩ := by
  obtain ⟨f,hf,_,hi⟩ := common_injection H P M ha d homM hroot hproper hnoM hret
  let R := parentReadout H P M ha d homM hroot hproper
  obtain ⟨a,hleast⟩ := R.least_partition N pick node (full_edge_transitive homM) hf (fun j => hi (pick j)) is hall base
  refine ⟨a,fun j l => ?_⟩
  have he (b : N.Solution) : R.parentValue N pick node b j = R.parentValue N pick node b l ↔
      Read H P M d ⟨(pick j).val,b.val _ (node j)⟩ ⟨(pick l).val,b.val _ (node l)⟩ :=
    owner_eq H P M ha d _ _
  exact (he a).symm.trans ((hleast j l).trans (forall_congr' he))

end Orbital

end NspFormalization.ProjectedParentInjection
