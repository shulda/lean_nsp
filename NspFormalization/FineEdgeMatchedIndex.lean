import NspFormalization.FinePacketCrossEdit
import NspFormalization.FineEdgeFiniteEndpoint

namespace NspFormalization.FineEdgeMatchedIndex
noncomputable section
open BinaryExtraction FineOrbitIndex FineTableRowAggregation FineTableMinorityGlobal FineTableAffineFibres
open OrbitAvoidance CoordinateForest CutGeometry RootedMaps TopCuts
open FineEdgeFiniteEndpoint NativeBottomFamily FinePacketCrossEdit PacketSwaps Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {s t : S} {c : A.Colour s t}
variable (D : ∀ u, Data A u) (hs : Infinite (X s)) (ht : Infinite (X t))
variable (e : FineEdge s t c)

def fineAction : Action (Relabelling A) (FineEdge s t c) where
  act := moveEdge
  one_act _ := Subtype.ext rfl
  mul_act _ _ _ := Subtype.ext rfl

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
include hh in
theorem fine_transitive : Hom.Transitive (fineAction (A := A) (c := c)) := by
  intro a b
  obtain ⟨g,_,hg⟩ := (full_edge_transitive hh) s t a.val b.val (a.property.trans b.property.symm)
  exact ⟨g,Subtype.ext hg⟩

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
theorem point_eq : pointSubgroup (fineAction (A := A) (c := c)) e = pairFix e.val.1 e.val.2 := by
  ext a
  rw [pointSubgroup_mem]
  constructor
  · intro h
    exact ⟨(pointSubgroup_mem _ _ _).mpr (congrArg (fun z : FineEdge s t c => z.val.1) h),
      (pointSubgroup_mem _ _ _).mpr (congrArg (fun z : FineEdge s t c => z.val.2) h)⟩
  · intro h
    exact Subtype.ext (Prod.ext ((pointSubgroup_mem _ _ _).mp h.1) ((pointSubgroup_mem _ _ _).mp h.2))

variable (f : Hom (sortAction A t) ((D s).index hs).action)
variable (k : Hom (sortAction A s) ((D t).index ht).action)
variable (hf : f e.val.2 = Quotient.mk (D s).cut e.val.1)
variable (hk : k e.val.1 = Quotient.mk (D t).cut e.val.2)

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
include hh hf in
theorem left_read (d : FineEdge s t c) : f d.val.2 = Quotient.mk (D s).cut d.val.1 := by
  obtain ⟨a,ha⟩ := fine_transitive hh e d
  subst d
  change f ((sortAction A t).act a e.val.2) = ((D s).index hs).action.act a (Quotient.mk (D s).cut e.val.1)
  rw [f.equivariant,hf]

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
include hh hk in
theorem right_read (d : FineEdge s t c) : k d.val.1 = Quotient.mk (D t).cut d.val.2 := by
  obtain ⟨a,ha⟩ := fine_transitive hh e d
  subst d
  change k ((sortAction A s).act a e.val.1) = ((D t).index ht).action.act a (Quotient.mk (D t).cut e.val.2)
  rw [k.equivariant,hk]

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
include hh hf in
/-- A nontrivial left rooted fibre, whose bottom is read from the right,
    consists of the entire two-point bottom packet at every edge. -/
theorem full_left (hne : ∃ d : FineEdge s t c, d.val.2 = e.val.2 ∧ d.val.1 ≠ e.val.1) :
    TwoPointClasses (D s).cut ∧ ∀ d : FineEdge s t c, ∀ x : X s,
      A.colour s t x d.val.2 = c ↔ (D s).cut.r d.val.1 x := by
  obtain ⟨d,hd,hne⟩ := hne
  have he : (D s).cut.r e.val.1 d.val.1 := Quotient.exact (hf.symm.trans (hd ▸ left_read hh D hs e f hf d))
  have two : TwoPointClasses (D s).cut := by
    rcases (D s).bottom hs with h | ⟨h,_⟩
    · exact h
    · exact (hne ((h _ _).mp he).symm).elim
  refine ⟨two,?_⟩
  intro z x
  constructor
  · intro hx
    let z' : FineEdge s t c := ⟨(x,z.val.2),hx⟩
    exact Quotient.exact ((left_read hh D hs e f hf z).symm.trans (left_read hh D hs e f hf z'))
  · intro hx
    obtain ⟨a,ha⟩ := fine_transitive hh e z
    let w := moveEdge a d
    have hw : w.val.2 = z.val.2 := by
      rw [← ha]; exact congrArg (a.forward t) hd
    have hwn : w.val.1 ≠ z.val.1 := by
      rw [← ha]
      intro he
      change a.forward s d.val.1 = a.forward s e.val.1 at he
      exact hne (by simpa only [a.backward_forward] using congrArg (a.backward s) he)
    have hb : (D s).cut.r z.val.1 w.val.1 := Quotient.exact
      ((left_read hh D hs e f hf z).symm.trans (hw ▸ left_read hh D hs e f hf w))
    obtain ⟨m,_,_,hm⟩ := two z.val.1
    have hwm := (hm w.val.1 hb).resolve_left hwn
    rcases hm x hx with h | h
    · rw [h]; exact z.property
    · rw [h,← hwm,← hw]; exact w.property

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
include hh hk in
theorem full_right (hne : ∃ d : FineEdge s t c, d.val.1 = e.val.1 ∧ d.val.2 ≠ e.val.2) :
    TwoPointClasses (D t).cut ∧ ∀ d : FineEdge s t c, ∀ y : X t,
      A.colour s t d.val.1 y = c ↔ (D t).cut.r d.val.2 y := by
  obtain ⟨d,hd,hne⟩ := hne
  have he : (D t).cut.r e.val.2 d.val.2 := Quotient.exact (hk.symm.trans (hd ▸ right_read hh D ht e k hk d))
  have two : TwoPointClasses (D t).cut := by
    rcases (D t).bottom ht with h | ⟨h,_⟩
    · exact h
    · exact (hne ((h _ _).mp he).symm).elim
  refine ⟨two,?_⟩
  intro z y
  constructor
  · intro hy
    let z' : FineEdge s t c := ⟨(z.val.1,y),hy⟩
    exact Quotient.exact ((right_read hh D ht e k hk z).symm.trans (right_read hh D ht e k hk z'))
  · intro hy
    obtain ⟨a,ha⟩ := fine_transitive hh e z
    let w := moveEdge a d
    have hw : w.val.1 = z.val.1 := by
      rw [← ha]; exact congrArg (a.forward s) hd
    have hwn : w.val.2 ≠ z.val.2 := by
      rw [← ha]
      intro he
      change a.forward t d.val.2 = a.forward t e.val.2 at he
      exact hne (by simpa only [a.backward_forward] using congrArg (a.backward t) he)
    have hb : (D t).cut.r z.val.2 w.val.2 := Quotient.exact
      ((right_read hh D ht e k hk z).symm.trans (hw ▸ right_read hh D ht e k hk w))
    obtain ⟨m,_,_,hm⟩ := two z.val.2
    have hwm := (hm w.val.2 hb).resolve_left hwn
    rcases hm y hy with h | h
    · rw [h]; exact z.property
    · rw [h,← hwm,← hw]; exact w.property


omit [∀ s, Countable (X s)] in
include hn hh hno hf hk in
/-- For mutually readable bottoms, an overgroup of the two-endpoint fixer
    with infinite endpoint orbit contains a full unary point stabilizer.
    The two-point phase case uses the three-site packet edit. -/
theorem matched_unary (K : Subgroup (Relabelling A)) (hK : pairFix e.val.1 e.val.2 ≤ K)
    (hInf : Infinite ((sortAction A s).Orbit (asData K) e.val.1)) :
    pointSubgroup (sortAction A s) e.val.1 ≤ K ∨ pointSubgroup (sortAction A t) e.val.2 ≤ K := by
  classical
  by_contra hb
  have badLeft : ¬ pointSubgroup (sortAction A t) e.val.2 ≤ K := fun h => hb (Or.inr h)
  have badRight : ¬ pointSubgroup (sortAction A s) e.val.1 ≤ K := fun h => hb (Or.inl h)
  obtain ⟨g,hg,hgn⟩ : ∃ g : Relabelling A, g ∈ pointSubgroup (sortAction A t) e.val.2 ∧ g ∉ K := by
    by_contra h
    apply badLeft
    intro a ha
    by_contra h'
    exact h ⟨a,ha,h'⟩
  obtain ⟨j,hj,hjn⟩ : ∃ j : Relabelling A, j ∈ pointSubgroup (sortAction A s) e.val.1 ∧ j ∉ K := by
    by_contra h
    apply badRight
    intro a ha
    by_contra h'
    exact h ⟨a,ha,h'⟩
  let T := fineAction (A := A) (c := c)
  have htrans := fine_transitive (c := c) hh
  have pK : pointSubgroup T e ≤ K := by rw [point_eq]; exact hK
  let E := subgroupSetoid T htrans e K
  have inv : Invariant moveEdge E := subgroupSetoid_invariant T htrans e K pK
  have read (a : Relabelling A) : E.r e (T.act a e) ↔ a ∈ K := by
    simpa only [E,T.one_act,inv_one,one_mul] using subgroupSetoid_iff T htrans e K pK 1 a
  have gl : (T.act g e).val.2 = e.val.2 := (pointSubgroup_mem _ _ _).mp hg
  have gr : (T.act j e).val.1 = e.val.1 := (pointSubgroup_mem _ _ _).mp hj
  have hleft : (T.act g e).val.1 ≠ e.val.1 := fun h => hgn (hK ⟨(pointSubgroup_mem _ _ _).mpr h,hg⟩)
  have hright : (T.act j e).val.2 ≠ e.val.2 := fun h => hjn (hK ⟨hj,(pointSubgroup_mem _ _ _).mpr h⟩)
  obtain ⟨twoS,rootS⟩ := full_left hh D hs e f hf ⟨T.act g e,gl,hleft⟩
  obtain ⟨twoT,rootT⟩ := full_right hh D ht e k hk ⟨T.act j e,gr,hright⟩
  let root (d : FineEdge s t c) := And.intro (rootS d) (rootT d)
  have leftBad (d : FineEdge s t c) : ¬ E.r (flipLeft D twoS root d) d := by
    intro h
    obtain ⟨a,ha⟩ := htrans e d
    let w := T.act a (T.act g e)
    have hw : w.val.2 = d.val.2 := by rw [← ha]; exact congrArg (a.forward t) gl
    have rel : E.r d w := by
      rcases left_fibre_cover D twoS root d w hw with he | he
      · rw [he]
      · rw [he]; exact E.symm h
    have hr := inv a⁻¹ d w rel
    change E.r (T.act a⁻¹ d) (T.act a⁻¹ w) at hr
    rw [← ha,show w = T.act a (T.act g e) from rfl,T.inv_act,T.inv_act] at hr
    exact hgn ((read g).mp hr)
  have rightBad (d : FineEdge s t c) : ¬ E.r d (flipRight D twoT root d) := by
    intro h
    obtain ⟨a,ha⟩ := htrans e d
    let w := T.act a (T.act j e)
    have hw : w.val.1 = d.val.1 := by rw [← ha]; exact congrArg (a.forward s) gr
    have rel : E.r d w := by
      rcases right_fibre_cover D twoT root d w hw with he | he
      · rw [he]
      · rw [he]; exact h
    have hr := inv a⁻¹ d w rel
    change E.r (T.act a⁻¹ d) (T.act a⁻¹ w) at hr
    rw [← ha,show w = T.act a (T.act j e) from rfl,T.inv_act,T.inv_act] at hr
    exact hjn ((read j).mp hr)
  let B := (D s).index hs
  let O := B.action.Orbit (asData K) (Quotient.mk (D s).cut e.val.1)
  have infO : Infinite O := by
    apply not_finite_iff_infinite.mp
    intro h
    exact hInf.not_finite ((HierarchicalBottomAlgebraicity.bottom_orbit_iff (D s) hs (asData K) e.val.1).mpr h)
  let _ := infO
  let q (i : Fin 3) : O := Infinite.natEmbedding O i.val
  have iq : Function.Injective q := fun _ _ he => Fin.ext ((Infinite.natEmbedding O).injective he)
  have choice (i : Fin 3) := (q i).property
  choose a ha hq using choice
  let d (i : Fin 3) := T.act (a i) e
  have sepS (i j : Fin 3) (hne : i ≠ j) : ¬ (D s).cut.r (d i).val.1 (d j).val.1 := by
    intro h
    apply hne
    apply iq
    apply Subtype.ext
    rw [← hq i,← hq j]
    exact Quotient.sound h
  have sepT (i j : Fin 3) (hne : i ≠ j) : ¬ (D t).cut.r (d i).val.2 (d j).val.2 :=
    separated_right D root (d i) (d j) (sepS i j hne)
  have rel (i j : Fin 3) : E.r (d i) (d j) :=
    (subgroupSetoid_iff T htrans e K pK (a i) (a j)).mpr (K.mul_mem (K.inv_mem (ha i)) (ha j))
  exact three_site_contradiction D twoS twoT root hn hh (StandardNonhard.obstructionFree hno hh).noNAE
    E inv hs d sepS sepT (rel 0 1) (rel 1 2) (leftBad (d 0)) (rightBad (d 2))

end
end NspFormalization.FineEdgeMatchedIndex
