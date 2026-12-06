import NspFormalization.RankOrderReadout
import NspFormalization.PrimitiveOrdered

namespace NspFormalization.RankOrdered
open CutGeometry TopCuts RankTransversal AgeExtensionSchedule TransversalAge
open TransversalRecurrence PrimitiveForks PrimitiveAcyclicOrder OrderedRootActions Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {s : S}
variable {E H : Setoid (X s)}

/-- The actual fine diversity colours of this rank, not unused palette names. -/
def RankColour (E H : Setoid (X s)) (p : A.Colour s s) : Prop :=
  ∃ x y : X s, A.colour s s x y = p ∧ H.r x y ∧ ¬ E.r x y

theorem rank_ne_id {p : A.Colour s s} (hr : RankColour E H p) : p ≠ A.identity s := by
  rintro rfl
  obtain ⟨x,y,hxy,_,he⟩ := hr
  exact he (((A.identity_iff _ _ _).mp hxy) ▸ E.iseqv.refl x)

/-- The selected upper class has an actual ordered transversal and an
    actual owner order, with fine forward triangles and no returns. -/
structure Data (h : Adjacent (A := A) E H) (o : X s) where
  M : Model.{0,v,0} (language (palette h.upper o) ())
  order : LinearOrder (M.Point ())
  age : ExactAge (lowerCut h.upper o E) M
  orderReads : @OrderReads Unit M.Point M.palette () order
  free : @Free (M.Point ()) order (RankOrderReadout.self M)
  ownerOrder : LinearOrder (Quotient (lowerCut h.upper o E))
  owner_lt : ∀ a b : Point h.upper o,
    @LT.lt _ ownerOrder.toLT (Quotient.mk (lowerCut h.upper o E) a)
      (Quotient.mk (lowerCut h.upper o E) b) ↔
    @RankOrderReadout.Read Unit _ (palette h.upper o) () (lowerCut h.upper o E) M order a b
  dense : @DenselyOrdered _ ownerOrder.toLT
  noMin : @NoMinOrder _ ownerOrder.toLT
  noMax : @NoMaxOrder _ ownerOrder.toLT
  realized : ∀ p : A.Colour s s, p ≠ A.identity s →
    (RankColour E H p ↔ ∃ x y : M.Point (), M.colour () () x y = p)
  acyclic : ∀ p : A.Colour s s, RankColour E H p →
    ¬ Returns (fun a b : X s => A.colour s s a b = p)

section Native
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (h : Adjacent (A := A) E H) (o : X s)
include hn hh hno

/-- Every actual rank with an acyclic fine colour is freely ordered on
    its owner quotient in every selected upper class. No order premise
    is needed in the ambient template or in its quotient. -/
theorem ordered_rank (floor : AboveFloor A s E) (p : A.Colour s s)
    (hr : RankColour E H p) (ha : ¬ Returns (fun a b : X s => A.colour s s a b = p)) :
    Nonempty (Data h o) := by
  obtain ⟨M,hAge,hcount,hinf,hhM,hnM,hnoM,hprim,hreal,hreturn⟩ :=
    exists_rank_transversal hn hh hno h o floor
  let B := palette h.upper o
  let F := lowerCut h.upper o E
  let P := RankOrderReadout.self M
  let : Countable (M.Point ()) := hcount
  let : Infinite (M.Point ()) := hinf
  let : ∀ t u : Unit, Finite (M.palette.Colour t u) := fun _ _ => inferInstanceAs (Finite (A.Colour s s))
  let : ∀ t u : Unit, Finite (P.Colour t u) := fun _ _ => inferInstanceAs (Finite (A.Colour s s))
  have hnP : ∀ I : Unit → Type v, TriangleNormal P I := StandardSortFactors.self_normal hnM
  have hhP : ∀ I : Unit → Type v, ExtendsFiniteIsomorphisms P I := StandardSortFactors.self_homogeneous hhM
  have hnoP : ¬ NPHard (StandardNetwork.encoding P) (StandardNetwork.problem P) :=
    StandardSortFactors.self_nonhard (Infinite.natEmbedding (M.Point ()) 0) hnoM
  have hpP : Primitive P := hprim
  have hrP : SelfSquares.Occurs (A := P) (s := ()) p := (hreal p (rank_ne_id hr)).mp hr
  have haP : Acyclic (A := P) p := by
    intro x hw
    exact ha ((hreturn p hr).mpr ⟨x,hw⟩)
  obtain ⟨O,_,ho,hf⟩ := PrimitiveOrdered.ordered_of_acyclic hnP hhP hnoP hpP p hrP haP
  let : LinearOrder (M.Point ()) := O
  let : ∀ t : Unit, Countable ((chart h.upper).Point (Quotient.mk H o) t) := fun _ =>
    Function.Injective.countable Subtype.val_injective
  let : Infinite (Point h.upper o) := class_infinite hh hno h o floor
  let : ∀ t u : Unit, Finite (B.Colour t u) := fun _ _ => inferInstanceAs (Finite (A.Colour s s))
  have htop : IsTop B () F := lower_top hh h o
  obtain ⟨Q,hq,hd,hmin,hmax⟩ := RankOrderReadout.native_quotient_order
    (A := B) (s := ()) (E := F) (M := M)
    (class_normal hn hh o h.upper) (class_homogeneous hh o h.upper)
    (class_nonhard hh hno o h.upper) htop.invariant (top_above_floor htop)
    htop.proper ho hAge hf
  refine ⟨⟨M,O,hAge,ho,hf,Q,hq,hd,hmin,hmax,hreal,?_⟩⟩
  intro q hq hret
  exact RankOrderReadout.no_returns (M := M) ho q ((hreal q (rank_ne_id hq)).mp hq)
    (rank_ne_id hq) ((hreturn q hq).mp hret)

end Native

section Readout
variable {h : Adjacent (A := A) E H} {o : X s}

/-- The actual forward fine palette of the certificate. -/
def Data.Forward (D : Data h o) (p : A.Colour s s) : Prop :=
  @PrimitiveAcyclicOrder.Forward (D.M.Point ()) (RankOrderReadout.self D.M) D.order p

theorem Data.forward_rank (D : Data h o) {p : A.Colour s s} (hp : D.Forward p) :
    RankColour E H p := by
  let : LinearOrder (D.M.Point ()) := D.order
  exact (D.realized p (PrimitiveAcyclicOrder.forward_ne_id hp)).mpr
    (PrimitiveAcyclicOrder.forward_realized hp)

/-- Insert a real point of the selected class with two prescribed forward
    spokes between fixed representatives of distinct ordered owners. -/
theorem Data.between (D : Data h o)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    {x y : Point h.upper o}
    (hxy : @LT.lt _ D.ownerOrder.toLT (Quotient.mk (lowerCut h.upper o E) x)
      (Quotient.mk (lowerCut h.upper o E) y))
    {p q : A.Colour s s} (hp : D.Forward p) (hq : D.Forward q) :
    ∃ z : Point h.upper o, (palette h.upper o).colour () () x z = p ∧
      (palette h.upper o).colour () () z y = q ∧
      @LT.lt _ D.ownerOrder.toLT (Quotient.mk (lowerCut h.upper o E) x)
        (Quotient.mk (lowerCut h.upper o E) z) ∧
      @LT.lt _ D.ownerOrder.toLT (Quotient.mk (lowerCut h.upper o E) z)
        (Quotient.mk (lowerCut h.upper o E) y) := by
  let : LinearOrder (D.M.Point ()) := D.order
  have ha := ModuleFreeInjection.pair_align
    (StandardSortFactors.self_homogeneous (s := ()) (class_homogeneous hh o h.upper))
  obtain ⟨z,hxz,hzy,hp',hq'⟩ := RankOrderReadout.between D.orderReads D.age D.free
    (lower_invariant h.upper o h.lower) ha ((D.owner_lt x y).mp hxy) p q hp hq
  exact ⟨z,hp',hq',(D.owner_lt x z).mpr hxz,(D.owner_lt z y).mpr hzy⟩

end Readout
end NspFormalization.RankOrdered
