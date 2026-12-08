import NspFormalization.FineTableMinorityGlobal
import NspFormalization.NativeInactiveSites
import NspFormalization.RootedOwnerOrbits

namespace NspFormalization.FineOrbitFinitePartitions
noncomputable section
open BinaryExtraction FineTableRowAggregation FineTableMinorityGlobal
open FineTableAffineFibres RootedSquares RootedCuts OrderPlacement CutGeometry
open NativeBottomFamily Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section General
universe u w z
variable {T : Type u} {U : Type w} {G : Type z}

/-- The quotient of a pulled-back equivalence embeds into the original quotient. -/
theorem finite_comap (f : T → U) (E : Setoid U) (h : Finite (Quotient E)) :
    Finite (Quotient (Setoid.comap f E)) := by
  let _ := h
  let q : Quotient (Setoid.comap f E) → Quotient E := Quotient.map f (fun _ _ h => h)
  apply Finite.of_injective q
  intro a b h
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      exact Quotient.sound (Quotient.exact (s := E) h)

/-- Every finite quotient of the upper action is already covered by any
    one fibre, if the lower action has no finite partition. -/
theorem quotient_fibre_surjective (act : G → T → T) (base : G → U → U)
    (inv : G → G) (hinv' : ∀ g x, act g (act (inv g) x) = x)
    (binv : ∀ g x, base (inv g) (base g x) = x)
    (p : T → U) (hp : ∀ g x, p (act g x) = base g (p x))
    (hbase : NoFinitePartition base) (E : Setoid T) (hE : Invariant act E)
    (hfin : Finite (Quotient E)) (a : U) :
    Function.Surjective (fun x : {x : T // p x = a} => Quotient.mk E x.val) := by
  classical
  let _ := hfin
  let profile (a : U) : Set (Quotient E) := {q | ∃ x : T, p x = a ∧ Quotient.mk E x = q}
  let D := Setoid.ker profile
  have dfin : Finite (Quotient D) := by
    let f : Quotient D → Set (Quotient E) := Quotient.lift profile (fun _ _ h => h)
    apply Finite.of_injective f
    intro a b h
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b => exact Quotient.sound h
  have dinv : Invariant base D := by
    intro g x y h
    change profile x = profile y at h
    change profile (base g x) = profile (base g y)
    have transfer (x y : U) (he : profile x = profile y) (q : Quotient E)
        (hq : q ∈ profile (base g x)) : q ∈ profile (base g y) := by
      obtain ⟨z,hz,hq⟩ := hq
      have hpz : p (act (inv g) z) = x := by rw [hp,hz,binv]
      have hm : Quotient.mk E (act (inv g) z) ∈ profile x := ⟨_,hpz,rfl⟩
      rw [he] at hm
      obtain ⟨w,hw,hwz⟩ := hm
      have rel := hE g w (act (inv g) z) (Quotient.exact hwz)
      rw [hinv'] at rel
      exact ⟨act g w,by rw [hp,hw],(Quotient.sound rel).trans hq⟩
    apply Set.Subset.antisymm
    · intro q hq; exact transfer x y h q hq
    · intro q hq; exact transfer y x h.symm q hq
  intro q
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective q
  have he := hbase D dinv dfin (p x) a
  change profile (p x) = profile a at he
  have hm : Quotient.mk E x ∈ profile (p x) := ⟨x,rfl,rfl⟩
  rw [he] at hm
  obtain ⟨y,hy,hyx⟩ := hm
  exact ⟨⟨y,hy⟩,hyx⟩
end General

variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hn : ∀ J : S → Type v, TriangleNormal A J)
variable (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

omit [∀ s, Countable (X s)] in
include hh hno in
/-- The unary action of each infinite real sort has no finite partition. -/
theorem unary_no_finite (s : S) [Infinite (X s)] :
    NoFinitePartition (fun a : Relabelling A => a.forward s) := by
  intro E hE hfin x y
  have inv : ColourInvariant (A.colour s s) E := by
    intro a b c d he
    obtain ⟨g,_,hg⟩ := full_edge_transitive hh s s (a,b) (c,d) he
    obtain ⟨g',_,hg'⟩ := full_edge_transitive hh s s (c,d) (a,b) he.symm
    constructor
    · intro hr
      have h := hE g a b hr
      change E.r (g.forward s a) (g.forward s b) at h
      rwa [show g.forward s a = c from congrArg Prod.fst hg,
        show g.forward s b = d from congrArg Prod.snd hg] at h
    · intro hr
      have h := hE g' c d hr
      change E.r (g'.forward s c) (g'.forward s d) at h
      rwa [show g'.forward s c = a from congrArg Prod.fst hg',
        show g'.forward s d = b from congrArg Prod.snd hg'] at h
  by_contra he
  exact (not_finite_iff_infinite.mpr (TopCuts.proper_quotient_infinite
    (StandardNonhard.obstructionFree hno hh) (BinarySections.pointAlign_of_homogeneous hh s)
    E inv ⟨x,y,he⟩)) hfin

variable {J : S → Type v} (g : Assignment J X) (hJ : FiniteFamily J)
variable {t : S} {o : X t}

include hn hh hno hJ in
/-- A finite invariant quotient of a real rooted type identifies every
    pair with distinct bottom values. -/
theorem root_external_identified [Infinite (X t)] (D : Data A t)
    (E : Setoid (Root (A := A) g o)) (hE : RootInvariant g E) (hfin : Finite (Quotient E))
    (x y : Root (A := A) g o) (hne : ¬ D.cut.r x.val y.val) : E.r x y := by
  classical
  let _ := hfin
  have inv := colour_invariant_of_rootInvariant g hJ hh hE
  by_contra he
  let n := Nat.card (Quotient E) + 1
  obtain ⟨f,hf⟩ := RootedOwnerOrbits.lines_outside hn hh hno D.cut D.floor x.val y.val hne n
  have hy : SameRoot (A := A) g y.val x.val := fun r j => (y.property r j).trans (x.property r j).symm
  obtain ⟨z,hz,hcol⟩ := RootedCopy.rooted_line g x.val y.val hy hJ hn hh f hf
  let test (i : Fin n) : Root (A := A) g o := ⟨z i,fun r j => (hz i r j).trans (x.property r j)⟩
  let q (i : Fin n) : Quotient E := Quotient.mk E (test i)
  have inj : Function.Injective q := by
    intro i j h
    have rel := Quotient.exact (s := E) h
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · exact he ((inv (test i) (test j) x y (hcol _ _ hlt)).mp rel)
    · exact he ((inv (test j) (test i) x y (hcol _ _ hlt)).mp (E.iseqv.symm rel))
  have hcard := Nat.card_le_card_of_injective q inj
  rw [Nat.card_fin] at hcard
  exact Nat.not_succ_le_self _ hcard

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
/-- Bottom classes of an infinite real sort have at most two elements. -/
theorem bottom_cover (D : Data A t) [Infinite (X t)] (x : X t) :
    ∃ y : X t, ∀ z, D.cut.r x z → z = x ∨ z = y := by
  rcases D.bottom (inferInstance : Infinite (X t)) with h | ⟨h,_⟩
  · obtain ⟨y,_,_,hy⟩ := h x
    exact ⟨y,hy⟩
  · exact ⟨x,fun z hz => Or.inl ((h x z).mp hz).symm⟩

include hn hh hno hJ in
theorem rooted_infinite_trivial [Infinite (X t)] (D : Data A t)
    [Infinite (Root (A := A) g o)] (E : Setoid (Root (A := A) g o))
    (hE : RootInvariant g E) (hfin : Finite (Quotient E)) : ∀ x y, E.r x y := by
  intro x y
  have hz : ∃ z : Root (A := A) g o, ¬ D.cut.r x.val z.val := by
    by_contra h
    push Not at h
    obtain ⟨a,ha⟩ := bottom_cover D x.val
    classical
    let code (z : Root (A := A) g o) : Bool := decide (z.val = x.val)
    have inj : Function.Injective code := by
      intro b c he
      rcases ha b.val (h b) with hb | hb <;> rcases ha c.val (h c) with hc | hc
      · exact Subtype.ext (hb.trans hc.symm)
      · by_cases ax : a = x.val
        · exact Subtype.ext (hb.trans (hc.trans ax).symm)
        · simp [code,hb,hc,ax] at he
      · by_cases ax : a = x.val
        · exact Subtype.ext ((hb.trans ax).trans hc.symm)
        · simp [code,hb,hc,ax] at he
      · exact Subtype.ext (hb.trans hc.symm)
    exact Infinite.not_finite (Finite.of_injective code inj)
  by_cases h : D.cut.r x.val y.val
  · obtain ⟨z,hz⟩ := hz
    have hyz : ¬ D.cut.r y.val z.val := fun he => hz (D.cut.iseqv.trans h he)
    exact E.iseqv.trans (root_external_identified hn hh hno g hJ D E hE hfin x z hz)
      (E.iseqv.symm (root_external_identified hn hh hno g hJ D E hE hfin y z hyz))
  · exact root_external_identified hn hh hno g hJ D E hE hfin x y h

include hn hh hno hJ in
/-- A finite rooted type lies inside a single actual bottom packet. -/
theorem rooted_finite_bottom [Infinite (X t)] (D : Data A t)
    [Finite (Root (A := A) g o)] (x y : Root (A := A) g o) : D.cut.r x.val y.val := by
  by_contra h
  let E : Setoid (Root (A := A) g o) := Setoid.ker id
  have inv : RootInvariant g E := by
    intro a b e _ c d hc hd he
    have hab : a = b := he
    subst b
    exact Subtype.ext (hc.symm.trans hd)
  have fin : Finite (Quotient E) := Finite.of_surjective _ Quotient.mk_surjective
  have he := root_external_identified hn hh hno g hJ D E inv fin x y h
  have he' : x = y := he
  exact h (he' ▸ D.cut.iseqv.refl x.val)

section Edges
variable {s t : S} {c : A.Colour s t}

abbrev RightRoot (e : FineEdge s t c) := Root (A := A) (unaryAssignment e.val.1) e.val.2

/-- The actual rooted one-point type is exactly a fibre of the fine-edge orbit. -/
def rootEdge (e : FineEdge s t c) (x : RightRoot e) : FineEdge s t c :=
  ⟨(e.val.1,x.val),(x.property s ⟨⟨rfl⟩⟩).trans e.property⟩

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
theorem rootEdge_injective (e : FineEdge s t c) : Function.Injective (rootEdge e) := by
  intro x y he
  exact Subtype.ext (congrArg (fun z : FineEdge s t c => z.val.2) he)

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
theorem rootEdge_fibre (e d : FineEdge s t c) (h : d.val.1 = e.val.1) :
    ∃ x : RightRoot e, rootEdge e x = d := by
  have hc : A.colour s t e.val.1 d.val.2 = A.colour s t e.val.1 e.val.2 := by
    calc
      A.colour s t e.val.1 d.val.2 = c := by rw [← h]; exact d.property
      _ = _ := e.property.symm
  let x : RightRoot e := ⟨d.val.2,by
    rintro r ⟨⟨hr⟩⟩
    subst r
    exact hc⟩
  exact ⟨x,Subtype.ext (Prod.ext h.symm rfl)⟩

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
theorem rootEdge_move (e : FineEdge s t c) (g : Relabelling A)
    (h : g.forward s e.val.1 = e.val.1) (x y : RightRoot e)
    (hy : g.forward t x.val = y.val) : moveEdge g (rootEdge e x) = rootEdge e y := by
  apply Subtype.ext
  exact Prod.ext h hy

omit [∀ s, Countable (X s)] in
include hh hno in
theorem edge_quotient_surj [Infinite (X s)] (e : FineEdge s t c)
    (E : Setoid (FineEdge s t c)) (hE : Invariant moveEdge E) (hfin : Finite (Quotient E)) :
    Function.Surjective (fun x : RightRoot e => Quotient.mk E (rootEdge e x)) := by
  have surj := quotient_fibre_surjective (act := (moveEdge (A := A) (c := c)))
    (base := fun a : Relabelling A => a.forward s) (inv := fun a => a⁻¹)
    (fun a z => Subtype.ext (Prod.ext (a.forward_backward s z.val.1) (a.forward_backward t z.val.2)))
    (fun a z => a.backward_forward s z) (fun z => z.val.1) (fun _ _ => rfl)
    (unary_no_finite hh hno s) E hE hfin e.val.1
  intro q
  obtain ⟨d,hd⟩ := surj q
  obtain ⟨x,hx⟩ := rootEdge_fibre e d.val d.property
  exact ⟨x,by change Quotient.mk E (rootEdge e x) = q; rw [hx]; exact hd⟩

include hn hh hno in
/-- An infinite rooted fibre suffices to discharge the whole fine-orbit
    finite-partition premise; no owner-slice primitivity is assumed. -/
theorem edge_infinite_root [Infinite (X s)] [Infinite (X t)] (e : FineEdge s t c)
    [Infinite (RightRoot e)] : NoFinitePartition (moveEdge (A := A) (c := c)) := by
  intro E hE hfin x y
  let K := Setoid.comap (rootEdge e) E
  have inv : RootInvariant (unaryAssignment e.val.1) K := by
    intro a b g hg d f hd hf he
    change E.r (rootEdge e a) (rootEdge e b) at he
    change E.r (rootEdge e d) (rootEdge e f)
    have fix : g.forward s e.val.1 = e.val.1 := hg s ⟨⟨rfl⟩⟩
    have rel := hE g _ _ he
    rw [rootEdge_move e g fix a d hd,rootEdge_move e g fix b f hf] at rel
    exact rel
  have triv := rooted_infinite_trivial hn hh hno (unaryAssignment e.val.1)
    (refSlot_finite s) (chooseData t hh hno) K inv (finite_comap _ E hfin)
  obtain ⟨a,ha⟩ := edge_quotient_surj hh hno e E hE hfin (Quotient.mk E x)
  obtain ⟨b,hb⟩ := edge_quotient_surj hh hno e E hE hfin (Quotient.mk E y)
  have he : E.r (rootEdge e a) (rootEdge e b) := triv a b
  exact Quotient.exact (ha.symm.trans ((Quotient.sound he).trans hb))

omit [∀ s, Countable (X s)] in
include hh hno in
/-- A singleton rooted fibre also suffices, even if the other endpoint
    lies in a packet. -/
theorem edge_singleton_root [Infinite (X s)] (e : FineEdge s t c)
    [Subsingleton (RightRoot e)] : NoFinitePartition (moveEdge (A := A) (c := c)) := by
  intro E hE hfin x y
  obtain ⟨a,ha⟩ := edge_quotient_surj hh hno e E hE hfin (Quotient.mk E x)
  obtain ⟨b,hb⟩ := edge_quotient_surj hh hno e E hE hfin (Quotient.mk E y)
  rw [Subsingleton.elim a b] at ha
  exact Quotient.exact (ha.symm.trans hb)

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
def reverseEdge (e : FineEdge s t c) : FineEdge t s (A.converse s t c) :=
  ⟨(e.val.2,e.val.1),(A.colour_converse _ _ _ _).trans (congrArg _ e.property)⟩

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
def reverseEquiv (e : FineEdge s t c) : FineEdge s t c ≃ FineEdge t s (A.converse s t c) where
  toFun := reverseEdge
  invFun d := ⟨(d.val.2,d.val.1),by
    change A.colour s t d.val.2 d.val.1 = c
    rw [A.colour_converse t s d.val.1 d.val.2]
    change A.converse t s (colour A d.val) = c
    rw [d.property]
    calc
      A.converse t s (A.converse s t c) = A.converse t s (A.colour t s e.val.2 e.val.1) := congrArg (A.converse t s) (reverseEdge e).property.symm
      _ = c := (A.colour_converse t s e.val.2 e.val.1).symm.trans e.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
theorem reverseEquiv_move (e x : FineEdge s t c) (g : Relabelling A) :
    reverseEquiv e (moveEdge g x) = moveEdge g (reverseEquiv e x) := Subtype.ext rfl

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
theorem reverse_no_finite (e : FineEdge s t c)
    (h : NoFinitePartition (moveEdge (A := A) (c := A.converse s t c))) :
    NoFinitePartition (moveEdge (A := A) (c := c)) := by
  intro E hE hfin x y
  let D := Setoid.comap (reverseEquiv e).symm E
  have inv : Invariant moveEdge D := by
    intro g a b h
    change E.r ((reverseEquiv e).symm a) ((reverseEquiv e).symm b) at h
    change E.r ((reverseEquiv e).symm (moveEdge g a)) ((reverseEquiv e).symm (moveEdge g b))
    have eq (z : FineEdge t s (A.converse s t c)) :
        (reverseEquiv e).symm (moveEdge g z) = moveEdge g ((reverseEquiv e).symm z) := by
      apply (reverseEquiv e).injective
      rw [Equiv.apply_symm_apply,reverseEquiv_move,Equiv.apply_symm_apply]
    rw [eq,eq]
    exact hE _ _ _ h
  have hr := h D inv (finite_comap _ E hfin) (reverseEquiv e x) (reverseEquiv e y)
  change E.r ((reverseEquiv e).symm (reverseEquiv e x)) ((reverseEquiv e).symm (reverseEquiv e y)) at hr
  simpa only [Equiv.symm_apply_apply] using hr

end Edges

section WordGeometry
omit [∀ s, Countable (X s)] in
include hh hno in
/-- Realizability of three distinct colours excludes finite endpoint sorts.
    Mixed finite/infinite palettes are constant; two finite sorts have
    at most two realized colours, by alignment over one fixed endpoint. -/
theorem word_infinite_sorts (W : FineWord A 3) (hd : Function.Injective W.letters)
    (r : Row W) : Infinite (X W.s) ∧ Infinite (X W.t) := by
  classical
  let ht := full_edge_transitive hh
  let hneq : W.letters 0 ≠ W.letters 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (hd h)
  let _ : Nonempty (X W.s) := ⟨(r.val 0).1⟩
  let _ : Nonempty (X W.t) := ⟨(r.val 0).2⟩
  by_cases hs : Finite (X W.s)
  · let _ := hs
    by_cases htf : Finite (X W.t)
    · let _ := htf
      have over (i : Fin 3) : ∃ y : X W.t, A.colour W.s W.t (r.val 0).1 y = W.letters i := by
        obtain ⟨g,hg⟩ := ParityNetworks.point_transitive ht W.s (r.val i).1 (r.val 0).1
        exact ⟨g.forward W.t (r.val i).2,by rw [← hg,g.preserves]; exact r.property i⟩
      choose b hb using over
      have inj : Function.Injective b := by
        intro i j he
        apply hd
        rw [← hb i,← hb j,he]
      rcases StandardNonhard.finite_no_three hno hh W.t (b 0) (b 1) (b 2) with h | h | h
      · exact ((by decide : (0 : Fin 3) ≠ 1) (inj h)).elim
      · exact ((by decide : (0 : Fin 3) ≠ 2) (inj h)).elim
      · exact ((by decide : (1 : Fin 3) ≠ 2) (inj h)).elim
    · let _ := not_finite_iff_infinite.mp htf
      exact (hneq ((r.property 0).symm.trans ((FiniteSortDetachment.mixed_constant_converse
        (StandardNonhard.detachmentFree hno hh) ht W.s W.t (r.val 0).1 (r.val 1).1
        (r.val 0).2 (r.val 1).2).trans (r.property 1)))).elim
  · let _ := not_finite_iff_infinite.mp hs
    refine ⟨inferInstance,?_⟩
    by_contra ht'
    let _ := not_infinite_iff_finite.mp ht'
    exact hneq ((r.property 0).symm.trans ((StandardNonhard.mixed_constant hno hh W.s W.t
      (r.val 0).1 (r.val 1).1 (r.val 0).2 (r.val 1).2).trans (r.property 1)))

end WordGeometry

section BadRoot
variable {s t : S} {c : A.Colour s t}
variable [Infinite (X s)] [Infinite (X t)]

include hn hh hno in
/-- Any failure of finite-partition triviality forces the full two-point
    bottom packet as each rooted fibre. In particular identity bottoms,
    one-point fibres and all infinite fibres have been eliminated. -/
theorem bad_right_root (e : FineEdge s t c)
    (hbad : ¬ NoFinitePartition (moveEdge (A := A) (c := c))) :
    PacketSwaps.TwoPointClasses (chooseData t hh hno).cut ∧
      (∀ y : X t, A.colour s t e.val.1 y = c ↔ (chooseData t hh hno).cut.r e.val.2 y) := by
  classical
  let D := chooseData t hh hno
  have hfin : Finite (RightRoot e) := by
    by_contra hf
    let _ := not_finite_iff_infinite.mp hf
    exact hbad (edge_infinite_root hn hh hno e)
  let _ := hfin
  have hns : ¬ Subsingleton (RightRoot e) := by
    intro hs
    let _ := hs
    exact hbad (edge_singleton_root hh hno e)
  let o : RightRoot e := ⟨e.val.2,fun _ _ => rfl⟩
  obtain ⟨z,hz⟩ : ∃ z : RightRoot e, z ≠ o := by
    by_contra h
    push Not at h
    exact hns ⟨fun a b => (h a).trans (h b).symm⟩
  have zb : D.cut.r e.val.2 z.val := rooted_finite_bottom hn hh hno (unaryAssignment e.val.1)
    (refSlot_finite s) D o z
  have zne : z.val ≠ e.val.2 := fun h => hz (Subtype.ext h)
  have two : PacketSwaps.TwoPointClasses D.cut := by
    rcases D.bottom (inferInstance : Infinite (X t)) with h | ⟨h,_⟩
    · exact h
    · exact (zne ((h _ _).mp zb).symm).elim
  refine ⟨two,fun y => ⟨?_,?_⟩⟩
  · intro hy
    let p : RightRoot e := ⟨y,by
      rintro u ⟨⟨he⟩⟩
      subst u
      exact hy.trans e.property.symm⟩
    exact rooted_finite_bottom hn hh hno (unaryAssignment e.val.1) (refSlot_finite s) D o p
  · intro hy
    obtain ⟨m,_,_,hm⟩ := two e.val.2
    have zm := (hm z.val zb).resolve_left zne
    rcases hm y hy with h | h
    · rw [h]; exact e.property
    · rw [h,← zm]
      exact (z.property s ⟨⟨rfl⟩⟩).trans e.property

include hn hh hno in
theorem bad_left_root (e : FineEdge s t c)
    (hbad : ¬ NoFinitePartition (moveEdge (A := A) (c := c))) :
    PacketSwaps.TwoPointClasses (chooseData s hh hno).cut ∧
      (∀ x : X s, A.colour s t x e.val.2 = c ↔ (chooseData s hh hno).cut.r e.val.1 x) := by
  have hbad' : ¬ NoFinitePartition (moveEdge (A := A) (c := A.converse s t c)) :=
    fun h => hbad (reverse_no_finite e h)
  obtain ⟨htwo,hroot⟩ := bad_right_root hn hh hno (reverseEdge e) hbad'
  refine ⟨htwo,fun x => ⟨?_,?_⟩⟩
  · intro hx
    apply (hroot x).mp
    change A.colour t s e.val.2 x = A.converse s t c
    rw [A.colour_converse,hx]
  · intro hx
    have h := (hroot x).mpr hx
    change A.colour t s e.val.2 x = A.converse s t c at h
    calc
      A.colour s t x e.val.2 = A.converse t s (A.colour t s e.val.2 x) := A.colour_converse _ _ _ _
      _ = A.converse t s (A.converse s t c) := congrArg _ h
      _ = A.converse t s (A.colour t s e.val.2 e.val.1) := congrArg _ (reverseEdge e).property.symm
      _ = c := (A.colour_converse t s e.val.2 e.val.1).symm.trans e.property

include hn hh hno in
/-- A failure is an inactive orbital matching two-point bottom fibres
    bijectively at the owner level. The conclusion is on all real points. -/
theorem bad_orbit_packets (e : FineEdge s t c)
    (hbad : ¬ NoFinitePartition (moveEdge (A := A) (c := c))) :
    PacketSwaps.TwoPointClasses (chooseData s hh hno).cut ∧
    PacketSwaps.TwoPointClasses (chooseData t hh hno).cut ∧
    (∀ d : FineEdge s t c,
      (∀ x : X s, A.colour s t x d.val.2 = c ↔ (chooseData s hh hno).cut.r d.val.1 x) ∧
      (∀ y : X t, A.colour s t d.val.1 y = c ↔ (chooseData t hh hno).cut.r d.val.2 y)) := by
  exact ⟨(bad_left_root hn hh hno e hbad).1,(bad_right_root hn hh hno e hbad).1,
    fun d => ⟨(bad_left_root hn hh hno d hbad).2,(bad_right_root hn hh hno d hbad).2⟩⟩

end BadRoot

section Remaining
variable {s t : S} {c : A.Colour s t}
variable [Infinite (X s)] [Infinite (X t)]

include hn hh hno in
/-- A nontrivial finite quotient of an actual fine edge orbit has exactly
    two classes. Moreover every rooted two-point fibre separates them. -/
theorem nontrivial_quotient_two (e : FineEdge s t c) (E : Setoid (FineEdge s t c))
    (hE : Invariant moveEdge E) (hfin : Finite (Quotient E))
    (hbad : ∃ a b, ¬ E.r a b) : Nat.card (Quotient E) = 2 := by
  classical
  let D := chooseData t hh hno
  have bad : ¬ NoFinitePartition (moveEdge (A := A) (c := c)) := by
    rintro h
    obtain ⟨a,b,he⟩ := hbad
    exact he (h E hE hfin a b)
  obtain ⟨two,root⟩ := bad_right_root hn hh hno e bad
  obtain ⟨m,hm,hmne,cover⟩ := two e.val.2
  let q0 := Quotient.mk E e
  let d : FineEdge s t c := ⟨(e.val.1,m),(root m).mpr hm⟩
  let q1 := Quotient.mk E d
  let q (b : Bool) : Quotient E := if b then q1 else q0
  have surj : Function.Surjective q := by
    intro z
    obtain ⟨x,hx⟩ := edge_quotient_surj hh hno e E hE hfin z
    have hb : D.cut.r e.val.2 x.val := (root x.val).mp ((x.property s ⟨⟨rfl⟩⟩).trans e.property)
    rcases cover x.val hb with hx' | hx'
    · have h : rootEdge e x = e := Subtype.ext (Prod.ext rfl hx')
      exact ⟨false,by change q0 = z; change Quotient.mk E (rootEdge e x) = z at hx; rw [h] at hx; exact hx⟩
    · have h : rootEdge e x = d := Subtype.ext (Prod.ext rfl hx')
      exact ⟨true,by change q1 = z; change Quotient.mk E (rootEdge e x) = z at hx; rw [h] at hx; exact hx⟩
  have neq : q0 ≠ q1 := by
    intro he
    obtain ⟨a,b,hab⟩ := hbad
    obtain ⟨x,hx⟩ := surj (Quotient.mk E a)
    obtain ⟨y,hy⟩ := surj (Quotient.mk E b)
    apply hab
    apply Quotient.exact
    rw [← hx,← hy]
    cases x <;> cases y <;> simp [q,he]
  have inj : Function.Injective q := by
    intro x y he
    cases x <;> cases y
    · rfl
    · exact (neq he).elim
    · exact (neq he.symm).elim
    · rfl
  exact (Nat.card_congr (Equiv.ofBijective q ⟨inj,surj⟩).symm).trans (by simp [Nat.card_eq_fintype_card])

end Remaining

/-- The only remaining finite-quotient obligation: an orbital whose two
    rooted fibres are full matching packets, in two infinite real sorts. -/
def PairedPacketFinite (A : Palette.{0,v,0} S X) (D : ∀ t, Data A t) : Prop :=
  ∀ (s t : S), Infinite (X s) → Infinite (X t) →
    ∀ c : A.Colour s t, Nonempty (FineEdge s t c) →
    PacketSwaps.TwoPointClasses (D s).cut → PacketSwaps.TwoPointClasses (D t).cut →
    (∀ d : FineEdge s t c,
      (∀ x : X s, A.colour s t x d.val.2 = c ↔ (D s).cut.r d.val.1 x) ∧
      (∀ y : X t, A.colour s t d.val.1 y = c ↔ (D t).cut.r d.val.2 y)) →
    NoFinitePartition (moveEdge (A := A) (c := c))

include hn hh hno in
/-- Reduction of the original word-space premise to the precise paired
    finite-rooted exception. All finite-sort and infinite-slice cases
    are discharged by native nonhardness. -/
theorem noFiniteWords_of_paired
    (h : PairedPacketFinite A (fun t => chooseData t hh hno)) : NoFiniteWords A := by
  apply noFiniteWords_of_edges
  intro W hd hr i
  obtain ⟨r⟩ := hr
  have hinf := word_infinite_sorts hh hno W hd r
  let _ := hinf.1
  let _ := hinf.2
  by_contra hb
  let e := edgeAt W r i
  obtain ⟨hs,ht,hroot⟩ := bad_orbit_packets hn hh hno e hb
  exact hb (h W.s W.t hinf.1 hinf.2 (W.letters i) ⟨e⟩ hs ht hroot)

end
end NspFormalization.FineOrbitFinitePartitions
