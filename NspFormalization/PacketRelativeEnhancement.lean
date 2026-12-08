import NspFormalization.PacketPinAlignment
import NspFormalization.RelativeArityCompactness

namespace NspFormalization.PacketRelativeEnhancement
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open TernaryObstructionTransport CanonicalCutOperations ActualCutForest
open CoordinateCharts CutGeometry PacketSwaps PacketStateTransport
open RelativeKernelGlobalization NativeBottomFamily FinitaryOwnerTransport OwnerSupportStabilizers CoordinateForest
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (P : Packet A s) (E : Setoid (X s)) (o : X s)

abbrev coord := identityCoordinate (A := A) s
abbrev carrier := CutClass E o
abbrev palette := classPalette (StandardSortFactors.selfPalette A s) E o
abbrev clone := classClone (coord (A := A) (s := s)) E o
abbrev localWord : Word (palette (A := A) (s := s) E o) :=
  classWord E o (word P o).first (word P o).second (word P o).distinct

local notation "Q" => coord (A := A) (s := s)
local notation "C" => carrier E o
local notation "L" => clone (A := A) (s := s) E o
local notation "p" => word P o
local notation "w" => localWord P E o
local notation "K" => unrestrictedClone A

/-- Forget only the class-membership proofs, retaining the actual real edge. -/
def forgetSite (z : Domain w) : Domain p :=
  ⟨(z.val.1.val,z.val.2.val),z.property⟩

theorem forget_state (z : Domain w) : state (forgetSite P E o z) = state z := by
  apply bitColour_injective p
  rw [← bitColour_state p (forgetSite P E o z)]
  exact bitColour_state w z

/-- The selected real input of the identity coordinate agrees on the real
    value itself, not just on a quotient class. -/
theorem real_agreement {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (g : Operation (fun _ : Unit => C) n) (x : Fin n → C)
    (ha : ((Q).classChart E o).Agrees (realInput Q E o x) f g) :
    f s (fun i => (x i).val) = (g () x).val := by
  have he := realInput_agrees Q E o x hf g ha
  exact (((Q).induced_eq hf (fun i => (x i).val))).symm.trans he

/-- A relative test and its forgotten real test have identical pin
    semantics whenever the two real input tuples have been realized. -/
theorem hits_of_agrees {f : Operation X 3} (hf : ListPreserving A f)
    (g : Operation (fun _ : Unit => C) 3) (b : BooleanTerms.Op (Fin 3)) (z : Triple w)
    (hl : ((Q).classChart E o).Agrees (realInput Q E o (fun i => (z i).val.1)) f g)
    (hr : ((Q).classChart E o).Agrees (realInput Q E o (fun i => (z i).val.2)) f g) :
    Hits p b f (fun i => forgetSite P E o (z i)) ↔ Hits w b g z := by
  have he := real_agreement (A := A) E o hf g (fun i => (z i).val.1) hl
  have hd := real_agreement (A := A) E o hf g (fun i => (z i).val.2) hr
  change A.colour s s (f s (fun i => (z i).val.1.val)) (f s (fun i => (z i).val.2.val)) =
    bitColour p (b (fun i => state (forgetSite P E o (z i)))) ↔
    A.colour s s (g () (fun i => (z i).val.1)).val (g () (fun i => (z i).val.2)).val =
    bitColour w (b (fun i => state (z i)))
  rw [he,hd,show (fun i => state (forgetSite P E o (z i))) = (fun i => state (z i)) from
    funext (fun i => forget_state P E o (z i))]
  rfl

variable (hE : ColourInvariant (A.colour s s) E)

abbrev restrictOp {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (hpin : Pins (pairAssignment.{0,v,v} (o,o)) f) := (Q).classInduced E o hf hE o rfl hpin

theorem restrict_allowed {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (hpin : Pins (pairAssignment.{0,v,v} (o,o)) f) :
    (L).allowed n (restrictOp E o hE hf hpin) := (Q).class_local E o hf hE o rfl hpin

theorem restrict_hits {f : Operation X 3} (hf : ListPreserving A f)
    (hpin : Pins (pairAssignment.{0,v,v} (o,o)) f) (b : BooleanTerms.Op (Fin 3)) (z : Triple w) :
    Hits w b (restrictOp E o hE hf hpin) z ↔ Hits p b f (fun i => forgetSite P E o (z i)) :=
  (hits_of_agrees P E o hf _ b z ((Q).class_agrees E o hf hE o rfl hpin _)
    ((Q).class_agrees E o hf hE o rfl hpin _)).symm

theorem restrict_output {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (hpin : Pins (pairAssignment.{0,v,v} (o,o)) f) (x : Fin n → C) :
    (restrictOp E o hE hf hpin () x).val = f s (fun i => (x i).val) :=
  (Q).induced_eq hf _

/-- Finitely many relative pins have a single actual ambient witness. -/
theorem finite_witness (b : BooleanTerms.Op (Fin 3)) (M : Finset (Triple w))
    (h : Feasible w L b M) :
    ∃ (f : Operation X 3), ListPreserving A f ∧
      ∀ z ∈ M, Hits p b f (fun i => forgetSite P E o (z i)) := by
  classical
  obtain ⟨g,hg,hout⟩ := h
  let left (z : Triple w) := realInput Q E o (fun i => (z i).val.1)
  let right (z : Triple w) := realInput Q E o (fun i => (z i).val.2)
  let ps := M.toList.flatMap (fun z => [left z,right z])
  obtain ⟨f,hf,ha⟩ := hg ps
  refine ⟨f,hf,?_⟩
  intro z hz
  have hl : left z ∈ ps := List.mem_flatMap.mpr ⟨z,Finset.mem_toList.mpr hz,by simp⟩
  have hr : right z ∈ ps := List.mem_flatMap.mpr ⟨z,Finset.mem_toList.mpr hz,by simp⟩
  exact (hits_of_agrees P E o hf g b z (ha _ hl) (ha _ hr)).mpr (hout z hz)

/-- Enhance the finite ambient witness and normalize its real diagonal.
    Normalization leaves the prescribed colour and all cut injections intact. -/
theorem enhanced_witness (ht : (full A).EdgeTransitive)
    {j : Operation X 2} (hj : ListPreserving A j)
    (hpj : PacketPinAlignment.ProjectsFirst K p j hj)
    (hi : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) j))
    (b : BooleanTerms.Op (Fin 3)) (M : Finset (Triple w)) (h : Feasible w L b M) :
    ∃ (f : Operation X 3) (hf : ListPreserving A f)
      (hpin : Pins (pairAssignment.{0,v,v} (o,o)) f),
      (∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f)) ∧
      ∀ z ∈ M, Hits w b (restrictOp E o hE hf hpin) z := by
  obtain ⟨f,hf,hbits⟩ := finite_witness P E o b M h
  let f' := enhance j 2 f
  have hf' : ListPreserving A f' := enhance_preserves hj 2 hf
  obtain ⟨a,ha⟩ := RelativeArityCompactness.normalize ht o f'
  let F := postcompose a f'
  have hF : ListPreserving A F := postcompose_preserves a hf'
  refine ⟨F,hF,ha,?_,?_⟩
  · intro k
    exact postcompose_cut_injective (pick k.val) a (enhance_injective_on_kind hj 2 f k (hi k))
  · intro z hz
    apply (restrict_hits P E o hE hF ha b z).mpr
    apply hits_post p b a
    exact (PacketPinAlignment.enhance_hits K p hj hpj hf b (fun i => forgetSite P E o (z i))).mpr (hbits z hz)

variable [∀ t r, Finite (A.Colour t r)]

include hE in
/-- Cancellation is performed on the original invariant cut, not on a
    possibly coarser kernel of the chosen relative witness. -/
theorem pair_alignment (D : Setoid (X s)) (hD : ColourInvariant (A.colour s s) D)
    (hfloor : TopCuts.AboveFloor A s D) (hproper : TopCuts.Proper D)
    (hiD : Infinite (Quotient D)) (ht : (full A).EdgeTransitive) (hfree : CutChain.ObstructionFree A)
    (hread : ∀ x y : Domain w,
      (∀ a : FinitarySiteTransport.Action L,
        (kernel L w).r (act L w a x) x ↔ (kernel L w).r (act L w a y) y) →
        D.r x.val.1.val y.val.1.val)
    (htrans : (FinitaryImplications.binary L).EdgeTransitive)
    (hp : Nonempty (Test w)) (hr : Recurrent L w)
    (U : FinitaryImplications.Witness L w (opposite w))
    (V : FinitaryImplications.Witness L (opposite w) w)
    {j : Operation X 2} (hj : ListPreserving A j)
    (hpj : PacketPinAlignment.ProjectsFirst K p j hj)
    (hi : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) j))
    (b : BooleanTerms.Op (Fin 3)) [DecidableEq (Triple w)]
    (M : Finset (Triple w)) (hM : MinimalBad w L b M)
    (t u : Triple w) (htM : t ∈ M) (huM : u ∈ M) (hne : t ≠ u) :
    ∀ i, D.r (t i).val.1.val (u i).val.1.val := by
  obtain ⟨f,hf,hpin,hfi,hrest⟩ := enhanced_witness P E o hE ht hj hpj hi b (M.erase u) (hM.erased u huM)
  let g := restrictOp E o hE hf hpin
  let hg := restrict_allowed E o hE hf hpin
  have hm := matched_deletion w L b M hM t u htM huM hne htrans hp hr U V g hg hrest
  have hout := hread (op L w g hg t) (op L w g hg u) hm
  change D.r ((g () (fun i => (t i).val.1)).val) ((g () (fun i => (u i).val.1)).val) at hout
  rw [restrict_output E o hE hf hpin,restrict_output E o hE hf hpin] at hout
  let c := PacketPinAlignment.cutIndex p D hD hfloor hproper
  have hfc := PacketPinAlignment.injective_at_cut ht hfree c hiD hf hfi
  have he : induced c f (fun i => Quotient.mk c.cut (t i).val.1.val) =
      induced c f (fun i => Quotient.mk c.cut (u i).val.1.val) :=
    (induced_eq c hf (fun i => (t i).val.1.val)).trans
      ((Quotient.sound hout).trans (induced_eq c hf (fun i => (u i).val.1.val)).symm)
  intro i
  exact Quotient.exact (s := D) (congrFun (hfc he) i)

/-- Alignment of a finite relative family on an actual smaller real cut. -/
def Aligned (D : Setoid (X s)) (M : Finset (Triple w)) (t : Triple w) : Prop :=
  ∀ z ∈ M, ∀ i, D.r (z i).val.1.val (t i).val.1.val

include hE in
theorem family_alignment (D : Setoid (X s)) (hD : ColourInvariant (A.colour s s) D)
    (hfloor : TopCuts.AboveFloor A s D) (hproper : TopCuts.Proper D)
    (hiD : Infinite (Quotient D)) (ht : (full A).EdgeTransitive) (hfree : CutChain.ObstructionFree A)
    (hread : ∀ x y : Domain w,
      (∀ a : FinitarySiteTransport.Action L,
        (kernel L w).r (act L w a x) x ↔ (kernel L w).r (act L w a y) y) →
        D.r x.val.1.val y.val.1.val)
    (htrans : (FinitaryImplications.binary L).EdgeTransitive)
    (hp : Nonempty (Test w)) (hr : Recurrent L w)
    (U : FinitaryImplications.Witness L w (opposite w))
    (V : FinitaryImplications.Witness L (opposite w) w)
    {j : Operation X 2} (hj : ListPreserving A j)
    (hpj : PacketPinAlignment.ProjectsFirst K p j hj)
    (hi : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) j))
    (b : BooleanTerms.Op (Fin 3)) [DecidableEq (Triple w)]
    (M : Finset (Triple w)) (hM : MinimalBad w L b M) (t : Triple w) (htM : t ∈ M) :
    Aligned P E o D M t := by
  intro z hz
  by_cases h : z = t
  · subst z
    exact fun _ => D.iseqv.refl _
  · exact pair_alignment P E o hE D hD hfloor hproper hiD ht hfree hread htrans hp hr U V
      hj hpj hi b M hM z t hz htM h

end
end NspFormalization.PacketRelativeEnhancement

namespace NspFormalization.PacketRelativeEnhancement
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open TernaryObstructionTransport CanonicalCutOperations ActualCutForest
open CoordinateCharts CutGeometry PacketSwaps PacketStateTransport
open RelativeKernelGlobalization NativeBottomFamily FinitaryOwnerTransport OwnerSupportStabilizers CoordinateForest
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (P : Packet A s) (o : X s)
local notation "p" => word P o
local notation "K" => unrestrictedClone A

/-- A class rule is one actual ambient operation, normalized at the real
    root, with the required table on all internal tests of that class. -/
def ClassRule (E : Setoid (X s)) (b : BooleanTerms.Op (Fin 3)) : Prop :=
  ∃ (f : Operation X 3), ListPreserving A f ∧ Pins (pairAssignment.{0,v,v} (o,o)) f ∧
    ∀ z : Triple p, (∀ i, E.r o (z i).val.1) → Hits p b f z

/-- Each real equality/mate edge belongs to one packet. -/
theorem edge_packet (z : Domain p) : (packetCut P).r z.val.1 z.val.2 := by
  rcases z.property with h | h
  · exact Or.inl ((A.identity_iff _ _ _).mp h).symm
  · exact Or.inr ((P.reads _ _).mp h)

/-- Read a real site inside a class as an actual relative site. -/
def localSite (E : Setoid (X s)) (hfloor : Refines (packetCut P) E) (z : Domain p)
    (hz : E.r o z.val.1) : Domain (localWord P E o) :=
  ⟨(⟨z.val.1,hz⟩,⟨z.val.2,E.iseqv.trans hz (hfloor _ _ (edge_packet P o z))⟩),z.property⟩

@[simp] theorem forget_localSite (E : Setoid (X s)) (hfloor : Refines (packetCut P) E)
    (z : Domain p) (hz : E.r o z.val.1) :
    forgetSite P E o (localSite P o E hfloor z hz) = z := rfl

variable (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
local notation "Q" => coord (A := A) (s := s)
local notation "L" => clone (A := A) (s := s) E o
local notation "w" => localWord P E o

include hE in
/-- Translate an aligned family into the class of a single smaller root.
    Only finite pins are transported; the witness is an actual normalized
    ambient operation restricted to the parent class. -/
theorem realize_aligned (ht : (full A).EdgeTransitive)
    (D : Setoid (X s)) (hD : ColourInvariant (A.colour s s) D)
    (b : BooleanTerms.Op (Fin 3)) (M : Finset (Triple w)) (t : Triple w)
    (hal : Aligned P E o D M t) (hlocal : ClassRule P o D b) : Feasible w L b M := by
  obtain ⟨f,hf,_,hbits⟩ := hlocal
  have hmoves (x : X s) : ∃ a : Relabelling A, a.forward s x = o := sort_transitive ht s x o
  choose a ha using hmoves
  let k (i : Fin 3) : FinitarySiteTransport.Action K := ⟨a (t i).val.1.val,trivial⟩
  let f' := RelativeFamilyPins.movedOp K f k
  have hf' : ListPreserving A f' := RelativeFamilyPins.moved_allowed K hf k
  obtain ⟨c,hc⟩ := RelativeArityCompactness.normalize ht o f'
  let F := postcompose c f'
  have hF : ListPreserving A F := postcompose_preserves c hf'
  refine ⟨restrictOp E o hE hF hc,restrict_allowed E o hE hF hc,?_⟩
  intro z hz
  apply (restrict_hits P E o hE hF hc b z).mpr
  apply hits_post p b c
  let zz : Triple p := fun i => forgetSite P E o (z i)
  let z' : Triple p := fun i => act K p (k i) (zz i)
  have hinside (i : Fin 3) : D.r o (z' i).val.1 := by
    have he := (hD _ _ _ _ ((k i).val.preserves s s (t i).val.1.val (z i).val.1.val)).mpr
      (D.iseqv.symm (hal z hz i))
    change D.r ((a (t i).val.1.val).forward s (t i).val.1.val)
      ((a (t i).val.1.val).forward s (z i).val.1.val) at he
    rw [ha] at he
    exact he
  have hb := (hits_iff p K b hf z').mp (hbits z' hinside)
  apply (hits_iff p K b hf' zz).mpr
  rw [RelativeFamilyPins.moved_output K p hf k zz]
  refine hb.trans ?_
  unfold desired
  congr 1
  funext i
  exact act_state K p (k i) (zz i)

variable [∀ t r, Finite (A.Colour t r)]

include hE in
/-- All finite pin solutions in the actual relative clone compactify to
    one actual ambient operation with the class rule. -/
theorem class_rule_of_finite [Countable S] [∀ r, Countable (X r)]
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hfloor : Refines (packetCut P) E) (b : BooleanTerms.Op (Fin 3))
    (hsat : ∀ M : Finset (Triple w), Feasible w L b M) : ClassRule P o E b := by
  classical
  obtain ⟨f,hf,hpin,hbits⟩ := RelativeArityCompactness.global_ternary Q E o (p).first (p).second (p).distinct
    hh hE o rfl b hsat
  refine ⟨f,hf,hpin,?_⟩
  intro z hz
  let zz : Triple w := fun i => localSite P o E hfloor (z i) (hz i)
  have hb := (restrict_hits P E o hE hf hpin b zz).mp (hbits zz)
  exact hb

include hE in
/-- Refute every minimal bad family by descent to a known class rule. -/
theorem class_rule_of_alignment [Countable S] [∀ r, Countable (X r)]
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hfloor : Refines (packetCut P) E) (D : Setoid (X s))
    (hD : ColourInvariant (A.colour s s) D) (b : BooleanTerms.Op (Fin 3))
    (hb : BooleanTerms.Idempotent b) (hlocal : ClassRule P o D b)
    (hal : ∀ [DecidableEq (Triple w)] (M : Finset (Triple w)), MinimalBad w L b M →
      ∀ t ∈ M, Aligned P E o D M t) : ClassRule P o E b := by
  apply class_rule_of_finite P o E hE hh hfloor b
  classical
  intro M
  by_contra hn
  obtain ⟨N,_,hN⟩ := exists_minimal w L b M hn
  obtain ⟨t,ht,_,_,_⟩ := minimal_has_pair w L b N hN hb
  exact hN.bad (realize_aligned P o E hE (full_edge_transitive hh) D hD b N t (hal N hN t ht) hlocal)

end
end NspFormalization.PacketRelativeEnhancement

namespace NspFormalization.PacketRelativeEnhancement
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open TernaryObstructionTransport CanonicalCutOperations ActualCutForest
open CoordinateCharts CutGeometry PacketSwaps PacketStateTransport
open RelativeKernelGlobalization NativeBottomFamily FinitaryOwnerTransport OwnerSupportStabilizers CoordinateForest
open BooleanTerms Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} (P : Packet A s) (o : X s)
local notation "p" => word P o

/-- The actual local minority supplies the class rule at the packet floor. -/
theorem packet_rule [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)]
    [∀ r, Countable (X r)]
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)) :
    ClassRule P o (packetCut P) minority := by
  obtain ⟨f,hpin,hf,hm⟩ := PacketLocalMinority.pinned_minority P o (pairAssignment.{0,v,v} (o,o))
    (pairSlots_finite s s) hh (StandardNonhard.no_nae hno (fun J => relocates_of_homogeneous (J := J) hh))
  refine ⟨f,hf,fun t i => hpin t (.inl i),?_⟩
  intro z hz
  have hy (i : Fin 3) : P.Domain o (z i).val.2 :=
    (packetCut P).iseqv.trans (hz i) (edge_packet P o (z i))
  have he (i : Fin 3) : Bool.xor (PacketLocalMinority.phase o (z i).val.1)
      (PacketLocalMinority.phase o (z i).val.2) = state (z i) := by
    apply bitColour_injective p
    exact (PacketPinAlignment.colour_difference P o (hz i) (hy i)).symm.trans (bitColour_state p (z i))
  change A.colour s s (f s (fun i => (z i).val.1)) (f s (fun i => (z i).val.2)) =
    bitColour p (minority (fun i => state (z i)))
  calc
    _ = bitColour p (minority (fun i => Bool.xor (PacketLocalMinority.phase o (z i).val.1)
          (PacketLocalMinority.phase o (z i).val.2))) :=
        PacketPinAlignment.local_edge_rule P o hm _ _ hz hy
    _ = _ := congrArg (bitColour p) (congrArg minority (funext he))

variable (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
local notation "L" => clone (A := A) (s := s) E o
local notation "w" => localWord P E o

include hE in
/-- A universal statewise kernel reduces the entire class table to the
    local packet rule at one actual root. -/
theorem class_rule_of_universal (hfloor : Refines (packetCut P) E)
    (hker : ∀ x y : Domain w, state x = state y → (kernel L w).r x y)
    (b : BooleanTerms.Op (Fin 3)) (hbase : ClassRule P o (packetCut P) b) : ClassRule P o E b := by
  obtain ⟨f,hf,hpin,hbits⟩ := hbase
  let g := restrictOp E o hE hf hpin
  let hg := restrict_allowed E o hE hf hpin
  let r (a : Bool) : Domain w := localSite P o E hfloor (site P o a o) (E.iseqv.refl o)
  have hr (a : Bool) : state (r a) = a := by
    rw [← forget_state P E o (r a)]
    exact site_state P o a o
  have hlocal (x : Fin 3 → Bool) : Hits w b g (fun i => r (x i)) := by
    apply (restrict_hits P E o hE hf hpin b _).mpr
    exact hbits _ (fun i => (packetCut P).iseqv.refl o)
  have hall := PacketPinAlignment.global_of_universal_kernel L w hker r hr b g hg hlocal
  refine ⟨f,hf,hpin,?_⟩
  intro z hz
  let zz : Triple w := fun i => localSite P o E hfloor (z i) (hz i)
  exact (restrict_hits P E o hE hf hpin b zz).mp (hall zz)

end
end NspFormalization.PacketRelativeEnhancement
