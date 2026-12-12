import NspFormalization.SuccessiveHiddenAlignment
import NspFormalization.RelativeSupportOrbits
import NspFormalization.RelativeArityCompactness
import NspFormalization.RelativeNativeMatch

namespace NspFormalization.RelativeResetDriver
noncomputable section
open BinaryExtraction CutGeometry CoordinateCharts RelativeOperations
open NativeBottomFamily RelativeBottomSites RelativeLowerSlices
open ActualCutForest CanonicalCutOperations Cslib.Complexity OwnerSupportStabilizers FinitaryOwnerTransport
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S}

/-- Both internal colours give an actual external pair, including its
    colour-invariant membership in the higher real cut. -/
theorem internal_pair (D : Data A s) (E : Setoid (X s))
    (hE : ColourInvariant (A.colour s s) E)
    {a b : A.Colour s s}
    (ha : OneSidedSpokes.Internal (A := A) E D.cut a)
    (hb : OneSidedSpokes.Internal (A := A) E D.cut b) (hne : a ≠ b) :
    ∃ p : ExternalPair D, p.first = a ∧ p.second = b ∧
      ∀ z : FineDomain D p, E.r z.val.1 z.val.2 := by
  obtain ⟨x,y,hxy,hx,he⟩ := ha
  obtain ⟨z,w,hzw,hz,he'⟩ := hb
  let p : ExternalPair D := {
    first := a
    second := b
    distinct := hne
    realizedFirst := ⟨x,y,he⟩
    realizedSecond := ⟨z,w,he'⟩
    external := fun u v h => h.elim
      (fun h => fun hv => hx ((D.invariant _ _ _ _ (h.trans he.symm)).mp hv))
      (fun h => fun hv => hz ((D.invariant _ _ _ _ (h.trans he'.symm)).mp hv)) }
  refine ⟨p,rfl,rfl,?_⟩
  intro u
  rcases u.property with h | h
  · exact (hE _ _ _ _ (h.trans he.symm)).mpr hxy
  · exact (hE _ _ _ _ (h.trans he'.symm)).mpr hzw

/-- The exact local output type of one pair's rotation argument. -/
def PairRotation (D : Data A s) (E : Setoid (X s))
    (o : X s) (p : ExternalPair D) : Prop :=
  ∃ d : A.Colour s s, (d = p.first ∨ d = p.second) ∧
    ∃ f : Operation (fun _ : Unit => CutClass (D.higherCut E) (D.coord.value o)) 3,
      (D.coord.classChart (D.higherCut E) (D.coord.value o)).Local (unrestrictedClone A) f ∧
      ∀ x y : Fin 3 → CutClass (D.higherCut E) (D.coord.value o),
        ResetThreeTests.Rotations (ownerFirst D p) (ownerSecond D p)
          (fun i => D.palette.colour () () (x i).val (y i).val) →
        D.palette.colour () () (f () x).val (f () y).val = D.coord.read d

/-- The easy cyclic table has the required output type without any
    appeal to the rigid finite obstruction. -/
theorem easy_pair (D : Data A s) (E : Setoid (X s))
    (o : X s) (p : ExternalPair D)
    (h : RelativeNativeTransport.CyclicTable
      (FinitaryOwnerTransport.classClone D.coord (D.higherCut E) (D.coord.value o))
      (RelativeKernelGlobalization.classWord (D.higherCut E) (D.coord.value o)
        (ownerFirst D p) (ownerSecond D p) (read_distinct D p))) :
    PairRotation D E o p :=
  RelativeNativeTransport.rotations_of_cyclic D p E o h

section Compactness
open TernaryObstructionTransport
variable [Countable S] [∀ t, Countable (X t)] [∀ t r, Finite (A.Colour t r)]
variable (D : Data A s) (E : Setoid (X s)) (o : X s) (p : ExternalPair D)
local notation "H" => Data.higherCut D E
local notation "Q" => Data.coord D
local notation "w" => RelativeKernelGlobalization.classWord (Data.higherCut D E) (Coordinate.value (Data.coord D) o)
    (ownerFirst D p) (ownerSecond D p) (read_distinct D p)
local notation "LC" => FinitaryOwnerTransport.classClone (Data.coord D) (Data.higherCut D E) (Coordinate.value (Data.coord D) o)

/-- A finitely realizable cyclic bit rule gives one genuine ambient
    operation and hence the exact native fine-colour rotation table. -/
theorem finite_pair (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hE : ColourInvariant (A.colour s s) E) (href : Refines D.cut E)
    (b : BooleanTerms.Op (Fin 3)) (hb : BooleanTerms.Idempotent b) (hc : BooleanTerms.Cyclic b)
    [DecidableEq (Triple w)]
    (sat : ∀ M : Finset (Triple w), Feasible w LC b M) :
    PairRotation D E o p := by
  let inv := D.higherCut_invariant E href hE
  obtain ⟨f,hp,hpin,ht⟩ := RelativeArityCompactness.global_ternary Q H (D.coord.value o)
    (ownerFirst D p) (ownerSecond D p) (read_distinct D p) hh inv o rfl b sat
  let g := D.coord.classInduced H (D.coord.value o) hp inv o rfl hpin
  have hg := D.coord.class_local H (D.coord.value o) hp inv o rfl hpin
  apply easy_pair D E o p
  refine ⟨g,hg,b,hb,hc,?_⟩
  intro z
  exact (hits_iff w LC b hg z).mp (ht z)

end Compactness

/-- Internal-pair witnesses give the full native RESET table; repeated
    colours are not an obligation in that table. -/
theorem tables_of_pairs (D : ∀ t, Data A t) (E : Setoid (X s))
    (hE : ColourInvariant (A.colour s s) E) (o : X s)
    (pairs : ∀ p : ExternalPair (D s),
      (∀ z : FineDomain (D s) p, E.r z.val.1 z.val.2) →
      PairRotation (D s) E o p) :
    NativeResetAlignment.RotationTables (fun t => (D t).coord)
      (D s).cut E ((D s).higherCut E) o (unrestrictedClone A) := by
  intro a b ha hb hne
  obtain ⟨p,hp,hq,hw⟩ := internal_pair (D s) E hE ha hb hne
  obtain ⟨d,hd,f,hf,hr⟩ := pairs p hw
  refine ⟨d,?_,f,hf,?_⟩
  · simpa only [hp,hq] using hd
  · intro x y he
    apply hr x y
    simpa only [ownerFirst,ownerSecond,hp,hq] using he

/-- A strict higher cut cannot occur on a finite selected bottom sort. -/
theorem infinite_of_strict (D : Data A s) (E : Setoid (X s))
    (h : ¬ Refines E D.cut) : Infinite (X s) := by
  apply not_finite_iff_infinite.mp
  intro hf
  let : Subsingleton D.carrier := D.small hf
  exact h (fun x y _ => (D.kernel x y).mpr (Subsingleton.elim _ _))

section Height
variable [∀ t r, Finite (A.Colour t r)]
variable (s : S)

/-- The number of realized colours contained in a cut is a finite
    strictly increasing rank for invariant refinements. -/
def cutColours (E : Setoid (X s)) : Finset (A.Colour s s) := by
  classical
  let : Fintype (A.Colour s s) := Fintype.ofFinite _
  exact Finset.univ.filter (fun c => ∃ x y, E.r x y ∧ A.colour s s x y = c)

theorem mem_cutColours (E : Setoid (X s)) (c : A.Colour s s) :
    c ∈ cutColours (A := A) s E ↔ ∃ x y, E.r x y ∧ A.colour s s x y = c := by
  classical
  simp [cutColours]

theorem cutColours_subset {E F : Setoid (X s)} (h : Refines E F) :
    cutColours (A := A) s E ⊆ cutColours (A := A) s F := by
  intro c hc
  obtain ⟨x,y,hxy,he⟩ := (mem_cutColours s E c).mp hc
  exact (mem_cutColours s F c).mpr ⟨x,y,h x y hxy,he⟩

theorem strict_rank {E F : Setoid (X s)}
    (hE : ColourInvariant (A.colour s s) E)
    (h : Refines E F) (hne : ¬ Refines F E) :
    (cutColours (A := A) s E).card < (cutColours (A := A) s F).card := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨cutColours_subset s h,?_⟩
  intro he
  apply hne
  intro x y hf
  have hc : A.colour s s x y ∈ cutColours (A := A) s F :=
    (mem_cutColours s F _).mpr ⟨x,y,hf,rfl⟩
  rw [← he] at hc
  obtain ⟨z,w,hzw,hc⟩ := (mem_cutColours s E _).mp hc
  exact (hE _ _ _ _ hc).mp hzw

/-- Strong induction requires alignment only strictly between the
    selected bottom and the current cut, in the same original sort. -/
theorem height_induction (D : ∀ t, Data A t)
    (step : ∀ (E : Setoid (X s)), ColourInvariant (A.colour s s) E →
      Refines (D s).cut E → ¬ Refines E (D s).cut →
      LowerAlign D E → HiddenSpokeRepresentatives.Aligns A E) :
    ∀ (E : Setoid (X s)), ColourInvariant (A.colour s s) E →
      Refines (D s).cut E → ¬ Refines E (D s).cut →
      HiddenSpokeRepresentatives.Aligns A E := by
  intro E hE href hstrict
  let rank := (cutColours (A := A) s E).card
  have main : ∀ n : Nat, ∀ F : Setoid (X s),
      (cutColours (A := A) s F).card = n →
      ColourInvariant (A.colour s s) F → Refines (D s).cut F →
      ¬ Refines F (D s).cut → HiddenSpokeRepresentatives.Aligns A F := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro F hcard hF hbot hstrictF
      apply step F hF hbot hstrictF
      intro G hG hbotG hstrictG hGF hFG
      have hlt : (cutColours (A := A) s G).card < n := by
        rw [← hcard]
        exact strict_rank s hG hGF hFG
      exact ih _ hlt G rfl hG hbotG hstrictG
  exact main rank E rfl hE href hstrict

end Height

section Actual
variable [∀ t r, Finite (A.Colour t r)] [Finite S] [DecidableEq S]
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hn : ∀ I : S → Type v, TriangleNormal A I)

/-- The sole pair-level input still needed by the strict height step. -/
def PairStep (s : S) (E : Setoid (X s)) : Prop :=
  ∀ (o : X s) (p : ExternalPair (chooseData s hh hno)),
    (∀ z : FineDomain (chooseData s hh hno) p, E.r z.val.1 z.val.2) →
    PairRotation (chooseData s hh hno) E o p

include hn in
/-- One step of native RESET, with the original selected family and
    common canonical injection. -/
theorem reset_of_pairs {f : Operation X 2} (hf : ListPreserving A f) (hc : Canonical A f)
    (hi : ∀ k : InfiniteKind A, Function.Injective (CanonicalCutOperations.induced (pick k.val) f))
    (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (href : Refines (chooseData s hh hno).cut E)
    (hstrict : ¬ Refines E (chooseData s hh hno).cut)
    (pairs : PairStep hh hno s E) : HiddenSpokeRepresentatives.Aligns A E := by
  let : Infinite (X s) := infinite_of_strict (chooseData s hh hno) E hstrict
  let o : X s := Classical.choice (inferInstance : Nonempty (X s))
  exact NativeBottomFamily.reset_of_rotations hh hno hn hf hc hi E hE href hstrict o
    (unrestrictedClone A) (tables_of_pairs (fun t => chooseData t hh hno) E hE o (pairs o))

include hn in
/-- The finite height induction on all original sorts uses only the
    actual pair step under strictly lower alignment. -/
theorem align_all_strict {f : Operation X 2} (hf : ListPreserving A f) (hc : Canonical A f)
    (hi : ∀ k : InfiniteKind A, Function.Injective (CanonicalCutOperations.induced (pick k.val) f))
    (step : ∀ (s : S) (E : Setoid (X s)), ColourInvariant (A.colour s s) E →
      Refines (chooseData s hh hno).cut E → ¬ Refines E (chooseData s hh hno).cut →
      LowerAlign (fun t => chooseData t hh hno) E → PairStep hh hno s E) :
    ∀ (s : S) (E : Setoid (X s)), ColourInvariant (A.colour s s) E →
      Refines (chooseData s hh hno).cut E → ¬ Refines E (chooseData s hh hno).cut →
      HiddenSpokeRepresentatives.Aligns A E := by
  intro s
  apply height_induction s (fun t => chooseData t hh hno)
  intro E hE href hstrict lower
  exact reset_of_pairs hh hno hn hf hc hi E hE href hstrict
    (step s E hE href hstrict lower)

end Actual
section Native
open RelativeKernelGlobalization RelativeSupportOrbits NativeSiteRecurrence
open FinitarySiteTransport FinitaryImplications
variable [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)] [∀ t, Countable (X t)]

/-- The actual pair-level rotation theorem. The rigid finite argument
    is used only after its native common support and projection have
    been derived from the genuine relative dichotomy. -/
theorem native_pair (D : ∀ t, Data A t) (p : ExternalPair (D s))
    (hi : Infinite (X s))
    (ht : (full A).EdgeTransitive) (hfree : CutChain.ObstructionFree A)
    (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (href : Refines (D s).cut E) (o : X s)
    (within : ∀ z : FineDomain (D s) p, E.r z.val.1 z.val.2)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hre : RecurrentRanks A)
    {f : Operation X 2} (hf : ListPreserving A f) (hc : Canonical A f)
    (hforest : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f))
    (lower : LowerAlign D E) :
    PairRotation (D s) E o p := by
  classical
  let : Infinite (X s) := hi
  let r := chooseParent D hi ht hfree E hE href
  have hinj (t : S) : Function.Injective ((D t).coord.induced f ()) :=
    (D t).induced_injective ht hfree hf hforest
  rcases native_support_orbits D p hi ht hfree E hE href r o within hn hh hno hf hc hinj hforest lower hre
    with easy | ⟨rigid,U,V,_,L,common⟩
  · exact easy_pair (D s) E o p easy
  · obtain ⟨j,hj,_,hk,hji,proj⟩ :=
      RelativeNativeTransport.normalized_projecting (D s) p E hE href o hh hf hc hforest rigid
    have hpin : j s (diagonal o) = o :=
      hk s ⟨.inl ⟨rfl⟩⟩
    let H := (D s).higherCut E
    let inv := (D s).higherCut_invariant E href hE
    let word := classWord H ((D s).coord.value o) (ownerFirst (D s) p)
      (ownerSecond (D s) p) (read_distinct (D s) p)
    have hrec : Recurrent (classClone (D s).coord H ((D s).coord.value o)) word :=
      relative_recurrent (D s).coord H inv ((D s).coord.value o) hn hh hno hre word
    obtain ⟨b,hb,hcy,sat⟩ := RelativeNativeMatch.rigid_finite_rule D p hi ht hfree E hE href r L o
      within j hj hpin proj hji common hrec U V hh hno
    exact finite_pair (D s) E o p hh hE href b hb hcy sat

/-- All pair-level rotation tables are obtained under precisely the
    strict lower alignment hypothesis. -/
theorem native_step
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hre : RecurrentRanks A)
    {f : Operation X 2} (hf : ListPreserving A f) (hc : Canonical A f)
    (hforest : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f))
    (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (href : Refines (chooseData s hh hno).cut E)
    (hstrict : ¬ Refines E (chooseData s hh hno).cut)
    (lower : LowerAlign (fun t => chooseData t hh hno) E) :
    PairStep hh hno s E := by
  intro o p within
  exact native_pair (fun t => chooseData t hh hno) p
    (infinite_of_strict (chooseData s hh hno) E hstrict)
    (full_edge_transitive hh) (StandardNonhard.obstructionFree hno hh)
    E hE href o within hn hh hno hre hf hc hforest lower

set_option linter.unusedVariables false in
omit [∀ t, Countable (X t)] in
/-- An actual common injection supplies higher-cut alignment by prescribing
    the spokes from the real grid type. Countability, recurrence, and
    canonicity remain in the interface for compatibility. -/
theorem alignment_of_common [∀ t, Countable (X t)]
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hre : RecurrentRanks A)
    {f : Operation X 2} (hf : ListPreserving A f) (hc : Canonical A f)
    (hforest : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f)) :
    ∀ (s : S) (E : Setoid (X s)), ColourInvariant (A.colour s s) E →
      Refines (chooseData s hh hno).cut E → ¬ Refines E (chooseData s hh hno).cut →
      HiddenSpokeRepresentatives.Aligns A E := by
  intro s E hE href hstrict
  let D := chooseData s hh hno
  exact SuccessiveHiddenAlignment.alignment hn hh D hf
    (D.induced_injective (full_edge_transitive hh) (StandardNonhard.obstructionFree hno hh) hf hforest)
    E hE href hstrict

/-- In the nonhard recurrent-ranks branch, every strict higher cut
    above the selected actual bottom is aligned over all finite real
    frames. No lower or higher alignment premise remains. -/
theorem native_alignment
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hre : RecurrentRanks A) :
    ∀ (s : S) (E : Setoid (X s)), ColourInvariant (A.colour s s) E →
      Refines (chooseData s hh hno).cut E → ¬ Refines E (chooseData s hh hno).cut →
      HiddenSpokeRepresentatives.Aligns A E := by
  intro s E hE href hstrict
  exact SuccessiveHiddenAlignment.native_alignment hn hh hno hre E hE href hstrict

end Native

end
end NspFormalization.RelativeResetDriver
