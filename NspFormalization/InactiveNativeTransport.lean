import NspFormalization.NativeInactiveSites
import NspFormalization.RelativeNativeTransport

namespace NspFormalization.InactiveNativeTransport
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open FinitaryOwnerTransport FinitaryOwnerTransport.Projection OwnerSiteOrbit NativeInactiveSites NativeBottomFamily
open OwnerSupportStabilizers CanonicalCutOperations NativeSiteRecurrence Cslib.Complexity
open RelativeNativeTransport
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable (p : Word A)
local notation "K" => unrestrictedClone A

/-- Reversing the inputs of a genuine binary operation reverses its
    two-site action, including on equal input colours. -/
theorem swapped_state (f : Operation X 2) (hf : ListPreserving A f) (x y : Domain p) :
    state (combine K p (swapped f) (swapped_preserves_list hf) x y) =
      state (combine K p f hf y x) := by
  apply (state_eq _ _).mpr
  exact (combine_colour K p (swapped f) (swapped_preserves_list hf) x y).trans
    ((congrArg (colour A) (applyEdge_swapped f x.val y.val)).trans
      (combine_colour K p f hf y x).symm)

/-- Rigidity of the actual pair permits orientation of any common
    canonical injection to first projection without sacrificing its
    injections on infinite canonical cuts. -/
theorem orient (hp : Nonempty (Test p)) (rigid : ¬ MixedConstant K p)
    {j : Operation X 2} (hj : ListPreserving A j) (hc : Canonical A j)
    (hi : ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) j)) :
    ∃ (f : Operation X 2) (hf : ListPreserving A f), Canonical A f ∧
      FirstChoice K p f hf ∧
      ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f) := by
  obtain ⟨r,hr⟩ := canonical_choices p hj hc hp
  obtain ⟨t,ht⟩ := canonical_choices (opposite p) hj hc (opposite_actual hp)
  rcases choice_table K p j hj r t hr ht with h | h | h
  · exact ⟨j,hj,hc,h,hi⟩
  · refine ⟨swapped j,swapped_preserves_list hj,swapped_canonical hc,?_,
      fun k => swapped_induced_injective hj k (hi k)⟩
    intro x y
    exact (swapped_state p j hj x y).trans (h y x)
  · exact (rigid h).elim

variable {p} (Q : Projection p)

/-- The descended binary operation on the actual owner domain. -/
def ownerCombine (f : Operation X 2) (hf : ListPreserving A f) (x y : Q.Sites) : Q.Sites :=
  siteOp Q f hf (two x y)

theorem ownerCombine_project (f : Operation X 2) (hf : ListPreserving A f) (x y : Domain p) :
    ownerCombine Q f hf (Q.project x) (Q.project y) = Q.project (combine K p f hf x y) := by
  unfold ownerCombine combine
  have he : two (Q.project x) (Q.project y) = fun i => Q.project (two x y i) := by
    funext i; rcases fin2_cases i with rfl | rfl <;> simp only [two_zero,two_one]
  rw [he,siteOp_project]

theorem owner_first (f : Operation X 2) (hf : ListPreserving A f) (h : FirstChoice K p f hf) :
    ∀ x y, Q.siteState K (ownerCombine Q f hf x y) = Q.siteState K x := by
  intro x y
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Quotient.mk_surjective y
  change Q.siteState K (ownerCombine Q f hf (Q.project a) (Q.project b)) = Q.siteState K (Q.project a)
  rw [ownerCombine_project]
  exact h a b

open TransportQuotient in
theorem owner_preserved (f : Operation X 2) (hf : ListPreserving A f)
    (a b x y : Q.Sites) (hab : (Q.siteKernel K).r a b) (hxy : (Q.siteKernel K).r x y) :
    (Q.siteKernel K).r (ownerCombine Q f hf a x) (ownerCombine Q f hf b y) := by
  apply largest_preserved (ops := Q.siteOps K) 2 (siteOp Q f hf) ⟨_,⟨f,hf,rfl⟩,rfl⟩ (two a x) (two b y)
  intro i
  rcases fin2_cases i with rfl | rfl
  · exact hab
  · change (Q.siteKernel K).r (two a x 1) (two b y 1)
    rw [two_one,two_one]
    exact hxy

/-- Realization of both fine colours is enough for the projected state
    map to be onto; no extra owner-homogeneity input. -/
theorem owner_onto (hp : Nonempty (Test p)) : Function.Surjective (Q.siteState K) := by
  obtain ⟨t⟩ := hp
  intro b
  cases b
  · exact ⟨Q.project ⟨t.first,Or.inl t.first_colour⟩,(state_false _).mpr t.first_colour⟩
  · exact ⟨Q.project ⟨t.second,Or.inr t.second_colour⟩,(state_true _).mpr t.second_colour⟩

variable [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)] [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hre : RecurrentRanks A)

include hh in
omit [Finite S] [DecidableEq S] [∀ t r, Finite (A.Colour t r)] [∀ t, Countable (X t)] in
theorem ambient_trans : (binary K).EdgeTransitive := by
  intro r t e d he
  obtain ⟨g,_,hg⟩ := full_edge_transitive hh r t e d he
  exact ⟨g,trivial,hg⟩

include hh in
omit [DecidableEq S] in
theorem ambient_compact : (binary K).ChoiceCompact := by
  intro choice hsat
  have hs : ∀ tests : Finset (AnyTest A), (full A).Feasible choice tests := by
    intro tests
    obtain ⟨f,hf,hs⟩ := hsat tests
    exact ⟨f,(full_allowed f).mpr hf,hs⟩
  obtain ⟨f,hf,h⟩ := full_compact hh choice hs
  exact ⟨f,(full_allowed f).mp hf,h⟩

include hn hh hno hre in
/-- Opposite-state transport comes from actual finitary witnesses and
    native recurrence, and uses the genuine projected largest kernels. -/
theorem native_transport (hp : Nonempty (Test p)) (rigid : ¬ MixedConstant K p)
    (hs : Infinite (X p.s)) (ht : Infinite (X p.t)) :
    ∃ W : FinitaryImplications.Witness K p (opposite p),
      ∃ V : FinitaryImplications.Witness K (opposite p) p,
        OwnerConclusion (P := Q) Q.oppositeProjection W V := by
  let : Infinite (X p.s) := hs
  let : Infinite (X p.t) := ht
  exact Q.rigid_owner_transport K (ambient_compact hh) (ambient_trans hh) hp
    (full_recurrent hn hh hno hre p) (fun f hf _ => rigid_choices K p rigid f hf)

include hh hno hre in
/-- The common canonical injection is obtained natively and oriented on
    both the real and projected domains. -/
theorem native_injection (hp : Nonempty (Test p)) (rigid : ¬ MixedConstant K p) :
    ∃ (f : Operation X 2) (hf : ListPreserving A f), Canonical A f ∧
      FirstChoice K p f hf ∧
      (∀ x y, Q.siteState K (ownerCombine Q f hf x y) = Q.siteState K x) ∧
      ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f) := by
  obtain ⟨j,hj,hc,hi,_⟩ := NativeBottomFamily.common_of_recurrentRanks hh hno hre
  obtain ⟨f,hf,hfc,first,hfi⟩ := orient p hp rigid hj hc hi
  exact ⟨f,hf,hfc,first,owner_first Q f hf first,hfi⟩

include hn hh hno hre in
/-- Either a uniform cyclic table is already present, or both the actual
    projecting injection and the opposite-state transport are available. -/
theorem native_dichotomy (hp : Nonempty (Test p)) (hs : Infinite (X p.s)) (ht : Infinite (X p.t)) :
    CyclicTable K p ∨ (¬ MixedConstant K p ∧
      (∃ (f : Operation X 2) (hf : ListPreserving A f), Canonical A f ∧
        FirstChoice K p f hf ∧
        (∀ x y, Q.siteState K (ownerCombine Q f hf x y) = Q.siteState K x) ∧
        ∀ k : InfiniteKind A, Function.Injective (induced (pick k.val) f)) ∧
      ∃ W : FinitaryImplications.Witness K p (opposite p),
        ∃ V : FinitaryImplications.Witness K (opposite p) p,
          OwnerConclusion (P := Q) Q.oppositeProjection W V) := by
  classical
  by_cases h : MixedConstant K p
  · exact Or.inl (cyclic_of_mixed K p h)
  · exact Or.inr ⟨h,native_injection Q hh hno hre hp h,
      native_transport Q hn hh hno hre hp h hs ht⟩

end
end NspFormalization.InactiveNativeTransport

namespace NspFormalization.InactiveNativeTransport
noncomputable section
open BinaryExtraction RelativeOperations FinitaryImplications FinitarySiteTransport
open FinitaryOwnerTransport FinitaryOwnerTransport.Projection OwnerSiteOrbit
open RelativeNativeTransport TransportQuotient TransportReturns TransportWitnessImage
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {p : Word A} (Q : Projection p)
local notation "K" => unrestrictedClone A

/-- The opposite word changes only the bit, not the underlying edge. -/
theorem opposite_state (x : Domain (opposite p)) :
    state (unoppositeSite p x) = !(state x) := by
  cases h : state x
  · exact (state_true _).mpr ((state_false x).mp h)
  · exact (state_false _).mpr ((state_true x).mp h)

/-- The quotient actions have exactly the same kernel test after returning
    to the original word, even if the two quotient types differ. -/
theorem unopposite_stabilizer (x : Domain (opposite p)) (g : Relabelling A) :
    (Q.oppositeProjection.siteKernel K).r
      (move Q.oppositeProjection g (Q.oppositeProjection.project x)) (Q.oppositeProjection.project x) ↔
    (Q.siteKernel K).r (move Q g (Q.project (unoppositeSite p x))) (Q.project (unoppositeSite p x)) := by
  rw [move_project,move_project,Q.oppositeProjection.kernel_pullback,Q.kernel_pullback]
  exact opposite_kernel K p (act K p ⟨g,trivial⟩ (unoppositeSite p x)) (unoppositeSite p x)

/-- Actual opposite-state sites with identical largest-congruence
    stabilizers exist, not merely an abstract equivalence of quotient sets. -/
theorem matched_stabilizers
    {W : FinitaryImplications.Witness K p (opposite p)}
    {V : FinitaryImplications.Witness K (opposite p) p}
    (h : OwnerConclusion (P := Q) Q.oppositeProjection W V) (b : Bool) :
    ∃ x y : Q.Sites, Q.siteState K x = b ∧ Q.siteState K y = !b ∧
      ∀ g : Relabelling A, (Q.siteKernel K).r (move Q g x) x ↔
        (Q.siteKernel K).r (move Q g y) y := by
  obtain ⟨x,y,hxy,hx,hy⟩ := owner_rel_branches (P := Q) Q.oppositeProjection W b
  obtain ⟨r,hr⟩ := Quotient.mk_surjective y
  change Q.oppositeProjection.project r = y at hr
  have hy' : state r = b := by
    change Q.oppositeProjection.siteState K (Q.oppositeProjection.project r) = b
    rw [hr]; exact hy
  let y' := Q.project (unoppositeSite p r)
  refine ⟨x,y',hx,?_,?_⟩
  · change state (unoppositeSite p r) = !b
    rw [opposite_state r,hy']
  · intro g
    obtain ⟨_,_,_,_,_,_,hstab,_⟩ := h
    have he := hstab x y ⟨⟨x,y,rfl,hxy,rfl⟩,hx.trans hy.symm⟩ ⟨g,trivial⟩
    change (Q.siteKernel K).r (move Q g x) x ↔
      (Q.oppositeProjection.siteKernel K).r (move Q.oppositeProjection g y) y at he
    rw [← hr] at he
    exact he.trans (unopposite_stabilizer Q r g)

end
end NspFormalization.InactiveNativeTransport
