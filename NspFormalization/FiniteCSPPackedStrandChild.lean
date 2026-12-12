import NspFormalization.FiniteCSPPackedListsRestrict
import NspFormalization.FiniteCSPPackedRelabel
import NspFormalization.FiniteCSPStrandExclusion
import NspFormalization.FiniteCSPComponentSelection

namespace NspFormalization.FiniteCSPPackedStrandChild

open FiniteCSPPackedLists FiniteCSPRetraction FiniteCSPThreeMinimal FiniteCSPVariableProjection
open FiniteCSPStrandExclusion (strandDomains strandTables)

variable {A V K : Type} {scope : K → Finset V} [DecidableEq A] [DecidableEq V]

/-- The excluded variables have no occurrence in a projected table. A
    singleton domain lets the child retain the same variable-label type. -/
def paddedDomains (fallback : A) (keep : Finset V) (D C : V → Finset A) (x : V) : Finset A :=
  if x ∈ keep then D x ∩ C x else {fallback}

def childDomains (fallback : A) (keep : List V) (chosen domains : DomainList V A) : DomainList V A :=
  domains.map fun d => (d.1, if keeps keep d.1 then d.2.filter (fun a => allows chosen (d.1,a)) else [fallback])

def child (fallback : A) (keep : List V) (chosen : DomainList V A) (state : State V A) : State V A :=
  (childDomains fallback keep chosen state.1, projectBank keep state.2)

theorem childDomains_models (fallback : A) (keep : List V) {D C : V → Finset A}
    {domains chosen : DomainList V A} (hD : DomainModels D domains) (hC : DomainModels C chosen) :
    DomainModels (paddedDomains fallback keep.toFinset D C) (childDomains fallback keep chosen domains) := by
  constructor
  · intro x
    obtain ⟨l,hl⟩ := hD.1 x
    exact ⟨_,List.mem_map.mpr ⟨(x,l),hl,rfl⟩⟩
  · intro x l hl
    obtain ⟨⟨y,s⟩,hs,he⟩ := List.mem_map.mp hl
    have hyp : y = x := congrArg Prod.fst he
    subst y
    have hse := congrArg Prod.snd he
    dsimp at hse
    subst l
    by_cases hx : x ∈ keep
    · have hkeep := (keeps_iff keep x).mpr hx
      ext a
      simp [paddedDomains,hx,hkeep,allows_iff hC,← hD.2 x s hs]
    · have hkeep : keeps keep x = false := Bool.eq_false_iff.mpr (fun h => hx ((keeps_iff keep x).mp h))
      simp [paddedDomains,hx,hkeep]

/-- Projected tables keep their original names and semantics, with
    singleton padding outside the retained variable set. -/
theorem child_sat_iff (fallback : A) (keep : Finset V) (rows : Tables A scope) (D C : V → Finset A) :
    (∃ a, DomainSolution (paddedDomains fallback keep D C) (ambientTables (subTables keep rows)) a) ↔
      ∃ g, DomainSolution (strandDomains C D keep) (strandTables rows C D keep) g := by
  classical
  constructor
  · rintro ⟨a,hs,hd⟩
    let g (x : keep) := a x.val
    have hD (x : keep) : g x ∈ strandDomains C D keep x := by
      simpa [g,strandDomains,paddedDomains,x.property] using hd x.val
    refine ⟨g,fun k => Finset.mem_filter.mpr ⟨?_,fun x => hD x.val⟩,hD⟩
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp (hs k)
    have hb' : (fun x : subScope keep (scope k) => g x.val) = b := by
      funext x
      let y : ambient (subScope keep (scope k)) :=
        ⟨x.val.val,(mem_ambient _ (x := x.val)).mpr x.property⟩
      exact (congrFun he y).symm
    rwa [hb']
  · rintro ⟨g,hs,hd⟩
    let a (x : V) := if hx : x ∈ keep then g ⟨x,hx⟩ else fallback
    have hD (x : V) : a x ∈ paddedDomains fallback keep D C x := by
      by_cases hx : x ∈ keep
      · simpa [a,paddedDomains,strandDomains,hx] using hd ⟨x,hx⟩
      · simp [a,paddedDomains,hx]
    refine ⟨a,fun k => ?_,hD⟩
    refine Finset.mem_image.mpr ⟨_,(Finset.mem_filter.mp (hs k)).1,?_⟩
    funext y
    simp [a,liftTuple,ambient_subset _ y.property]

open Cslib.Logic

theorem child_preserves {I : Type} {op : (I → A) → A} (keep : Finset V) (rows : Tables A scope)
    (h : ∀ k, IsPolymorphism op (rows k : Set (Tuple A (scope k)))) (k : K) :
    IsPolymorphism op (ambientTables (subTables keep rows) k :
      Set (Tuple A (ambient (subScope keep (scope k))))) := by
  classical
  intro a ha
  choose b hb he using fun i => Finset.mem_image.mp (ha i)
  refine Finset.mem_image.mpr ⟨fun x => op fun i => b i x,subTables_preserves keep h k b hb,?_⟩
  funext x
  exact congrArg op (funext fun i => congrFun (he i) x)

open BulatovComponents FiniteCSPMarotiLevel DirectedWalks
open FiniteCSPComponentSelection (domainOp)
open FiniteTermTheorem (Term)

private theorem terminal_inter_connected {w : A → A → A → A} (hc : Term.Conservative w)
    (D C : Finset A) (h : IsTerminalComponent (domainOp hc (D : Set A)) {a | a.val ∈ C}) :
    StronglyConnected (fun a b : (D ∩ C : Finset A) => Step w a.val b.val) := by
  intro a b
  let dom (x : (D ∩ C : Finset A)) : (D : Set A) := ⟨x.val,(Finset.mem_inter.mp x.property).1⟩
  obtain ⟨n,hw⟩ := h.connected (a := dom a) (b := dom b)
    (Finset.mem_inter.mp a.property).2 (Finset.mem_inter.mp b.property).2
  have lift {x y : (D : Set A)} {m : Nat} (p : Directed (Step (domainOp hc (D : Set A))) x m y)
      (hx : x.val ∈ C) (hy : y.val ∈ C) :
      Directed (fun a b : (D ∩ C : Finset A) => Step w a.val b.val)
        ⟨x.val,Finset.mem_inter.mpr ⟨x.property,hx⟩⟩ m ⟨y.val,Finset.mem_inter.mpr ⟨y.property,hy⟩⟩ := by
    induction p with
    | nil => exact .nil _
    | @cons x y _ n hxy _ ih =>
      refine Directed.cons ?_ (ih (h.forward_closed hx hxy) hy)
      change w y.val x.val x.val = y.val
      exact congrArg Subtype.val hxy
  exact ⟨n,lift hw (Finset.mem_inter.mp a.property).2 (Finset.mem_inter.mp b.property).2⟩

variable [Fintype V]

theorem child_rank_lt {w : A → A → A → A} (hc : Term.Conservative w) (fallback : A)
    (keep : Finset V) (D C : V → Finset A) (hn : ¬ MaximalNonfreeConnected w D)
    (hC : ∀ x, IsTerminalComponent (domainOp hc (D x : Set A)) {a | a.val ∈ C x}) :
    branchRank w (paddedDomains fallback keep D C) < branchRank w D := by
  refine branchRank_strand_lt ?_ hn ?_
  · apply semilatticeLevel_le_of_subsets_or_small id
    intro x
    by_cases hx : x ∈ keep
    · exact Or.inl (by simp [paddedDomains,hx])
    · exact Or.inr (by simp [paddedDomains,hx])
  · intro x _ _
    by_cases hx : x ∈ keep
    · have he : paddedDomains fallback keep D C x = D x ∩ C x := by simp [paddedDomains,hx]
      rw [he]
      exact terminal_inter_connected hc (D x) (C x) (hC x)
    · have he : paddedDomains fallback keep D C x = {fallback} := by simp [paddedDomains,hx]
      rw [he]
      intro a b
      have haa : a.val = fallback := Finset.mem_singleton.mp a.property
      have hbb : b.val = fallback := Finset.mem_singleton.mp b.property
      have heq : a = b := Subtype.ext (haa.trans hbb.symm)
      subst b
      exact ⟨0,Directed.nil a⟩

section Runtime

omit [Fintype V]

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable (eV : V ↪ List Bool) (eA : A ↪ List Bool)

theorem childDomains_time (fallback : A) : ComputableInPolyTime
    (fun p : (List V × DomainList V A) × DomainList V A => childDomains fallback p.1.1 p.1.2 p.2)
    (encProd (encProd (encList eV) (encDomainList eV eA)) (encDomainList eV eA))
    (encDomainList eV eA) := by
  let eL := encList eV
  let eDA := encProd eV (encList eA)
  let eD := encDomainList eV eA
  let eP := encProd (encProd eL eD) eD
  let e := encProd eP eDA
  unfold childDomains
  apply mapWithInput (snd (encProd eL eD) eD)
  have hx := (snd eP eDA).fst'
  have hm := (keeps_time eV).comp ((fst eP eDA).fst'.fst'.prod hx)
  have hchosen : ComputableInPolyTime
      (fun p : ((List V × DomainList V A) × DomainList V A) × (V × List A) =>
        p.2.2.filter (fun a => allows p.1.1.2 (p.2.1,a))) e (encList eA) := by
    apply filterWithInput (snd eP eDA).snd'
    exact (allows_time eV eA).comp
      ((fst e eA).fst'.fst'.snd'.prod ((hx.comp (fst e eA)).prod (snd e eA)))
  exact hx.prod (ComputableInPolyTime.ite hm hchosen (const [fallback]))

theorem child_time (fallback : A) : ComputableInPolyTime
    (fun p : (List V × DomainList V A) × State V A => child fallback p.1.1 p.1.2 p.2)
    (encProd (encProd (encList eV) (encDomainList eV eA)) (encState eV eA)) (encState eV eA) := by
  let e := encProd (encList eV) (encDomainList eV eA)
  let f := encState eV eA
  exact ((childDomains_time eV eA fallback).comp ((fst e f).prod (snd e f).fst')).prod
    ((projectBank_time eV eA).comp ((fst e f).fst'.prod (snd e f).snd'))

end Runtime

end NspFormalization.FiniteCSPPackedStrandChild
