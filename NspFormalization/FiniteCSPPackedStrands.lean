import NspFormalization.FiniteCSPPackedListsRestrict
import NspFormalization.FiniteCSPStrandExclusion
import NspFormalization.FiniteDirectedReachTime

namespace NspFormalization.FiniteCSPPackedStrands

open FiniteCSPPackedLists FiniteCSPThreeMinimal

universe u v w
variable {A : Type u} {V : Type v} {K : Type w} {scope : K → Finset V}
variable [DecidableEq A] [DecidableEq V]

def rowSelected (choices : DomainList V A) (r : Row V A) (x : V) : Bool :=
  r.any fun p => decide (p.1 = x) && allows choices p

theorem rowSelected_iff {C : V → Finset A} {choices : DomainList V A} (hC : DomainModels C choices)
    {s : Finset V} {a : Tuple A s} {r : Row V A} (hr : RowModels a r) (x : s) :
    rowSelected choices r x.val = true ↔ a x ∈ C x.val := by
  simp only [rowSelected,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨z,b⟩,hp,hz,hb⟩
    change z = x.val at hz
    subst z
    obtain ⟨hx,hbe⟩ := (hr x.val b).mp hp
    have he : a x = b := (congrArg a (Subtype.ext rfl : x = ⟨x.val,hx⟩)).trans hbe
    rw [he]
    exact (allows_iff hC _ _).mp hb
  · intro ha
    exact ⟨(x.val,a x),(hr _ _).mpr ⟨x.property,rfl⟩,rfl,(allows_iff hC _ _).mpr ha⟩

def entryEdge (choices : DomainList V A) (e : Entry V A) (x y : V) : Bool :=
  keeps e.1 x && keeps e.1 y &&
    (e.2.all fun r => decide (rowSelected choices r x = rowSelected choices r y))

def localEdge (choices : DomainList V A) (bank : Bank V A) (x y : V) : Bool :=
  bank.any fun e => entryEdge choices e x y

private theorem entryEdge_iff {C : V → Finset A} {choices : DomainList V A} (hC : DomainModels C choices)
    {s : Finset V} {t : Finset (Tuple A s)} {e : Entry V A} (he : TableModels t e) (x y : V) :
    entryEdge choices e x y = true ↔
      ∃ (hx : x ∈ s) (hy : y ∈ s), ∀ a ∈ t, a ⟨x,hx⟩ ∈ C x ↔ a ⟨y,hy⟩ ∈ C y := by
  simp only [entryEdge,Bool.and_eq_true,keeps_iff,decide_eq_true_eq,List.all_eq_true]
  have mx (x : V) : x ∈ e.1 ↔ x ∈ s := by rw [← he.1,List.mem_toFinset]
  have comp {a : Tuple A s} {r : Row V A} (hr : RowModels a r) (hx : x ∈ s) (hy : y ∈ s) :
      (rowSelected choices r x = rowSelected choices r y) ↔ (a ⟨x,hx⟩ ∈ C x ↔ a ⟨y,hy⟩ ∈ C y) :=
    Bool.eq_iff_iff.trans (iff_congr (rowSelected_iff hC hr ⟨x,hx⟩) (rowSelected_iff hC hr ⟨y,hy⟩))
  constructor
  · rintro ⟨⟨hx,hy⟩,hall⟩
    refine ⟨(mx x).mp hx,(mx y).mp hy,?_⟩
    intro a ha
    obtain ⟨r,hr,hm⟩ := he.2.1 a ha
    exact (comp hm _ _).mp (hall r hr)
  · rintro ⟨hx,hy,hall⟩
    refine ⟨⟨(mx x).mpr hx,(mx y).mpr hy⟩,?_⟩
    intro r hr
    obtain ⟨a,ha,hm⟩ := he.2.2 r hr
    exact (comp hm hx hy).mpr (hall a ha)

theorem localEdge_iff {C : V → Finset A} {choices : DomainList V A} (hC : DomainModels C choices)
    {rows : Tables A scope} {bank : Bank V A} (hb : BankModels rows bank) (x y : V) :
    localEdge choices bank x y = true ↔ FiniteCSPStrandExclusion.Local rows C x y := by
  simp only [localEdge,List.any_eq_true,FiniteCSPStrandExclusion.Local]
  constructor
  · rintro ⟨e,he,hedge⟩
    obtain ⟨k,hm⟩ := hb.2 e he
    exact ⟨k,(entryEdge_iff hC hm x y).mp hedge⟩
  · rintro ⟨k,hk⟩
    obtain ⟨e,he,hm⟩ := hb.1 k
    exact ⟨e,he,(entryEdge_iff hC hm x y).mpr hk⟩

/-- Read one global strand using only the supplied packed input. -/
def strand (choices : DomainList V A) (bank : Bank V A) (vars : List V) (x : V) : List V :=
  FiniteDirectedReach.reachable vars (localEdge choices bank) x

omit [DecidableEq V] in
private theorem reach_eq {edge : V → V → Prop} {x y : V} :
    TransportReturns.Reach edge x y ↔ Relation.ReflTransGen edge x y := by
  constructor
  · rintro ⟨n,h⟩
    induction h with
    | nil => exact .refl
    | cons h _ ih => exact (Relation.ReflTransGen.single h).trans ih
  · intro h
    induction h with
    | refl => exact TransportReturns.reach_refl _
    | tail _ hxy ih => exact TransportReturns.reach_trans ih ⟨1,DirectedWalks.Directed.edge hxy⟩

theorem mem_strand_iff {C : V → Finset A} {choices : DomainList V A} (hC : DomainModels C choices)
    {rows : Tables A scope} {bank : Bank V A} (hb : BankModels rows bank)
    (vars : List V) (hv : ∀ x, x ∈ vars) (x y : V) :
    y ∈ strand choices bank vars x ↔ FiniteCSPStrandExclusion.Reach rows C x y := by
  have he : (fun a b => localEdge choices bank a b = true) = FiniteCSPStrandExclusion.Local rows C :=
    funext fun a => funext fun b => propext (localEdge_iff hC hb a b)
  rw [strand,FiniteDirectedReach.mem_reachable_iff vars _ hv,he,reach_eq]

section Runtime

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {V A : Type} [DecidableEq V] [DecidableEq A] (eV : V ↪ List Bool) (eA : A ↪ List Bool)

local notation "ec" => encProd eV eA
local notation "er" => encRow eV eA
local notation "et" => encEntry eV eA
local notation "eb" => encBank eV eA
local notation "ed" => encDomainList eV eA
local notation "exy" => encProd eV eV

private theorem rowSelected_time : ComputableInPolyTime
    (fun p : (DomainList V A × Row V A) × V => rowSelected p.1.1 p.1.2 p.2)
    (encProd (encProd ed er) eV) encBool := by
  let e := encProd (encProd ed er) eV
  let p := fst e ec
  let q := snd e ec
  unfold rowSelected
  apply anyWithInput (fst (encProd ed er) eV).snd'
  exact bool_and.comp ((decide_eq' q.fst' p.snd').prod ((allows_time eV eA).comp (p.fst'.fst'.prod q)))

private theorem entryEdge_time : ComputableInPolyTime
    (fun p : (DomainList V A × Entry V A) × (V × V) => entryEdge p.1.1 p.1.2 p.2.1 p.2.2)
    (encProd (encProd ed et) exy) encBool := by
  let e := encProd (encProd ed et) exy
  let e' := encProd e er
  let keys := (fst (encProd ed et) exy).snd'.fst'
  let xy := snd (encProd ed et) exy
  have hx := (keeps_time eV).comp (keys.prod xy.fst')
  have hy := (keeps_time eV).comp (keys.prod xy.snd')
  have hall : ComputableInPolyTime (fun p : (DomainList V A × Entry V A) × (V × V) =>
      p.1.2.2.all (fun r => decide (rowSelected p.1.1 r p.2.1 = rowSelected p.1.1 r p.2.2))) e encBool := by
    apply allWithInput (fst (encProd ed et) exy).snd'.snd'
    let c := (fst e er).fst'.fst'
    let r := snd e er
    let q := (fst e er).snd'
    exact decide_eq' ((rowSelected_time eV eA).comp ((c.prod r).prod q.fst'))
      ((rowSelected_time eV eA).comp ((c.prod r).prod q.snd'))
  exact bool_and.comp ((bool_and.comp (hx.prod hy)).prod hall)

theorem localEdge_time : ComputableInPolyTime
    (fun p : (DomainList V A × Bank V A) × (V × V) => localEdge p.1.1 p.1.2 p.2.1 p.2.2)
    (encProd (encProd ed eb) exy) encBool := by
  let e := encProd (encProd ed eb) exy
  unfold localEdge
  apply anyWithInput (fst (encProd ed eb) exy).snd'
  exact (entryEdge_time eV eA).comp
    ((((fst e et).fst'.fst').prod (snd e et)).prod (fst e et).snd')

theorem strand_time : ComputableInPolyTime
    (fun p : ((DomainList V A × Bank V A) × List V) × V => strand p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encProd (encProd (encProd ed eb) (encList eV)) eV) (encList eV) :=
  FiniteDirectedReach.reachable_time eV (encProd ed eb)
    (edge := fun p x y => localEdge p.1 p.2 x y) (localEdge_time eV eA)

end Runtime

end NspFormalization.FiniteCSPPackedStrands
