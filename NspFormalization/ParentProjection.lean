import NspFormalization.ParentOracle

namespace NspFormalization.ParentSearch

open CoordinateCharts
universe u v w p u' v' w' p' t
variable {S : Type u} {X : S → Type v} {A : Palette S X}
variable {S' : Type u'} {X' : S' → Type v'} {B : Palette S' X'}
variable {P : Type p} {P' : Type p'} {T : Type t} {F : Family B T}

/-- The selected original sorts have actual coordinates in a common parent space. -/
def Scope.ofReadout {T : Type t} {F : Family A T} (R : ParentReadout F P)
    (active : S → Bool) (choose : ∀ s, active s = true → {c : T // F.sort c = s}) : Scope A P where
  active := active
  value s hs x := R.value (choose s hs).val (cast (congrArg X (choose s hs).property.symm) x)
  equalList s t hs ht c := R.equalList (choose s hs).val (choose t ht).val
    (cast (congrArg₂ A.Colour (choose s hs).property.symm (choose t ht).property.symm) c)
  reads := by
    intro s t hs ht x y
    have check (c d : T) (s t : S) (hc : F.sort c = s) (hd : F.sort d = t) (x : X s) (y : X t) :
        R.value c (cast (congrArg X hc.symm) x) = R.value d (cast (congrArg X hd.symm) y) ↔
        R.equalList c d (cast (congrArg₂ A.Colour hc.symm hd.symm) (A.colour s t x y)) := by
      subst s; subst t
      exact R.reads c d x y
    exact check (choose s hs).val (choose t ht).val s t (choose s hs).property (choose t ht).property x y

/-- A projection used for proving the least-partition property only needs
    to preserve and reflect the entire parent equality pattern, not the
    concrete parent values. No oracle on this projection is required. -/
structure ProjectionBridge (R : Scope A P) (N : Input A) (pi : R.Matrix N)
    (M : FiniteListNetwork B) (Q : ParentReadout F P')
    (pick : R.Selected N → T) (node : ∀ x, M.Var (F.sort (pick x))) where
  forward : ∀ a : (R.relaxed N pi).Solution, ∃ b : M.Solution, ∀ x y,
    R.parent N a.val x = R.parent N a.val y ↔
      Q.parentValue M pick node b x = Q.parentValue M pick node b y
  backward : ∀ b : M.Solution, ∃ a : (R.relaxed N pi).Solution, ∀ x y,
    R.parent N a.val x = R.parent N a.val y ↔
      Q.parentValue M pick node b x = Q.parentValue M pick node b y

namespace ProjectionBridge
variable {R : Scope A P} {N : Input A} {pi : R.Matrix N}
variable {M : FiniteListNetwork B} {Q : ParentReadout F P'}
variable {pick : R.Selected N → T} {node : ∀ x, M.Var (F.sort (pick x))}
variable (D : ProjectionBridge R N pi M Q pick node)
include D

theorem sat_iff : (R.relaxed N pi).Sat ↔ M.Sat := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,_⟩ := D.forward ⟨a,ha⟩
    exact ⟨b.val,b.property⟩
  · rintro ⟨b,hb⟩
    obtain ⟨a,_⟩ := D.backward ⟨b,hb⟩
    exact ⟨a.val,a.property⟩

theorem separated_iff (x y : R.Selected N) : (R.separated N pi x y).Sat ↔
    (Q.separateNetwork M pick node x y).Sat := by
  rw [R.separated_sat,Q.separateNetwork_sat]
  constructor
  · rintro ⟨a,ha,hsep⟩
    obtain ⟨b,hb⟩ := D.forward ⟨a,ha⟩
    exact ⟨b,fun h => hsep ((hb x y).mpr h)⟩
  · rintro ⟨b,hb⟩
    obtain ⟨a,ha⟩ := D.backward b
    exact ⟨a.val,a.property,fun h => hb ((ha x y).mp h)⟩

theorem least_transfer (b : M.Solution)
    (hb : ∀ x y, Q.parentValue M pick node b x = Q.parentValue M pick node b y ↔
      ∀ c : M.Solution, Q.parentValue M pick node c x = Q.parentValue M pick node c y) :
    R.LeastAttained N pi := by
  obtain ⟨a,ha⟩ := D.backward b
  refine ⟨a.val,a.property,?_⟩
  intro x y
  constructor
  · intro he c hc
    obtain ⟨d,hd⟩ := D.forward ⟨c,hc⟩
    exact (hd x y).mpr ((hb x y).mp ((ha x y).mp he) d)
  · intro he
    exact he a.val a.property

/-- The instance-dependent projection is only an existence certificate.
    The parent search itself never invokes a decision procedure on it. -/
theorem least_or_obstruction [Countable S'] [∀ s, Countable (X' s)] [∀ s t, Finite (B.Colour s t)]
    [∀ c, Finite ((F.palette c).Colour () ())]
    (hh : ∀ L : S' → Type v', ExtendsFiniteIsomorphisms B L) (cs : List T)
    (hn : ∀ c ∈ cs, ∃ a b : F.carrier c, a ≠ b)
    (hs : ∀ c ∈ cs, Coordinate.NoFiniteSections (F.palette c))
    (hr : ∀ c ∈ cs, ∀ x y : F.carrier c, ∃ n, DirectedWalks.Directed
      (fun a b => (F.palette c).colour () () a b = (F.palette c).colour () () x y) y n x)
    (hcs : ∀ x, pick x ∈ cs) (hsat : (R.relaxed N pi).Sat) :
    R.LeastAttained N pi ∨ Coordinate.HasNAEObstruction B := by
  obtain ⟨b,hb⟩ := D.sat_iff.mp hsat
  rcases Q.recurrent_least_or_obstruction M pick node hh cs hn hs hr hcs
      (R.selectedEnum N) (R.selected_covers N) ⟨b,hb⟩ with ⟨a,ha⟩ | h
  · exact Or.inl (D.least_transfer a ha)
  · exact Or.inr h

end ProjectionBridge
end NspFormalization.ParentSearch
