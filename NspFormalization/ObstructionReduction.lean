import NspFormalization.CoordinateCombination
import NspFormalization.NetworkCertificate
import NspFormalization.BooleanHardness

namespace NspFormalization

universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette S X}

/-- A finite network of binary lists, with a covering enumeration of its variables. -/
structure FiniteListNetwork (A : Palette S X) where
  Var : S → Type v
  varEnum : List (Sigma Var)
  covers : ∀ x, x ∈ varEnum
  constraints : List (BinaryConstraint A Var)

namespace FiniteListNetwork

def Sat (N : FiniteListNetwork A) : Prop :=
  ∃ f : Assignment N.Var X, ∀ c ∈ N.constraints, c.Holds f

theorem certificate (N : FiniteListNetwork A) (hn : ∀ L : S → Type v, TriangleNormal A L) :
    N.Sat ↔ ∃ d : Labels A N.Var, Admissible A d ∧
      ∀ c ∈ N.constraints, c.allowed (d c.s c.t c.left c.right) :=
  list_network_certificate ⟨N.varEnum,N.covers⟩ hn N.constraints

end FiniteListNetwork

namespace BooleanHardness

def varEnum (n m : Nat) : List (Var n m) :=
  (List.finRange n).flatMap (fun i => [Var.lit (i,false),Var.lit (i,true)]) ++
    [Var.ref] ++ (List.finRange m).flatMap (fun i => [Var.aux i false,Var.aux i true])

theorem variables_cover (n m : Nat) (x : Var n m) : x ∈ varEnum n m := by
  cases x with
  | lit p =>
    rcases p with ⟨i,b⟩
    cases b <;> simp [varEnum,List.mem_flatMap]
  | ref => simp [varEnum]
  | aux i b => cases b <;> simp [varEnum,List.mem_flatMap]

theorem variables_length (n m : Nat) : (varEnum n m).length = 2*n+1+2*m := by
  have h {k : Nat} {β : Type} (f g : Fin k → β) (xs : List (Fin k)) :
      (xs.flatMap (fun i => [f i,g i])).length = 2*xs.length := by
    induction xs with
    | nil => simp
    | cons i xs ih => simp [List.flatMap_cons,ih]; omega
  simp [varEnum,h]; omega

end BooleanHardness

namespace CoordinateCharts.Coordinate

open BooleanCode

/-- A fixed pp-NAE obstruction yields uniform finite 3-SAT reductions with
    affine-linear counts of constraints and covering variable enumerations.
    No computational complexity class is used in this statement. -/
theorem obstruction_reduction (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
    (obs : HasNAEObstruction A) :
    ∃ a b c d e : Nat, ∀ (n : Nat) (cs : List (BooleanHardness.Clause n)),
      ∃ N : FiniteListNetwork A, (BooleanHardness.Sat cs ↔ N.Sat) ∧
        N.constraints.length = a + b * (n + 3*cs.length) ∧
        N.varEnum.length = c + d * (2*n+1+2*cs.length) + e * (n+3*cs.length) := by
  obtain ⟨J,V,g,⟨frame,hframe⟩,⟨vs,hvs⟩,C,⟨P⟩⟩ := obs
  obtain ⟨args,hargs⟩ := copies_finite (show FiniteFamily V from ⟨vs,hvs⟩) 3
  obtain ⟨gadget,hgadget⟩ := P.finite
  refine ⟨frame.length*frame.length,P.constraints.length+frame.length+args.length,
    frame.length,vs.length,gadget.length,?_⟩
  intro n cs
  let cls := BooleanHardness.compile cs
  let clsU : List (Fin 3 → ULift.{v} (BooleanHardness.Var n cs.length)) :=
    cls.map (fun cl i => ULift.up (cl i))
  have hs : BooleanHardness.NAESat cls ↔
      ∃ bits : ULift.{v} (BooleanHardness.Var n cs.length) → Bool,
        ∀ cl ∈ clsU, NotAllEqual (fun r => bits (cl r)) := by
    constructor
    · rintro ⟨bits,hbits⟩
      refine ⟨fun x => bits x.down,?_⟩
      intro cl hc
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
      exact hbits d hd
    · rintro ⟨bits,hbits⟩
      refine ⟨fun x => bits (ULift.up x),?_⟩
      intro cl hc
      exact hbits _ (List.mem_map.mpr ⟨cl,hc,rfl⟩)
  let occ := naeOccurrences (V := V) clsU
  let qs := (BooleanHardness.varEnum n cs.length).map (ULift.up : BooleanHardness.Var n cs.length → ULift.{v} _)
  let shared : List (Sigma (fun s => ULift.{v} (BooleanHardness.Var n cs.length) × V s)) :=
    qs.flatMap (fun q => vs.map (fun x => ⟨x.1,q,x.2⟩))
  have hshared : ∀ x, x ∈ shared := by
    rintro ⟨s,q,x⟩
    exact List.mem_flatMap.mpr ⟨q,List.mem_map.mpr ⟨q.down,BooleanHardness.variables_cover _ _ _,rfl⟩,List.mem_map.mpr ⟨⟨s,x⟩,hvs _,rfl⟩⟩
  have hlen : shared.length = qs.length*vs.length := by
    unfold shared
    induction qs with
    | nil => simp
    | cons q qs ih => simp [List.flatMap_cons,ih,Nat.add_mul,Nat.add_comm]
  obtain ⟨xs,hxs,hxlen⟩ := P.compiled_enumeration occ frame shared gadget hframe hshared hgadget
  refine ⟨⟨P.CompiledVar occ,xs,hxs,P.compile occ frame args⟩,?_,?_,?_⟩
  · exact (BooleanHardness.compile_correct cs).trans
      (hs.trans (C.nae_compiled_iff P clsU frame args hframe hargs (relocates_of_homogeneous hh)))
  · change (P.compile occ frame args).length = _
    rw [P.compile_length]
    simp [occ,naeOccurrences,clsU,cls,BooleanHardness.compile_length,Nat.mul_comm]
  · change xs.length = _
    rw [hxlen,hlen]
    simp [qs,BooleanHardness.variables_length,occ,naeOccurrences,clsU,cls,BooleanHardness.compile_length,Nat.mul_comm]

end CoordinateCharts.Coordinate
end NspFormalization
