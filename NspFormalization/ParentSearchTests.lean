import NspFormalization.EncodedNetwork

namespace NspFormalization.ParentSearch.Tests

abbrev palette : Palette Unit (fun _ => Bool) where
  Colour := fun _ _ => Bool
  colour := fun _ _ x y => x == y
  identity := fun _ => true
  identity_iff := by intro _ x y; exact beq_iff_eq
  converse := fun _ _ => id
  colour_converse := by intro _ _ x y; cases x <;> cases y <;> rfl

def enumeration : PaletteEnumeration palette where
  colours := fun _ _ => [false,true]
  covers := by intro _ _ c; change c ∈ [false,true]; cases c <;> simp

def scope : EncodedScope palette Bool where
  active := fun _ => true
  value := fun _ _ x => x
  equalTest := fun _ _ _ _ c => c
  reads := by intro _ _ _ _ x y; exact beq_iff_eq.symm

abbrev Vars := fun _ : Unit => Fin 2

def edge (cs : List Bool) : EncodedConstraint palette Vars where
  s := ()
  t := ()
  left := 0
  right := 1
  allowed := cs

abbrev input (cs bg : List (EncodedConstraint palette Vars)) : EncodedInput palette where
  base := {
    Var := Vars
    varEnum := [⟨(),0⟩,⟨(),1⟩]
    covers := by
      rintro ⟨⟨⟩,x⟩
      rcases BinaryExtraction.fin2_cases x with rfl | rfl <;> simp
    constraints := cs }
  background := bg

/-- A genuine finite oracle; it reads the explicit allowed lists. -/
def oracle (cs : List (EncodedConstraint palette Vars)) : Bool :=
  [false,true].any fun a => [false,true].any fun b =>
    let val (i : Fin 2) := if i = 0 then a else b
    cs.all fun c => c.allowed.contains (val c.left == val c.right)

def check (cs bg : List (EncodedConstraint palette Vars)) : Result := scope.solve enumeration (input cs bg) oracle

-- No forced tie: one round and four separation tests.
example : (check [] []).answer = true := by decide
example : (check [] []).rounds = 1 := by decide
example : (check [] []).calls = 5 := by decide

-- An input equality forces a proper contraction, followed by a fixed point.
example : (check [edge [true]] []).answer = true := by decide
example : (check [edge [true]] []).rounds = 2 := by decide
example : (check [edge [true]] []).calls = 10 := by decide

-- A background equality must survive relaxation of an input disequality.
-- The first relaxed instance is feasible but the restored instance is not.
example : (check [edge [false]] [edge [true]]).answer = false := by decide
example : (check [edge [false]] [edge [true]]).rounds = 2 := by decide
example : (check [edge [false]] [edge [true]]).calls = 6 := by decide

end NspFormalization.ParentSearch.Tests
