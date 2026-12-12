import NspFormalization.DiagramGlue

namespace NspFormalization.FineCycleTriangle

universe u v w

variable {S : Type u} {X : S → Type v} {A : Palette.{u, v, w} S X}
variable {s : S} {r : A.Colour s s}

/-- The strict negative part of the finite two-colour test. -/
def NoDirectedTriangle : Prop :=
  ¬ Triangle A s s s r r (A.converse s s r)

private theorem reverse_colour {x y : X s} {p : A.Colour s s}
    (h : A.colour s s x y = p) : A.colour s s y x = A.converse s s p :=
  (A.colour_converse s s x y).trans (congrArg (A.converse s s) h)

def sign (r : A.Colour s s) : Bool → A.Colour s s
  | false => A.converse s s r
  | true => r

/-- The two-colour triangle relation, read cyclically, is Boolean NAE. -/
theorem triangle_iff (h : Triangle A s s s r r r)
    (ha : NoDirectedTriangle (A := A) (s := s) (r := r)) (a b c : Bool) :
    Triangle A s s s (sign r a) (sign r b) (sign r (!c)) ↔ a ≠ b ∨ b ≠ c := by
  obtain ⟨x,y,z,hxy,hyz,hxz⟩ := h
  have htwo := DiagramGlue.converse_twice ⟨x,y,hxy⟩
  have hyx := reverse_colour hxy
  have hzy := reverse_colour hyz
  have hzx := reverse_colour hxz
  cases a <;> cases b <;> cases c <;> simp [sign]
  · rintro ⟨a,b,c,hab,hbc,hac⟩
    exact ha ⟨a,c,b,hac,(reverse_colour hbc).trans htwo,hab⟩
  · exact ⟨z,y,x,hzy,hyx,hzx⟩
  · exact ⟨y,x,z,hyx,hxz,hyz⟩
  · exact ⟨z,x,y,hzx,hxy,hzy⟩
  · exact ⟨x,z,y,hxz,hzy,hxy⟩
  · exact ⟨y,z,x,hyz,hzx,hyx⟩
  · exact ⟨x,y,z,hxy,hyz,hxz⟩
  · exact ha

end NspFormalization.FineCycleTriangle
