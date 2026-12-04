import NspFormalization.PPGadgets

namespace NspFormalization

universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette S X}
variable {W : S → Type v}

/-- The colour certificate for a network presented as an actual list of
    constraints, including repeated constraints and repeated endpoints. -/
theorem list_network_certificate (hf : FiniteFamily W)
    (hn : ∀ L : S → Type v, TriangleNormal A L) (cs : List (BinaryConstraint A W)) :
    (∃ f : Assignment W X, ∀ c ∈ cs, c.Holds f) ↔
    (∃ d : Labels A W, Admissible A d ∧ ∀ c ∈ cs, c.allowed (d c.s c.t c.left c.right)) := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨diagram A f, actual_admissible A f, hf⟩
  · rintro ⟨d,hd,hcs⟩
    obtain ⟨f,hreal⟩ := hd.realize hf (hn hd.Collapsed)
    refine ⟨f, ?_⟩
    intro c hc
    change c.allowed (A.colour c.s c.t (f c.s c.left) (f c.t c.right))
    rw [hreal]
    exact hcs c hc

namespace PPDefinition

variable {J V B : S → Type v} {g : Assignment J X} {R : Assignment V X → Prop}

/-- A concrete covering enumeration of the compiled variables, of exactly
    affine-linear length for fixed argument families and gadget. -/
theorem compiled_enumeration (P : PPDefinition A g R) (occ : List (Occurrence V B))
    (frame : List (Sigma J)) (shared : List (Sigma B)) (gadget : List (Sigma P.Var))
    (hf : ∀ x, x ∈ frame) (hs : ∀ x, x ∈ shared) (hg : ∀ x, x ∈ gadget) :
    ∃ xs : List (Sigma (P.CompiledVar occ)), (∀ x, x ∈ xs) ∧
      xs.length = frame.length + shared.length + occ.length * gadget.length := by
  let xs : List (Sigma (P.CompiledVar occ)) :=
    frame.map (fun p => ⟨p.1, P.frameNode occ p.1 p.2⟩) ++
    shared.map (fun p => ⟨p.1, P.sharedNode occ p.1 p.2⟩) ++
    (List.finRange occ.length).flatMap (fun r => gadget.map (fun p => ⟨p.1, P.privateNode occ r p.1 p.2⟩))
  refine ⟨xs, ?_, ?_⟩
  · rintro ⟨s,x | (x | ⟨r,x⟩)⟩
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨⟨s,x⟩,hf _,rfl⟩))))
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨⟨s,x⟩,hs _,rfl⟩))))
    · exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨r,List.mem_finRange r,List.mem_map.mpr ⟨⟨s,x⟩,hg _,rfl⟩⟩))
  · have lengthCopies (rs : List (Fin occ.length)) :
        (rs.flatMap (fun r => gadget.map (fun p => (⟨p.1,P.privateNode occ r p.1 p.2⟩ : Sigma (P.CompiledVar occ))))).length =
          rs.length * gadget.length := by
      induction rs with
      | nil => simp
      | cons r rs ih => simp [List.flatMap_cons, ih, Nat.add_mul, Nat.add_comm]
    simp only [xs,List.length_append,List.length_map,lengthCopies,List.length_finRange]

end PPDefinition
end NspFormalization
