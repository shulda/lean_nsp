import NspFormalization.NativeSiteRecurrence
import NspFormalization.OrbitalRecurrenceTransfer
import NspFormalization.CoordinateCharts

namespace NspFormalization.RelativeSiteRecurrence
open AlternatingWalks CoordinateCharts BinaryExtraction CutGeometry SiteCyclicDiagram
open NativeSiteRecurrence Cslib.Complexity
universe v y
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} {Y : Type y} {B : Palette Unit (fun _ => Y)}
variable (Q : Coordinate A s B)

abbrev OwnerEdges (B : Palette Unit (fun _ => Y)) (r : B.Colour () ()) :=
  {z : Y × Y // B.colour () () z.1 z.2 = r}

noncomputable def ownerAct {r : B.Colour () ()} (a : Relabelling A) (z : OwnerEdges B r) : OwnerEdges B r :=
  ⟨(Q.actionMap a z.val.1,Q.actionMap a z.val.2),
    (Q.actionMap_preserves a _ _).trans z.property⟩

variable (u : Site X (fun _ : Bool => s))

abbrev siteColour := B.colour () () (Q.value (u false)) (Q.value (u true))

/-- The projection of a fixed fine-edge orbit onto its actual owner-edge
    orbit. Pair alignment of the owner coordinate supplies surjectivity. -/
def projectSite (z : FixedSite A u) : OwnerEdges B (siteColour Q u) :=
  ⟨(Q.value (z.val false),Q.value (z.val true)),by
    change B.colour () () (Q.value (z.val false)) (Q.value (z.val true)) =
      B.colour () () (Q.value (u false)) (Q.value (u true))
    rw [Q.reads,Q.reads]
    exact congrArg Q.read (z.property false true)⟩

theorem project_equivariant (a : Relabelling A) (z : FixedSite A u) :
    projectSite Q u (NativeSiteRecurrence.act a z) = ownerAct Q a (projectSite Q u z) := by
  apply Subtype.ext
  exact Prod.ext (Q.actionMap_eq a _).symm (Q.actionMap_eq a _).symm

theorem project_surjective (hh : (full A).EdgeTransitive) :
    Function.Surjective (projectSite Q u) := by
  intro z
  obtain ⟨a,ha,hb⟩ := Q.action_align hh (Q.value (u false)) (Q.value (u true))
    z.val.1 z.val.2 z.property.symm
  let x : FixedSite A u := ⟨u,fun _ _ => rfl⟩
  refine ⟨NativeSiteRecurrence.act a x,?_⟩
  rw [project_equivariant]
  exact Subtype.ext (Prod.ext ha hb)

theorem owner_recurrence (hh : (full A).EdgeTransitive)
    (hr : PointRecurrence (NativeSiteRecurrence.act (A := A) (u := u))) :
    PointRecurrence (ownerAct Q (r := siteColour Q u)) :=
  OrbitalRecurrenceTransfer.image _ _ _ (project_surjective Q u hh) (project_equivariant Q u) hr

variable (E : Setoid Y) (hE : ColourInvariant (B.colour () ()) E)

noncomputable def cutAct (a : Relabelling A) : Quotient E → Quotient E :=
  Quotient.lift (fun x => Quotient.mk E (Q.actionMap a x))
    (fun x y h => Quotient.sound ((hE _ _ _ _ (Q.actionMap_preserves a x y)).mpr h))

/-- Record the class of the first owner of an edge. On a fixed colour
    internal to E, the second owner necessarily lies in the same class. -/
def parent {r : B.Colour () ()} (z : OwnerEdges B r) : Quotient E := Quotient.mk E z.val.1

theorem parent_equivariant {r : B.Colour () ()} (a : Relabelling A) (z : OwnerEdges B r) :
    parent E (ownerAct Q a z) = cutAct Q E hE a (parent E z) := rfl

abbrev ClassEdges (E : Setoid Y) (o : Y) (r : B.Colour () ()) :=
  {z : CutClass E o × CutClass E o // B.colour () () z.1.val z.2.val = r}

abbrev ClassStabilizer (o : Y) :=
  OrbitalRecurrenceTransfer.Stabilizer (cutAct Q E hE) (Quotient.mk E o)

/-- Actual action on a class point, from a real relabelling fixing its
    cut value. -/
noncomputable def classPoint (o : Y) (a : ClassStabilizer Q E hE o) (x : CutClass E o) : CutClass E o :=
  ⟨Q.actionMap a.val x.val,by
    have ho : E.r (Q.actionMap a.val o) o := Quotient.exact a.property
    exact E.iseqv.trans (E.iseqv.symm ho) ((hE _ _ _ _ (Q.actionMap_preserves a.val o x.val)).mpr x.property)⟩

noncomputable def classAct (o : Y) {r : B.Colour () ()} (a : ClassStabilizer Q E hE o) (z : ClassEdges E o r) : ClassEdges E o r :=
  ⟨(classPoint Q E hE o a z.val.1,classPoint Q E hE o a z.val.2),
    (Q.actionMap_preserves a.val _ _).trans z.property⟩

variable (o : Y)

/-- Every edge in the fibre of its first owner belongs to the actual
    class at both endpoints, for an internal colour. -/
def fibreToClass {r : B.Colour () ()} (inside : ∀ z : OwnerEdges B r, E.r z.val.1 z.val.2)
    (z : OrbitalRecurrenceTransfer.Fibre (parent E (r := r)) (Quotient.mk E o)) : ClassEdges E o r :=
  ⟨(⟨z.val.val.1,E.iseqv.symm (Quotient.exact z.property)⟩,
    ⟨z.val.val.2,E.iseqv.trans (E.iseqv.symm (Quotient.exact z.property)) (inside z.val)⟩),z.val.property⟩

theorem fibre_surjective {r : B.Colour () ()} (inside : ∀ z : OwnerEdges B r, E.r z.val.1 z.val.2) :
    Function.Surjective (fibreToClass E o inside) := by
  intro z
  refine ⟨⟨⟨(z.val.1.val,z.val.2.val),z.property⟩,Quotient.sound (E.iseqv.symm z.val.1.property)⟩,?_⟩
  exact Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))

theorem fibre_equivariant {r : B.Colour () ()} (inside : ∀ z : OwnerEdges B r, E.r z.val.1 z.val.2)
    (a : ClassStabilizer Q E hE o) (z : OrbitalRecurrenceTransfer.Fibre (parent E (r := r)) (Quotient.mk E o)) :
    fibreToClass E o inside (OrbitalRecurrenceTransfer.fibreAct (ownerAct Q) (cutAct Q E hE) (parent E)
      (parent_equivariant Q E hE) (Quotient.mk E o) a z) = classAct Q E hE o a (fibreToClass E o inside z) := by
  exact Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))

/-- Recurrence on the actual owner edge orbit restricted to a cut class.
    No independent recurrence of the diagonal product is assumed. -/
theorem relative_of_owner {r : B.Colour () ()} (inside : ∀ z : OwnerEdges B r, E.r z.val.1 z.val.2)
    (hr : PointRecurrence (ownerAct Q (r := r))) : PointRecurrence (classAct Q E hE o (r := r)) := by
  have h := OrbitalRecurrenceTransfer.fibre (ownerAct Q (r := r)) (cutAct Q E hE) (parent E)
    (parent_equivariant Q E hE) (Quotient.mk E o) hr
  exact OrbitalRecurrenceTransfer.image _ _ _ (fibre_surjective E o inside) (fibre_equivariant Q E hE o inside) h

section Native
variable [Finite S] [DecidableEq S] [∀ a b, Finite (A.Colour a b)] [∀ a, Countable (X a)] [Infinite (X s)]

/-- Every realized internal owner colour admits recurrence on its class
    site orbit in the wholly recurrent nonhard branch. The class may be a
    singleton and its colour may be the identity. -/
theorem relative (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hre : RecurrentRanks A) {r : B.Colour () ()} (z : ClassEdges E o r) :
    PointRecurrence (classAct Q E hE o (r := r)) := by
  let u : Site X (fun _ : Bool => s) := fun b => if b then Q.rep z.val.2.val else Q.rep z.val.1.val
  have hr : siteColour Q u = r := by
    change B.colour () () (Q.value (Q.rep z.val.1.val)) (Q.value (Q.rep z.val.2.val)) = r
    rw [Q.value_rep,Q.value_rep]
    exact z.property
  have recur := owner_recurrence Q u (full_edge_transitive hh)
    (NativeSiteRecurrence.point_recurrence hn hh hno hre (fun _ : Bool => inferInstance) u)
  rw [hr] at recur
  have inside (x : OwnerEdges B r) : E.r x.val.1 x.val.2 :=
    (hE _ _ _ _ (x.property.trans z.property.symm)).mpr
      (E.iseqv.trans (E.iseqv.symm z.val.1.property) z.val.2.property)
  exact relative_of_owner Q E hE o inside recur

end Native
end NspFormalization.RelativeSiteRecurrence
