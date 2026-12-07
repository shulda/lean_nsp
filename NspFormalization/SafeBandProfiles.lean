import NspFormalization.SafeNativeRowCompiler
import NspFormalization.ProfileNormalization

namespace NspFormalization.SafeBandProfiles
open OrderPlacement OrderPlacement.LocalOrder SafeNativeRowCompiler
open ExteriorProfiles ProfileNormalization TwoBlockRepair ComponentRepair
universe v a
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {J : S → Type v} {g : Assignment J X} {Q : Type a} [LinearOrder Q]
variable (L : LocalOrder A g Q) (D : DomainReader L)

/-- The two actual domain tests make the exterior rule symmetric, even
    on palette entries which are not realized by a strict edge. -/
def exteriorRule : Rule A Unit where
  outside _ s t e := ¬ (D.allowed s e.1 e.2.1 ∧ D.allowed t e.1 e.2.2)
  symmetric _ s t e := by
    change ¬ (D.allowed t e.1 e.2.2 ∧ D.allowed s e.1 e.2.1) ↔ _
    rw [and_comm]

theorem exactOutside : ExactOutside L (exteriorRule L D) () := by
  intro s t r x y z hx hy _
  change ¬ (D.allowed s r (A.colour s r x z) ∧ D.allowed t r (A.colour t r y z)) ↔ _
  rw [D.reads s r x z hx,D.reads t r y z hy,and_self]

/-- Any participating sort can provide the actual anchor for repair. -/
def fibreLink (ref : S) : L.FibreLink ref where
  sameList t c := D.allowed ref t (A.converse t ref c)
  reads t x y hy := by
    rw [← A.colour_converse]
    exact (D.reads ref t y x hy).symm

/-- Exact profile witnesses at the given actual edge. -/
theorem profile_iff_exterior (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    {s t : S} {x : X s} {y : X t} (hx : L.Domain s x) (hy : L.Domain t y)
    (hne : L.value s x ≠ L.value t y) (e : Entry A s t) :
    (exteriorRule L D).Profile () (A.colour s t x y) e ↔
    ∃ z : X e.1, ¬ L.Domain e.1 z ∧ A.colour s e.1 x z = e.2.1 ∧ A.colour t e.1 y z = e.2.2 := by
  constructor
  · intro h
    obtain ⟨z,hx',hy'⟩ := (exteriorRule L D).witness () hh x y h
    refine ⟨z,(exactOutside L D s t e.1 x y z hx hy hne).mp ?_,hx',hy'⟩
    change ¬ (D.allowed s e.1 (A.colour s e.1 x z) ∧ D.allowed t e.1 (A.colour t e.1 y z))
    rw [hx',hy']; exact h.1
  · rintro ⟨z,hz,hx',hy'⟩
    have hp := (exteriorRule L D).actual_entry () x y z ((exactOutside L D s t e.1 x y z hx hy hne).mpr hz)
    have he : Rule.spokes (A := A) x y z = e := by
      cases e with
      | mk r pair => cases pair; simp_all [Rule.spokes]
    rwa [he] at hp

end NspFormalization.SafeBandProfiles
