import NspFormalization.DirectedWalks

namespace NspFormalization.AlternatingWalks
open DirectedWalks
universe u v w
variable {L : Type u} {R : Type v}

/-- The composite of one forward left/right relation and the converse of
    another. The middle point is a real witness, not a new orbital. -/
def Step (rho sigma : L → R → Prop) (a b : L) : Prop :=
  ∃ r, rho a r ∧ sigma b r

/-- Alternating paths retain a witness in the right action for each step. -/
inductive Walk (rho sigma : L → R → Prop) : L → Nat → L → Prop
  | nil (x : L) : Walk rho sigma x 0 x
  | cons {x y z : L} {n : Nat} (r : R) :
      rho x r → sigma y r → Walk rho sigma y n z → Walk rho sigma x (n+1) z

variable {rho sigma : L → R → Prop}

namespace Walk

theorem toDirected {x y : L} {n : Nat} (h : Walk rho sigma x n y) :
    Directed (Step rho sigma) x n y := by
  induction h with
  | nil x => exact .nil x
  | cons r h₁ h₂ _ ih => exact .cons ⟨r,h₁,h₂⟩ ih

theorem ofDirected {x y : L} {n : Nat} (h : Directed (Step rho sigma) x n y) :
    Walk rho sigma x n y := by
  induction h with
  | nil x => exact .nil x
  | cons he _ ih =>
    obtain ⟨r,h₁,h₂⟩ := he
    exact .cons r h₁ h₂ ih

theorem append {x y z : L} {m n : Nat} (h : Walk rho sigma x m y)
    (g : Walk rho sigma y n z) : Walk rho sigma x (m+n) z :=
  ofDirected (h.toDirected.append g.toDirected)

theorem reverse {x y : L} {n : Nat} (h : Walk rho sigma x n y) :
    Walk sigma rho y n x := by
  induction h with
  | nil x => exact .nil x
  | @cons x y z n r h₁ h₂ _ ih =>
    exact ih.append (.cons r h₂ h₁ (.nil x))

theorem transport (f : L → L) (g : R → R)
    (hrho : ∀ a b, rho a b → rho (f a) (g b))
    (hsigma : ∀ a b, sigma a b → sigma (f a) (g b))
    {x y : L} {n : Nat} (h : Walk rho sigma x n y) : Walk rho sigma (f x) n (f y) := by
  induction h with
  | nil x => exact .nil _
  | cons r h₁ h₂ _ ih => exact .cons (g r) (hrho _ _ h₁) (hsigma _ _ h₂) ih

end Walk

variable {G : Type w}

/-- Pair orbitals for a supplied action family. In the applications these
    maps are the actual simultaneous actions of ambient relabellings. -/
def PairOrbit (left : G → L → L) (a b x y : L) : Prop :=
  ∃ g, left g a = x ∧ left g b = y

def PointRecurrence (left : G → L → L) : Prop :=
  ∀ a b, ∃ n, Directed (PairOrbit left a b) b n a

/-- The composition is nonempty by transitivity on the middle action. -/
theorem step_nonempty (left : G → L → L) (right : G → R → R)
    (htrans : ∀ b c, ∃ g, right g b = c)
    (hsigma : ∀ g a b, sigma a b → sigma (left g a) (right g b))
    (hrho : ∃ a b, rho a b) (hs : ∃ a b, sigma a b) :
    ∃ a b, Step rho sigma a b := by
  obtain ⟨a,r,har⟩ := hrho
  obtain ⟨b,s,hbs⟩ := hs
  obtain ⟨g,hg⟩ := htrans s r
  exact ⟨a,left g b,r,har,by rw [← hg]; exact hsigma g b s hbs⟩

/-- All actual translates of an edge of the composition have an actual
    factorization through the middle action. -/
theorem orbit_step (left : G → L → L) (right : G → R → R)
    (hrho : ∀ g a b, rho a b → rho (left g a) (right g b))
    (hsigma : ∀ g a b, sigma a b → sigma (left g a) (right g b))
    {a b x y : L} (h : Step rho sigma a b) (ho : PairOrbit left a b x y) :
    Step rho sigma x y := by
  obtain ⟨r,h₁,h₂⟩ := h
  obtain ⟨g,ha,hb⟩ := ho
  exact ⟨right g r,by rw [← ha]; exact hrho g a r h₁,
    by rw [← hb]; exact hsigma g b r h₂⟩

/-- Nonempty invariant left/right relations with a transitive middle and
    left action, and returning point orbitals on the left, admit a positive
    alternating closed walk at every prescribed left point. No recurrence
    or homogeneity of a newly formed composition is assumed. -/
theorem positive_return (left : G → L → L) (right : G → R → R)
    (hleft : ∀ a b, ∃ g, left g a = b) (hright : ∀ a b, ∃ g, right g a = b)
    (hrecur : PointRecurrence left)
    (hrho : ∀ g a b, rho a b → rho (left g a) (right g b))
    (hsigma : ∀ g a b, sigma a b → sigma (left g a) (right g b))
    (hρ : ∃ a b, rho a b) (hσ : ∃ a b, sigma a b) (x : L) :
    ∃ n, 0 < n ∧ Walk rho sigma x n x := by
  obtain ⟨a,b,he⟩ := step_nonempty left right hright hsigma hρ hσ
  obtain ⟨g,hg⟩ := hleft a x
  have hstep : Step rho sigma x (left g b) :=
    orbit_step left right hrho hsigma he ⟨g,hg,rfl⟩
  obtain ⟨n,hn⟩ := hrecur x (left g b)
  have back : Directed (Step rho sigma) (left g b) n x :=
    hn.map id (fun _ _ h => orbit_step left right hrho hsigma hstep h)
  obtain ⟨r,h₁,h₂⟩ := hstep
  exact ⟨n+1,Nat.zero_lt_succ _,Walk.cons r h₁ h₂ (Walk.ofDirected back)⟩

/-- The reverse path has the same positive length, and its two roles are
    swapped. Both paths are available for the two copying directions. -/
theorem positive_both_directions (left : G → L → L) (right : G → R → R)
    (hleft : ∀ a b, ∃ g, left g a = b) (hright : ∀ a b, ∃ g, right g a = b)
    (hrecur : PointRecurrence left)
    (hrho : ∀ g a b, rho a b → rho (left g a) (right g b))
    (hsigma : ∀ g a b, sigma a b → sigma (left g a) (right g b))
    (hρ : ∃ a b, rho a b) (hσ : ∃ a b, sigma a b) (x : L) :
    ∃ n, 0 < n ∧ Walk rho sigma x n x ∧ Walk sigma rho x n x := by
  obtain ⟨n,hn,h⟩ := positive_return left right hleft hright hrecur hrho hsigma hρ hσ x
  exact ⟨n,hn,h,h.reverse⟩

end NspFormalization.AlternatingWalks
