import NspFormalization.RootedSquares
import NspFormalization.DirectedWalks

namespace NspFormalization.RootedTransport
open RootedSquares DirectedWalks
universe u v w k
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {J : S → Type v} (g : Assignment J X)
variable {s : S} (p : A.Colour s s)

def Orbital (x y : X s) : Prop := A.colour s s x y = p

def LeftSquare (x y : X s) : Prop :=
  ∃ z, Orbital p x z ∧ Orbital p y z

def RightSquare (x y : X s) : Prop :=
  ∃ z, Orbital p z x ∧ Orbital p z y

def Adjacent (x y : X s) : Prop := Orbital p x y ∨ Orbital p y x

/-- The labelling of a rooted type factors through its restricted square. -/
def SquareConstant {o : X s} {V : Type k} (f : Root (A := A) g o → V) : Prop :=
  ∀ x y, LeftSquare p x.val y.val → f x = f y

/-- Transport along an actual directed edge of rooted types. Equality of
    the two global self squares lets the new labelling again identify
    the restricted square. Both rooted types have total neighbours. -/
theorem forward {o b : X s} {V : Type k}
    (hJ : FiniteFamily J)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hsq : ∀ x y : X s, LeftSquare p x y ↔ RightSquare p x y)
    (he : Orbital p o b) (f : Root (A := A) g o → V)
    (hf : SquareConstant g p f) :
    ∃ h : Root (A := A) g b → V, SquareConstant g p h ∧
      (∀ x y, Orbital p x.val y.val → f x = h y) := by
  classical
  obtain ⟨_, total⟩ := rooted_total g hJ (fun _ => relocates_of_homogeneous hh) he
  let pred (y : Root (A := A) g b) : Root (A := A) g o := Classical.choose (total y)
  have hp (y : Root (A := A) g b) : Orbital p (pred y).val y.val :=
    Classical.choose_spec (total y)
  let h (y : Root (A := A) g b) : V := f (pred y)
  have agree (x : Root (A := A) g o) (y : Root (A := A) g b)
      (e : Orbital p x.val y.val) : f x = h y :=
    hf x (pred y) ⟨y.val,e,hp y⟩
  obtain ⟨_, sq⟩ := rooted_squares g hJ hn hh he
  refine ⟨h,?_,agree⟩
  intro y y' e
  obtain ⟨x,ex,ex'⟩ := (sq y y').mpr ((hsq y.val y'.val).mp e)
  exact (agree x y ex).symm.trans (agree x y' ex')

/-- The same transport in the reverse orientation, without changing
    which global self square the labelling identifies. -/
theorem backward {o b : X s} {V : Type k}
    (hJ : FiniteFamily J)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hsq : ∀ x y : X s, LeftSquare p x y ↔ RightSquare p x y)
    (he : Orbital p b o) (f : Root (A := A) g o → V)
    (hf : SquareConstant g p f) :
    ∃ h : Root (A := A) g b → V, SquareConstant g p h ∧
      (∀ x y, Orbital p y.val x.val → f x = h y) := by
  classical
  obtain ⟨total,_⟩ := rooted_total g hJ (fun _ => relocates_of_homogeneous hh) he
  let succ (y : Root (A := A) g b) : Root (A := A) g o := Classical.choose (total y)
  have hp (y : Root (A := A) g b) : Orbital p y.val (succ y).val :=
    Classical.choose_spec (total y)
  let h (y : Root (A := A) g b) : V := f (succ y)
  have agree (x : Root (A := A) g o) (y : Root (A := A) g b)
      (e : Orbital p y.val x.val) : f x = h y :=
    hf x (succ y) ((hsq x.val (succ y).val).mpr ⟨y.val,e,hp y⟩)
  obtain ⟨sq,_⟩ := rooted_squares g hJ hn hh he
  refine ⟨h,?_,agree⟩
  intro y y' e
  obtain ⟨x,ex,ex'⟩ := (sq y y').mpr e
  exact (agree x y ex).symm.trans (agree x y' ex')

/-- A single undirected bridge transports the same values both ways.
    The edge used for each point has the orientation of the given bridge. -/
theorem step {o b : X s} {V : Type k}
    (hJ : FiniteFamily J)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hsq : ∀ x y : X s, LeftSquare p x y ↔ RightSquare p x y)
    (he : Adjacent p o b) (f : Root (A := A) g o → V)
    (hf : SquareConstant g p f) :
    ∃ h : Root (A := A) g b → V, SquareConstant g p h ∧
      (∀ x, ∃ y, Adjacent p x.val y.val ∧ f x = h y) ∧
      (∀ y, ∃ x, Adjacent p x.val y.val ∧ f x = h y) := by
  rcases he with he | he
  · obtain ⟨h,hs,agree⟩ := forward g p hJ hn hh hsq he f hf
    obtain ⟨ht,ht'⟩ := rooted_total g hJ (fun _ => relocates_of_homogeneous hh) he
    exact ⟨h,hs,fun x => by
      obtain ⟨y,e⟩ := ht x
      exact ⟨y,Or.inl e,agree x y e⟩,
      fun y => by
        obtain ⟨x,e⟩ := ht' y
        exact ⟨x,Or.inl e,agree x y e⟩⟩
  · obtain ⟨h,hs,agree⟩ := backward g p hJ hn hh hsq he f hf
    obtain ⟨ht,ht'⟩ := rooted_total g hJ (fun _ => relocates_of_homogeneous hh) he
    exact ⟨h,hs,fun x => by
      obtain ⟨y,e⟩ := ht' x
      exact ⟨y,Or.inr e,agree x y e⟩,
      fun y => by
        obtain ⟨x,e⟩ := ht y
        exact ⟨x,Or.inr e,agree x y e⟩⟩

/-- Along a chosen finite walk of actual points, one common transported
    labelling works for every initial point. Each point can follow a walk
    of the same length and keep its value; all final values are obtained
    in this way as well. -/
theorem along {o b : X s} {V : Type k}
    (hJ : FiniteFamily J)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hsq : ∀ x y : X s, LeftSquare p x y ↔ RightSquare p x y)
    {n : Nat} (walk : Directed (Adjacent p) o n b)
    (f : Root (A := A) g o → V) (hf : SquareConstant g p f) :
    ∃ h : Root (A := A) g b → V, SquareConstant g p h ∧
      (∀ x, ∃ y, Directed (Adjacent p) x.val n y.val ∧ f x = h y) ∧
      (∀ y, ∃ x, Directed (Adjacent p) x.val n y.val ∧ f x = h y) := by
  induction walk with
  | nil a => exact ⟨f,hf,fun x => ⟨x,.nil _,rfl⟩,fun y => ⟨y,.nil _,rfl⟩⟩
  | @cons a b c n hab _ ih =>
    obtain ⟨m,hm,hfwd,hback⟩ := step g p hJ hn hh hsq hab f hf
    obtain ⟨h,hs,ht,ht'⟩ := ih m hm
    refine ⟨h,hs,?_,?_⟩
    · intro x
      obtain ⟨y,e,hy⟩ := hfwd x
      obtain ⟨z,w,hz⟩ := ht y
      exact ⟨z,.cons e w,hy.trans hz⟩
    · intro z
      obtain ⟨y,w,hz⟩ := ht' z
      obtain ⟨x,e,hy⟩ := hback y
      exact ⟨x,.cons e w,hy.trans hz⟩

/-- The initial labelling identifies the left square whenever it
    identifies every internal orbital edge and the type has such an edge.
    The shared successor is realized in the same actual rooted type. -/
theorem constant_of_edges {o : X s} {V : Type k}
    (hJ : FiniteFamily J)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (f : Root (A := A) g o → V)
    (existsEdge : ∃ a b : Root (A := A) g o, Orbital p a.val b.val)
    (hedge : ∀ a b, Orbital p a.val b.val → f a = f b) :
    SquareConstant g p f := by
  obtain ⟨a,b,e⟩ := existsEdge
  intro x y he
  have hx : SameRoot (A := A) g x.val a.val :=
    fun r j => (x.property r j).trans (a.property r j).symm
  have hy : SameRoot (A := A) g y.val a.val :=
    fun r j => (y.property r j).trans (a.property r j).symm
  obtain ⟨z,hz,ex,ey⟩ := (restricted_square g hJ hn hh hx hy e).mpr he
  let z' : Root (A := A) g o := ⟨z,fun r j => (hz r j).trans (b.property r j)⟩
  exact (hedge x z' ex).trans (hedge y z' ey).symm

/-- A square-constant labelling is constant along every internal orbital
    walk if the orbital is contained in the common self square. -/
theorem constant_along {o : X s} {V : Type k}
    (hsub : ∀ x y : X s, Orbital p x y → LeftSquare p x y)
    (f : Root (A := A) g o → V) (hf : SquareConstant g p f)
    {x y : Root (A := A) g o} {n : Nat}
    (hw : Directed (fun a b : Root (A := A) g o => Adjacent p a.val b.val) x n y) :
    f x = f y := by
  induction hw with
  | nil => rfl
  | cons e _ ih =>
    apply Eq.trans _ ih
    rcases e with e | e
    · exact hf _ _ (hsub _ _ e)
    · exact (hf _ _ (hsub _ _ e)).symm

end NspFormalization.RootedTransport
