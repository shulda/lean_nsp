import NspFormalization.OneSidedSpokes
import NspFormalization.MixedSpokeSquares
import NspFormalization.RootedCopy

namespace NspFormalization.ResetFrameFold
open BinaryExtraction CutGeometry RootedSquares OrderPlacement RootedGrid
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {J : S → Type v} (g : Assignment J X) {s : S}

/-- The diagonal of a list polymorphism preserves the entire finite diagram.
    Actual finite homogeneity therefore normalizes it on a real frame. -/
theorem normalize {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (hJ : FiniteFamily J) (hh : Relocates A J) :
    ∃ a : Relabelling A, Pins g (postcompose a f) := by
  have h : ∀ t r i j, A.colour t r (f t (diagonal (g t i))) (f r (diagonal (g r j))) =
      A.colour t r (g t i) (g r j) := by
    intro t r i j
    obtain ⟨k,hk⟩ := hf (⟨t,diagonal (g t i)⟩,⟨r,diagonal (g r j)⟩)
    exact hk
  obtain ⟨a,ha⟩ := hh hJ (fun t i => f t (diagonal (g t i))) g h
  exact ⟨a,ha⟩

variable {E : Setoid (X s)} (hE : ColourInvariant (A.colour s s) E)

include hE in
/-- A common postcomposition fixes the real anchors and the named class
    representative on the diagonal, preserving every combined edge colour. -/
theorem class_combine {f : Operation X 2} (hf : ListPreserving A f)
    (hJ : FiniteFamily J) (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (o : X s) : ∃ k : X s → X s → X s,
    (∀ x y, E.r o x → E.r o y → E.r o (k x y)) ∧
    ∀ x y t j, A.colour s t (k x y) (g t j) =
      A.colour s t (combine f s x y) (combine f t (g t j) (g t j)) := by
  obtain ⟨a,ha⟩ := normalize (A := A) (withFrame g (unaryAssignment o)) hf
    (hJ.sum (refSlot_finite s)) (relocates_of_homogeneous hh)
  have ho : a.forward s (combine f s o o) = o := by
    have he := ha s (.inr ⟨⟨rfl⟩⟩)
    change a.forward s (f s (diagonal o)) = o at he
    change a.forward s (f s (two o o)) = o
    rw [show two o o = diagonal o from by funext i; rcases fin2_cases i with rfl | rfl <;> simp [diagonal]]
    exact he
  have hg (t : S) (j : J t) : a.forward t (combine f t (g t j) (g t j)) = g t j := by
    have he := ha t (.inl j)
    change a.forward t (f t (diagonal (g t j))) = g t j at he
    change a.forward t (f t (two (g t j) (g t j))) = g t j
    rw [show two (g t j) (g t j) = diagonal (g t j) from by funext i; rcases fin2_cases i with rfl | rfl <;> simp [diagonal]]
    exact he
  refine ⟨fun x y => a.forward s (combine f s x y),?_,?_⟩
  · intro x y hx hy
    rw [← ho]
    have he := a.preserves s s (combine f s o o) (combine f s x y)
    apply (hE _ _ _ _ he).mpr
    rcases output_choice hf (o,x) (o,y) with h | h
    · exact (hE _ _ _ _ h).mpr hx
    · exact (hE _ _ _ _ h).mpr hy
  · intro x y t j
    calc
      _ = A.colour s t (a.forward s (combine f s x y)) (a.forward t (combine f t (g t j) (g t j))) := by rw [hg]
      _ = _ := a.preserves _ _ _ _

/-- A finite family of predicates admits a simultaneous witness if there
    is a witness for each separately and a binary combination preserves
    each already attained predicate in either input position. -/
theorem fold_list {I α : Type*} (P : α → Prop) (G : I → α → Prop)
    (o : α) (ho : P o) (k : α → α → α)
    (hk : ∀ x y, P x → P y → P (k x y))
    (hex : ∀ i, ∃ x, P x ∧ G i x)
    (hleft : ∀ i x y, P x → P y → G i x → G i (k x y))
    (hright : ∀ i x y, P x → P y → G i y → G i (k x y))
    (L : List I) : ∃ x, P x ∧ ∀ i ∈ L, G i x := by
  induction L with
  | nil => exact ⟨o,ho,by simp⟩
  | cons i L ih =>
    obtain ⟨x,hx,hxs⟩ := ih
    obtain ⟨y,hy,hyi⟩ := hex i
    refine ⟨k x y,hk x y hx hy,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hright j x y hx hy hyi
    · exact hleft j x y hx hy (hxs j hj)

include hE in
/-- Simultaneous attainment in a real cut class. The preservation input
    is checked on two actual fine spokes from that same one-sided record;
    in particular no quotient extension or quotient homogeneity is used. -/
theorem simultaneous {f : Operation X 2} (hf : ListPreserving A f)
    (hJ : FiniteFamily J) (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (o : X s) (Good : ∀ t, A.Colour s t → Prop)
    (hex : ∀ t j, ∃ x, E.r o x ∧ Good t (A.colour s t x (g t j)))
    (hkeep : ∀ t (x y : X s) (z : X t), E.r x y →
      (Good t (A.colour s t x z) ∨ Good t (A.colour s t y z)) →
      Good t (A.colour s t (combine f s x y) (combine f t z z))) :
    ∃ x, E.r o x ∧ ∀ t j, Good t (A.colour s t x (g t j)) := by
  obtain ⟨k,hk,hcol⟩ := class_combine g hE hf hJ hh o
  obtain ⟨L,hL⟩ := hJ
  let G (i : Sigma J) (x : X s) := Good i.1 (A.colour s i.1 x (g i.1 i.2))
  have keep (i : Sigma J) (x y : X s) (hx : E.r o x) (hy : E.r o y)
      (h : G i x ∨ G i y) : G i (k x y) := by
    change Good i.1 (A.colour s i.1 (k x y) (g i.1 i.2))
    rw [hcol]
    exact hkeep i.1 x y (g i.1 i.2) (E.iseqv.trans (E.iseqv.symm hx) hy) h
  obtain ⟨x,hx,hgood⟩ := fold_list (E.r o) G o (E.iseqv.refl o) k hk
    (fun i => hex i.1 i.2) (fun i x y hx hy h => keep i x y hx hy (Or.inl h))
    (fun i x y hx hy h => keep i x y hx hy (Or.inr h)) L
  exact ⟨x,hx,fun t j => hgood ⟨t,j⟩ (hL _)⟩

/-- Attach one real point to an arbitrary finite multisorted real frame.
    Each pair of prescribed spokes is required to have an actual triangle.
    The old frame may contain coincidences, including with the new point. -/
theorem attach (hJ : FiniteFamily J) (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (a : X s) (p : ∀ t, J t → A.Colour t s)
    (tri : ∀ t r i j, Triangle A t r s (A.colour t r (g t i) (g r j)) (p r j) (p t i)) :
    ∃ b : X s, ∀ t i, A.colour t s (g t i) b = p t i := by
  classical
  let G := unaryAssignment a
  have pairs (t r : S) (i : J t) (j : J r) : ∃ x : X t, ∃ y : X r,
      A.colour t r x y = A.colour t r (g t i) (g r j) ∧
      A.colour t s x a = p t i ∧ A.colour r s y a = p r j := by
    obtain ⟨x,y,b,hxy,hy,hx⟩ := tri t r i j
    obtain ⟨e,_,he⟩ := full_edge_transitive hh s s (b,b) (a,a)
      (((A.identity_iff _ _ _).mpr rfl).trans ((A.identity_iff _ _ _).mpr rfl).symm)
    have hb : e.forward s b = a := congrArg Prod.fst he
    exact ⟨e.forward t x,e.forward r y,(e.preserves _ _ _ _).trans hxy,
      by rw [← hb,e.preserves,hx],by rw [← hb,e.preserves,hy]⟩
  let roots (t : S) (i : J t) : X t := Classical.choose (pairs t t i i)
  have hroot (t : S) (i : J t) : A.colour t s (roots t i) a = p t i := by
    obtain ⟨y,_,hx,_⟩ := Classical.choose_spec (pairs t t i i)
    exact hx
  have same {t : S} {x y : X t} (h : A.colour t s x a = A.colour t s y a) :
      SameRoot (A := A) G x y := by
    rintro r ⟨⟨hr⟩⟩
    subst r
    change A.colour s t a x = A.colour s t a y
    rw [A.colour_converse t s x a,A.colour_converse t s y a,h]
  have read {t : S} {x y : X t} (h : SameRoot (A := A) G x y) :
      A.colour t s x a = A.colour t s y a := by
    have he : A.colour s t a x = A.colour s t a y := h s ⟨⟨rfl⟩⟩
    rw [A.colour_converse s t a x,A.colour_converse s t a y,he]
  have hav : RootedCopy.Available (A := A) G g roots := by
    intro t r i j
    obtain ⟨x,y,hxy,hx,hy⟩ := pairs t r i j
    exact ⟨x,y,same (hx.trans (hroot t i).symm),same (hy.trans (hroot r j).symm),hxy⟩
  obtain ⟨f,hf,hr⟩ := RootedCopy.copy G (refSlot_finite s) hJ hn hh hav
  obtain ⟨e,he⟩ := relocates_of_homogeneous hh hJ f g hf
  refine ⟨e.forward s a,fun t i => ?_⟩
  rw [← he t i,e.preserves]
  exact (read (hr t i)).trans (hroot t i)


include hE in
/-- A common internal menu colour suffices for actual alignment of two
    cut values over the entire real frame. Each mixed triangle is witnessed
    separately; triangle normality supplies the common representative. -/
theorem align_from_menus {F : Setoid (X s)} (hJ : FiniteFamily J)
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (x y : X s) {d : A.Colour s s}
    (hd : OneSidedSpokes.Internal (A := A) E F d)
    (hmenu : ∀ t i, OneSidedSpokes.Menu E F (A.colour s t x (g t i))
      (A.colour s t y (g t i)) d) :
    ∃ a : Relabelling A, (∀ t i, a.forward t (g t i) = g t i) ∧ E.r (a.forward s x) y := by
  let G := withFrame g (unaryAssignment x)
  let p (t : S) (i : FrameAnd J (RefSlot.{u,v} s) t) : A.Colour t s :=
    match i with
    | .inl i => A.colour t s (g t i) y
    | .inr i => i.down.down ▸ d
  have tr (t r : S) (i : FrameAnd J (RefSlot.{u,v} s) t)
      (j : FrameAnd J (RefSlot.{u,v} s) r) :
      Triangle A t r s (A.colour t r (G t i) (G r j)) (p r j) (p t i) := by
    rcases i with i|⟨⟨⟨hi⟩⟩⟩ <;> rcases j with j|⟨⟨⟨hj⟩⟩⟩
    · exact ⟨g t i,g r j,y,rfl,rfl,rfl⟩
    · subst r
      obtain ⟨a,b,c,_,_,hab,hac,hbc⟩ := hmenu t i
      refine ⟨c,a,b,?_,hab,?_⟩
      · change A.colour t s c a = A.colour t s (g t i) x
        rw [A.colour_converse s t a c,A.colour_converse s t x (g t i),hac]
      · change A.colour t s c b = A.colour t s (g t i) y
        rw [A.colour_converse s t b c,A.colour_converse s t y (g t i),hbc]
    · subst t
      obtain ⟨a,b,c,_,_,hab,hac,hbc⟩ := hmenu r j
      refine ⟨a,c,b,hac,?_,hab⟩
      change A.colour r s c b = A.colour r s (g r j) y
      rw [A.colour_converse s r b c,A.colour_converse s r y (g r j),hbc]
    · subst t; subst r
      obtain ⟨a,b,_,_,hab⟩ := hd
      refine ⟨a,a,b,?_,hab,hab⟩
      change A.colour s s a a = A.colour s s x x
      rw [(A.identity_iff _ _ _).mpr rfl,(A.identity_iff _ _ _).mpr rfl]
  obtain ⟨z,hz⟩ := attach G (hJ.sum (refSlot_finite s)) hn hh x p tr
  have hxz : E.r x z := by
    obtain ⟨a,b,he,_,hab⟩ := hd
    exact (hE _ _ _ _ ((hz s (.inr ⟨⟨rfl⟩⟩)).trans hab.symm)).mpr he
  have hroot : SameRoot (A := A) g z y := fun t i => hz t (.inl i)
  obtain ⟨a,hfix,ha⟩ := (sameRoot_iff_orbit g hJ (fun I => relocates_of_homogeneous (J := I) hh) z y).mp hroot
  exact ⟨a,hfix,by rw [← ha]; exact (hE _ _ _ _ (a.preserves s s x z)).mpr hxz⟩

include hE in
/-- The complete finite-frame step from separate good representatives,
    their binary preservation, and one shared internal menu colour. -/
theorem alignment {F : Setoid (X s)} {f : Operation X 2} (hf : ListPreserving A f)
    (hJ : FiniteFamily J) (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (Good : ∀ t, A.Colour s t → Prop)
    (hex : ∀ (o : X s) t j, ∃ x, E.r o x ∧ Good t (A.colour s t x (g t j)))
    (hkeep : ∀ t (x y : X s) (z : X t), E.r x y →
      (Good t (A.colour s t x z) ∨ Good t (A.colour s t y z)) →
      Good t (A.colour s t (combine f s x y) (combine f t z z)))
    (x y : X s) (hrecord : ∀ t i, OneSidedSpokes.Lift E (A.colour s t x (g t i))
      (A.colour s t y (g t i)))
    {d : A.Colour s s} (hd : OneSidedSpokes.Internal (A := A) E F d)
    (hcommon : ∀ t (p q : A.Colour s t), Good t p → Good t q → OneSidedSpokes.Lift E p q →
      OneSidedSpokes.Menu E F p q d) :
    ∃ a : Relabelling A, (∀ t i, a.forward t (g t i) = g t i) ∧ E.r (a.forward s x) y := by
  obtain ⟨x',hx,hx'⟩ := simultaneous g hE hf hJ hh x Good (hex x) hkeep
  obtain ⟨y',hy,hy'⟩ := simultaneous g hE hf hJ hh y Good (hex y) hkeep
  have ht := full_edge_transitive (A := A) hh
  have hmenu (t : S) (i : J t) : OneSidedSpokes.Menu E F
      (A.colour s t x' (g t i)) (A.colour s t y' (g t i)) d := by
    apply hcommon t _ _ (hx' t i) (hy' t i)
    apply OneSidedSpokes.trans hE ht (q := A.colour s t x (g t i))
      (⟨x',x,g t i,E.iseqv.symm hx,rfl,rfl⟩)
    exact OneSidedSpokes.trans hE ht (hrecord t i) ⟨y,y',g t i,hy,rfl,rfl⟩
  obtain ⟨a,ha,he⟩ := align_from_menus g hE hJ hn hh x' y' hd hmenu
  exact ⟨a,ha,E.iseqv.trans ((hE _ _ _ _ (a.preserves s s x x')).mpr hx)
    (E.iseqv.trans he (E.iseqv.symm hy))⟩

end NspFormalization.ResetFrameFold
