import NspFormalization.ExteriorRankMenu
import NspFormalization.BracketPlacement

namespace NspFormalization.ReferenceRankPlacement
open CutGeometry RankTransversal RankOrdered RankSigns RankMenuGeometry TopCuts
open OrderPlacement OrderPlacement.LocalOrder Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {s : S}
variable {E F : Setoid (X s)} {h : Adjacent (A := A) E F} {o : X s}

abbrev Owner (h : Adjacent (A := A) E F) (o : X s) := Quotient (lowerCut h.upper o E)

/-- Read the parent class by the list of its actual cut colours. -/
def CutList (F : Setoid (X s)) (p : A.Colour s s) : Prop :=
  ∃ x y : X s, F.r x y ∧ A.colour s s x y = p

theorem cutList_iff {a b : X s} (hF : ColourInvariant (A.colour s s) F) :
    CutList (A := A) F (A.colour s s a b) ↔ F.r a b := by
  constructor
  · rintro ⟨x,y,hxy,hc⟩
    exact (hF _ _ _ _ hc).mp hxy
  · intro hab
    exact ⟨a,b,hab,rfl⟩

/-- Total readout of the actual ordered owners. The default outside the
    class is irrelevant; all order comparisons are guarded by membership. -/
noncomputable def value (h : Adjacent (A := A) E F) (o : X s) (x : X s) : Owner h o := by
  classical
  exact if hx : F.r o x then Quotient.mk _ (ofClass h.upper o ⟨x,hx⟩)
    else Quotient.mk _ (basePoint h.upper o)

theorem value_of_class {x : X s} (hx : F.r o x) : value h o x = Quotient.mk _ (ofClass h.upper o ⟨x,hx⟩) := by
  classical
  simp [value,hx]

variable (D : Data h o)

/-- An internal ordered rank supplies the actual one-sort LocalOrder API. -/
noncomputable def localOrder :
    letI := D.ownerOrder
    LocalOrder (StandardSortFactors.selfPalette A s)
      (unaryAssignment (s := ()) o) (Owner h o) := by
  letI := D.ownerOrder
  refine ⟨fun _ => value h o,fun _ _ _ => CutList F,fun _ _ => D.Forward,?_⟩
  intro t u x y hx hy
  cases t; cases u
  have hx' : F.r o x := (cutList_iff h.upper).mp (hx () ⟨⟨rfl⟩⟩)
  have hy' : F.r o y := (cutList_iff h.upper).mp (hy () ⟨⟨rfl⟩⟩)
  change value h o x < value h o y ↔ D.Forward (A.colour s s x y)
  rw [value_of_class hx',value_of_class hy',D.owner_lt]
  change (¬ E.r x y ∧ D.Forward (A.colour s s x y)) ↔ D.Forward (A.colour s s x y)
  exact ⟨And.right,fun hf => ⟨(rank_edge h (D.forward_rank hf) rfl).2,hf⟩⟩

theorem local_domain (t : Unit) (x : X s) :
    let _ := D.ownerOrder
    (localOrder D).Domain t x ↔ F.r o x := by
  let _ := D.ownerOrder
  cases t
  constructor
  · intro hx
    exact (cutList_iff h.upper).mp (hx () ⟨⟨rfl⟩⟩)
  · intro hx t j
    cases t
    rcases j with ⟨⟨hj⟩⟩
    exact (cutList_iff h.upper).mpr hx

/-- Membership in the same actual parent is read against any of its
    representatives, not only the original naming point. -/
def fibreLink :
    letI := D.ownerOrder
    (localOrder D).FibreLink () := by
  letI := D.ownerOrder
  refine ⟨fun _ => CutList F,?_⟩
  intro t x y hy
  have hy' := (local_domain D () y).mp hy
  cases t
  change (localOrder D).Domain () x ↔ CutList F (A.colour s s x y)
  rw [show (localOrder D).Domain () x ↔ F.r o x from local_domain D () x,cutList_iff h.upper]
  exact ⟨fun hx => F.iseqv.trans (F.iseqv.symm hx) hy',fun hx => F.iseqv.trans hy' (F.iseqv.symm hx)⟩

/-- Every forward colour of the exact transversal occurs on the chosen
    real fibre, and conversely. -/
theorem forward_iff (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (d : A.Colour s s) :
    let _ := D.ownerOrder
    (localOrder D).Forward (ref := ()) d ↔ D.Forward d := by
  let _ := D.ownerOrder
  constructor
  · rintro ⟨x,y,hx,hy,hxy,hc⟩
    have he := ((localOrder D).reads () () x y hx hy).mp hxy
    exact hc ▸ he
  · intro hd
    obtain ⟨x,y,hxy,hF,hE⟩ := D.forward_rank hd
    obtain ⟨a,b,hc,_⟩ := realized_class hh h o hxy hF hE
    have ha := (local_domain D () a.val).mpr (in_class a)
    have hb := (local_domain D () b.val).mpr (in_class b)
    refine ⟨a.val,b.val,ha,hb,((localOrder D).reads () () a.val b.val ha hb).mpr ?_,hc⟩
    exact hc.symm ▸ hd

/-- Freely ordered triangles of the transversal are actual fine triangles. -/
theorem triangleFreedom (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I) :
    let _ := D.ownerOrder
    (localOrder D).TriangleFreedom () := by
  let _ := D.ownerOrder
  change (localOrder D).TriangleFreedom ()
  intro p q r hp hq hr
  exact uniform_triangle D hh (D.forward_rank ((forward_iff D hh p).mp hp))
    (D.forward_rank ((forward_iff D hh q).mp hq)) (D.forward_rank ((forward_iff D hh r).mp hr))
    ⟨fun _ => (forward_iff D hh q).mp hq,fun _ => (forward_iff D hh p).mp hp⟩
    ⟨fun _ => (forward_iff D hh r).mp hr,fun _ => (forward_iff D hh p).mp hp⟩

section Native
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)] [Infinite (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (floor : AboveFloor A s E)
include hn hh hno floor

/-- The same-sort exterior menu and the same-side ordered triangles give
    one safe reference colour. Mixed-sort exterior anchors are not used. -/
theorem safeMenu (d : A.Colour s s) (hd : D.Forward d) :
    let _ := D.ownerOrder
    (localOrder D).SafeMenu (ref := ()) d := by
  let _ := D.ownerOrder
  change (localOrder D).SafeMenu (ref := ()) d
  intro t z x y hx hy hs
  cases t
  have hx' := (local_domain D () x).mp hx
  have hy' := (local_domain D () y).mp hy
  have hr := D.forward_rank hd
  have hr' := converse_rank hr
  change Triangle A s s s (A.colour s s z x) d (A.colour s s z y) ∧
    Triangle A s s s (A.colour s s z x) (A.converse s s d) (A.colour s s z y)
  rcases hs with hz | hz | hz
  · have hout : ¬ F.r o z := fun h => hz ((local_domain D () z).mpr h)
    have h₁ := ExteriorRankMenu.exterior_full_class hn hh hno h floor D hx' hy' hout hr
    have h₂ := ExteriorRankMenu.exterior_full_class hn hh hno h floor D hx' hy' hout hr'
    exact ⟨by simpa only [← A.colour_converse] using h₁.swap23.swap12,
      by simpa only [← A.colour_converse] using h₂.swap23.swap12⟩
  · by_cases hz' : F.r o z
    · have hdom := (local_domain D () z).mpr hz'
      have hp := ((localOrder D).reads () () z x hdom hx).mp hz.1
      have hq := ((localOrder D).reads () () z y hdom hy).mp hz.2
      exact ⟨(fork_swap D hh (D.forward_rank hp) (D.forward_rank hq) hr ⟨fun _ => hq,fun _ => hp⟩).1,
        (fork_swap D hh (D.forward_rank hp) (D.forward_rank hq) hr' ⟨fun _ => hq,fun _ => hp⟩).1⟩
    · have h₁ := ExteriorRankMenu.exterior_full_class hn hh hno h floor D hx' hy' hz' hr
      have h₂ := ExteriorRankMenu.exterior_full_class hn hh hno h floor D hx' hy' hz' hr'
      exact ⟨by simpa only [← A.colour_converse] using h₁.swap23.swap12,
        by simpa only [← A.colour_converse] using h₂.swap23.swap12⟩
  · by_cases hz' : F.r o z
    · have hdom := (local_domain D () z).mpr hz'
      have hp := ((localOrder D).reads () () x z hx hdom).mp hz.1
      have hq := ((localOrder D).reads () () y z hy hdom).mp hz.2
      have hp' : RankColour E F (A.colour s s z x) := by rw [A.colour_converse]; exact converse_rank (D.forward_rank hp)
      have hq' : RankColour E F (A.colour s s z y) := by rw [A.colour_converse]; exact converse_rank (D.forward_rank hq)
      have hnp : ¬ D.Forward (A.colour s s z x) := fun he => lt_asymm hz.1 (((localOrder D).reads () () z x hdom hx).mpr he)
      have hnq : ¬ D.Forward (A.colour s s z y) := fun he => lt_asymm hz.2 (((localOrder D).reads () () z y hdom hy).mpr he)
      have hs' : D.Forward (A.colour s s z x) ↔ D.Forward (A.colour s s z y) := ⟨fun he => (hnp he).elim,fun he => (hnq he).elim⟩
      exact ⟨(fork_swap D hh hp' hq' hr hs').1,(fork_swap D hh hp' hq' hr' hs').1⟩
    · have h₁ := ExteriorRankMenu.exterior_full_class hn hh hno h floor D hx' hy' hz' hr
      have h₂ := ExteriorRankMenu.exterior_full_class hn hh hno h floor D hx' hy' hz' hr'
      exact ⟨by simpa only [← A.colour_converse] using h₁.swap23.swap12,
        by simpa only [← A.colour_converse] using h₂.swap23.swap12⟩

/-- Move a whole finite reference tuple relative to actual reference bounds,
    preserving its entire fine diagram over a real frame of the same sort.
    Only the strict same-gap condition is needed at interior frame points;
    exterior frame points impose no additional condition. The relabelling
    is on the original multisorted template. -/
theorem move_reference {I B K : Type v} [Finite I] [Finite B] [Finite K]
    (e : I → X s) (p : B → X s) (q : K → X s) (target : B → Owner h o)
    (hp : ∀ i, F.r o (p i)) (hq : ∀ j, F.r o (q j)) :
    let _ := D.ownerOrder
    Function.Injective target → Function.Injective (fun j => value h o (q j)) →
    (∀ i j, value h o (p i) < value h o (p j) ↔ target i < target j) →
    (∀ i j, target i ≠ value h o (q j)) →
    (∀ t i j, F.r o (e t) →
      (value h o (e t) < value h o (p i) ∧ value h o (e t) < value h o (q j)) ∨
      (value h o (p i) < value h o (e t) ∧ value h o (q j) < value h o (e t))) →
    ∃ b : Relabelling A, (∀ t, b.forward s (e t) = e t) ∧
      ∀ i j, F.r o (b.forward s (p i)) ∧
        (value h o (b.forward s (p i)) < value h o (q j) ↔ target i < value h o (q j)) ∧
        (value h o (q j) < value h o (b.forward s (p i)) ↔ value h o (q j) < target i) := by
  classical
  let _ := D.ownerOrder
  dsimp only
  intro hpi hqi horder hsep hside
  let C := localOrder D
  let J : Unit → Type v := fun _ => I
  let f : Assignment J (fun _ => X s) := fun _ => e
  let : Fintype I := Fintype.ofFinite I
  have hf : FiniteFamily J := ⟨Finset.univ.toList.map (fun i : I => (⟨(),i⟩ : Sigma J)),by rintro ⟨⟨⟩,i⟩; simp⟩
  let _ : NoMaxOrder (Owner h o) := D.noMax
  obtain ⟨v',hv'⟩ := exists_gt (value h o o)
  obtain ⟨z,rfl⟩ := Quotient.mk_surjective v'
  have hz : F.r o z.val := in_class z
  have hv : value h o z.val = Quotient.mk _ z := by
    rw [value_of_class hz]
    rfl
  let d := A.colour s s o z.val
  have hd : D.Forward d := (C.reads () () o z.val ((local_domain D () o).mpr (F.iseqv.refl o))
    ((local_domain D () z.val).mpr hz)).mp (by change value h o o < value h o z.val; rwa [hv])
  have sides : ∀ t (x : J t) i j, C.SameSide (ref := ()) t (f t x) (p i) (q j) := by
    intro t x i j
    cases t
    by_cases h' : F.r o (e x)
    · exact Or.inr (hside x i j h')
    · exact Or.inl (fun he => h' ((local_domain D () (e x)).mp he))
  obtain ⟨a,ha,hm⟩ := C.move_reference f hf (fibreLink D) (StandardSortFactors.self_normal hn)
    (StandardSortFactors.self_homogeneous hh) (triangleFreedom D hh) d ((forward_iff D hh d).mpr hd)
    (SafeMenu.over C (safeMenu D hn hh hno floor d hd) f) p q target
    (fun i => (local_domain D () (p i)).mpr (hp i)) (fun j => (local_domain D () (q j)).mpr (hq j))
    hpi hqi horder hsep sides
  let typ : I ⊕ B → S := fun _ => s
  let old : (i : I ⊕ B) → X (typ i) := Sum.elim e p
  let new : (i : I ⊕ B) → X (typ i) := fun i => a.forward () (old i)
  have agree : ∀ t u (i : Slot typ t) (j : Slot typ u),
      A.colour t u (pack typ old t i) (pack typ old u j) = A.colour t u (pack typ new t i) (pack typ new u j) := by
    rintro t u ⟨i,hi⟩ ⟨j,hj⟩
    subst t; subst u
    exact (a.preserves () () (old i) (old j)).symm
  obtain ⟨b,hb⟩ := relocates_of_homogeneous hh (slot_finite typ) (pack typ old) (pack typ new) agree
  refine ⟨b,fun t => ?_,fun i j => ?_⟩
  · have he : b.forward s (e t) = a.forward () (e t) := hb s (slot typ (.inl t))
    exact he.trans (ha () t)
  · have he : b.forward s (p i) = a.forward () (p i) := hb s (slot typ (.inr i))
    rw [he]
    exact ⟨(local_domain D () _).mp (hm i j).1,(hm i j).2⟩

end Native
end NspFormalization.ReferenceRankPlacement
