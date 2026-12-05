import NspFormalization.OwnerQuotient
import NspFormalization.SelfSquares

namespace NspFormalization.PacketSquares
open PacketSwaps BinaryExtraction CutGeometry SelfSquares RootedGrid
open CoordinateCharts.Coordinate (HasNAEObstruction)
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X} {s : S}
variable (P : Packet A s) (he : (full A).EdgeTransitive) (hno : ¬ HasNAEObstruction A)

/-- An external fine colour has exactly one owner colour, and that
    owner colour has exactly the original external fine lift. -/
theorem external_iff (p : P.External) (x y : X s) :
    A.colour s s x y = p.val ↔ P.qcolour he hno (P.owner x) (P.owner y) = some p := by
  rw [P.qcolour_owner]
  constructor
  · intro h
    rw [h]
    exact P.read_fine (some p)
  · intro h
    have hm : A.colour s s x y ≠ P.m := by
      intro hm
      rw [hm,P.read_mate] at h
      cases h
    exact (P.fine_read _ hm).symm.trans (congrArg P.fine h)

theorem occurs_iff (p : P.External) :
    Occurs (A := A) p.val ↔ Occurs (A := P.ownerPalette he hno) (s := ()) (some p) := by
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨P.owner x,P.owner y,(external_iff P he hno p x y).mp h⟩
  · rintro ⟨a,b,h⟩
    obtain ⟨x,rfl⟩ := P.owner_onto a
    obtain ⟨y,rfl⟩ := P.owner_onto b
    exact ⟨x,y,(external_iff P he hno p x y).mpr h⟩

/-- Common successors are computed on the actual fine points by pulling
    back the repeated square on the single owner sort. -/
theorem out_pullback (p : P.External) (x y : X s) :
    OutSquare (A := A) p.val x y ↔
    OutSquare (A := P.ownerPalette he hno) (s := ()) (some p) (P.owner x) (P.owner y) := by
  constructor
  · rintro ⟨z,h,h'⟩
    exact ⟨P.owner z,(external_iff P he hno p x z).mp h,(external_iff P he hno p y z).mp h'⟩
  · rintro ⟨a,h,h'⟩
    obtain ⟨z,rfl⟩ := P.owner_onto a
    exact ⟨z,(external_iff P he hno p x z).mpr h,(external_iff P he hno p y z).mpr h'⟩

theorem in_pullback (p : P.External) (x y : X s) :
    InSquare (A := A) p.val x y ↔
    InSquare (A := P.ownerPalette he hno) (s := ()) (some p) (P.owner x) (P.owner y) := by
  constructor
  · rintro ⟨z,h,h'⟩
    exact ⟨P.owner z,(external_iff P he hno p z x).mp h,(external_iff P he hno p z y).mp h'⟩
  · rintro ⟨a,h,h'⟩
    obtain ⟨z,rfl⟩ := P.owner_onto a
    exact ⟨z,(external_iff P he hno p z x).mpr h,(external_iff P he hno p z y).mpr h'⟩

/-- At the bottom matching the two repeated mate squares are equality,
    not the packet relation. -/
theorem mate_square (x y : X s) :
    (OutSquare (A := A) P.m x y ↔ x = y) ∧
    (InSquare (A := A) P.m x y ↔ x = y) := by
  constructor
  · constructor
    · rintro ⟨z,h,h'⟩
      exact P.involutive.injective (((P.reads x z).mp h).symm.trans ((P.reads y z).mp h'))
    · rintro rfl
      exact ⟨P.mate x,(P.reads _ _).mpr rfl,(P.reads _ _).mpr rfl⟩
  · constructor
    · rintro ⟨z,h,h'⟩
      exact ((P.reads z x).mp h).trans ((P.reads z y).mp h').symm
    · rintro rfl
      exact ⟨P.mate x,(P.reads _ _).mpr (P.involutive x).symm,(P.reads _ _).mpr (P.involutive x).symm⟩

include he hno

/-- Every realized external repeated square contains the entire packet
    relation, including both representatives. No injection is needed
    for this consequence of external saturation. -/
theorem packet_le_out (ha : PointAlign (A.colour s s)) {p : P.External}
    (hp : Occurs (A := A) p.val) : LeRel P.Domain (OutSquare (A := A) p.val) := by
  obtain ⟨a,b,hab⟩ := hp
  intro x y hxy
  obtain ⟨e,ea,hcol⟩ := ha a x
  have h : A.colour s s x (e b) = p.val := by rw [← ea,hcol,hab]
  have hd : ¬ P.Domain x (e b) := by
    intro hd
    rcases (P.domain_iff _ _).mp hd with hi | hm
    · exact p.property.1 (h.symm.trans hi)
    · exact p.property.2 (h.symm.trans hm)
  rcases hxy with rfl | rfl
  · exact ⟨e b,h,h⟩
  · exact ⟨e b,h,(P.external_left he hno hd).trans h⟩

theorem packet_le_in (ha : PointAlign (A.colour s s)) {p : P.External}
    (hp : Occurs (A := A) p.val) : LeRel P.Domain (InSquare (A := A) p.val) := by
  obtain ⟨a,b,hab⟩ := hp
  intro x y hxy
  obtain ⟨e,eb,hcol⟩ := ha b x
  have h : A.colour s s (e a) x = p.val := by rw [← eb,hcol,hab]
  have hd : ¬ P.Domain (e a) x := by
    intro hd
    rcases (P.domain_iff _ _).mp hd with hi | hm
    · exact p.property.1 (h.symm.trans hi)
    · exact p.property.2 (h.symm.trans hm)
  rcases hxy with rfl | rfl
  · exact ⟨e a,h,h⟩
  · exact ⟨e a,h,(P.external_right he hno hd).trans h⟩

variable {f : Operation (fun _ : Unit => P.Owner) 2}
variable (hf : ListPreserving (P.ownerPalette he hno) f)
variable (hc : Canonical (P.ownerPalette he hno) f) (hi : Function.Injective (f ()))
variable (ha : PairAlign (P.qcolour he hno))

include hf hi

include ha in
/-- Every external orbital is contained in both its actual fine squares. -/
theorem external_out_contains {p : P.External} {x y : X s}
    (h : A.colour s s x y = p.val) : OutSquare (A := A) p.val x y :=
  (out_pullback P he hno p x y).mpr
    (SelfSquares.out_contains (A := P.ownerPalette he hno) hf hi ha ((external_iff P he hno p x y).mp h))

include ha in
theorem external_in_contains {p : P.External} {x y : X s}
    (h : A.colour s s x y = p.val) : InSquare (A := A) p.val x y :=
  (in_pullback P he hno p x y).mpr
    (SelfSquares.in_contains (A := P.ownerPalette he hno) hf hi ha ((external_iff P he hno p x y).mp h))

include hc ha in
theorem external_squares_equal {p : P.External} (hp : Occurs (A := A) p.val) :
    OutSquare (A := A) p.val = InSquare (A := A) p.val := by
  funext x y
  apply propext
  rw [out_pullback P he hno p x y,in_pullback P he hno p x y]
  rw [SelfSquares.squares_equal hf hc hi ha ((occurs_iff P he hno p).mp hp)]

include hc ha in
theorem external_squares_nested {p q : P.External}
    (hp : Occurs (A := A) p.val) (hq : Occurs (A := A) q.val) :
    LeRel (OutSquare (A := A) p.val) (OutSquare (A := A) q.val) ∨
    LeRel (OutSquare (A := A) q.val) (OutSquare (A := A) p.val) := by
  rcases SelfSquares.squares_nested hf hc hi ha ((occurs_iff P he hno p).mp hp)
      ((occurs_iff P he hno q).mp hq) with h | h
  · exact Or.inl (fun x y e => (out_pullback P he hno q x y).mpr
      (h _ _ ((out_pullback P he hno p x y).mp e)))
  · exact Or.inr (fun x y e => (out_pullback P he hno p x y).mpr
      (h _ _ ((out_pullback P he hno q x y).mp e)))

/-- Long external lines are realized on fine points, not merely on
    formal owner labels. The actual representative map suffices for the
    three-point line, then ordinary triangle normality supplies all lengths. -/
theorem external_monoLine_three {p : P.External} (hp : Occurs (A := A) p.val) :
    ∃ l : Fin 3 → X s, MonoLine (A := A) p.val l := by
  obtain ⟨l,hl⟩ := SelfSquares.monoLine_three hf hi ((occurs_iff P he hno p).mp hp)
  refine ⟨fun i => P.representative (l i),fun i j hij => ?_⟩
  apply (external_iff P he hno p _ _).mpr
  rw [P.owner_representative,P.owner_representative]
  exact hl i j hij

theorem external_monoLine (hn : ∀ I : S → Type v, TriangleNormal A I)
    {p : P.External} (hp : Occurs (A := A) p.val) (N : Nat) :
    ∃ l : Fin N → X s, MonoLine (A := A) p.val l := by
  obtain ⟨l,hl⟩ := external_monoLine_three P he hno hf hi hp
  exact monoLine_of_triangle hn p.property.1 hl N

theorem external_class_monoLine (hn : ∀ I : S → Type v, TriangleNormal A I)
    {E : Setoid (X s)} (hE : ColourInvariant (A.colour s s) E)
    (hpt : PointAlign (A.colour s s)) (o : X s) {p : P.External}
    (hp : Inside (A := A) E p.val) (N : Nat) :
    ∃ l : Fin N → X s, MonoLine (A := A) p.val l ∧ ∀ j, E.r o (l j) := by
  obtain ⟨l,hl⟩ := external_monoLine_three P he hno hf hi (inside_occurs hp)
  exact class_monoLine_of_triangle hn hE hpt o p.property.1 hl hp N

include hc ha

/-- The nonempty realized external part of a cut has a largest square.
    We enumerate only external colours; the mate square is an exception. -/
theorem largest_external_square [Finite (A.Colour s s)] (E : Setoid (X s))
    (hL : ∃ p : P.External, Inside (A := A) E p.val) :
    ∃ p : P.External, Inside (A := A) E p.val ∧ ∀ q : P.External,
      Inside (A := A) E q.val → LeRel (OutSquare (A := A) q.val) (OutSquare (A := A) p.val) := by
  classical
  have hm (l : List P.External) : ∃ p : P.External, Inside (A := A) E p.val ∧
      ∀ q ∈ l, Inside (A := A) E q.val → LeRel (OutSquare (A := A) q.val) (OutSquare (A := A) p.val) := by
    induction l with
    | nil =>
      obtain ⟨p,hp⟩ := hL
      exact ⟨p,hp,by simp⟩
    | cons c cs ih =>
      obtain ⟨p,hp,hm⟩ := ih
      by_cases h : Inside (A := A) E c.val
      · rcases external_squares_nested P he hno hf hc hi ha (inside_occurs h) (inside_occurs hp) with hl | hr
        · refine ⟨p,hp,fun q hq hq' => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hl
          · exact hm q hq hq'
        · refine ⟨c,h,fun q hq hq' => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact fun _ _ he => he
          · exact fun a b he => hr a b (hm q hq hq' a b he)
      · refine ⟨p,hp,fun q hq hq' => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact (h hq').elim
        · exact hm q hq hq'
  let : Fintype P.External := Fintype.ofFinite _
  obtain ⟨p,hp,h⟩ := hm (Finset.univ.toList)
  exact ⟨p,hp,fun q => h q (by simp)⟩

/-- Every invariant cut with an external pair equals its largest fine
    repeated square. This deliberately excludes the bottom packet itself. -/
theorem max_square_above_packet [Finite (A.Colour s s)] {E : Setoid (X s)}
    (hE : ColourInvariant (A.colour s s) E) (hpt : PointAlign (A.colour s s))
    (hL : ∃ p : P.External, Inside (A := A) E p.val) :
    ∃ p : P.External, Inside (A := A) E p.val ∧ OutSquare (A := A) p.val = E.r := by
  obtain ⟨p,hp,hm⟩ := largest_external_square P he hno hf hc hi ha E hL
  refine ⟨p,hp,?_⟩
  funext x y; apply propext
  refine ⟨inside_square hE hp x y,fun h => ?_⟩
  by_cases hd : P.Domain x y
  · exact packet_le_out P he hno hpt (inside_occurs hp) x y hd
  · let q : P.External := ⟨A.colour s s x y,
        fun he => hd ((P.domain_iff _ _).mpr (Or.inl he)),
        fun he => hd ((P.domain_iff _ _).mpr (Or.inr he))⟩
    exact hm q ⟨x,y,h,rfl⟩ x y (external_out_contains P he hno hf hi ha (p := q) rfl)

/-- Dominance of a realized external colour over any cut it crosses,
    including the packet cut. The latter is not itself a repeated square. -/
theorem external_square_dominance [Finite (A.Colour s s)] {E : Setoid (X s)}
    (hE : ColourInvariant (A.colour s s) E) (hpt : PointAlign (A.colour s s))
    {p : P.External} {x y : X s} (h : A.colour s s x y = p.val) (hout : ¬ E.r x y) :
    LeRel E.r (OutSquare (A := A) p.val) ∧ ¬ LeRel (OutSquare (A := A) p.val) E.r := by
  have hp : Occurs (A := A) p.val := ⟨x,y,h⟩
  have hn : ¬ LeRel (OutSquare (A := A) p.val) E.r :=
    fun hl => hout (hl x y (external_out_contains P he hno hf hi ha h))
  refine ⟨?_,hn⟩
  classical
  by_cases hL : ∃ q : P.External, Inside (A := A) E q.val
  · obtain ⟨q,hq,hmax⟩ := max_square_above_packet P he hno hf hc hi ha hE hpt hL
    rcases external_squares_nested P he hno hf hc hi ha (inside_occurs hq) hp with hl | hl
    · rw [← hmax]; exact hl
    · exact (hn (hmax ▸ hl)).elim
  · intro a b hab
    apply packet_le_out P he hno hpt hp
    by_contra hd
    let q : P.External := ⟨A.colour s s a b,
      fun he => hd ((P.domain_iff _ _).mpr (Or.inl he)),
      fun he => hd ((P.domain_iff _ _).mpr (Or.inr he))⟩
    exact hL ⟨q,a,b,hab,rfl⟩

end NspFormalization.PacketSquares
