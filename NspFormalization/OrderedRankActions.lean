import NspFormalization.ExteriorSpokeCuts

namespace NspFormalization.OrderedRankActions
open CutGeometry RankTransversal RankOrdered RankSigns ReferenceRankPlacement
open ExteriorSpokeExtrema ExteriorSpokeCuts TopCuts OrbitAvoidance BinaryExtraction
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} {E F : Setoid (X s)} {h : Adjacent (A := A) E F} {o : X s}

/-- The actual ambient relabellings fixing the named parent value. -/
abbrev ParentStabilizer (F : Setoid (X s)) (o : X s) :=
  {e : Relabelling A // F.r o (e.forward s o)}

variable (h) (o)

def movePoint (g : ParentStabilizer (A := A) F o) (x : Point h.upper o) : Point h.upper o :=
  ofClass h.upper o ⟨g.val.forward s x.val, (class_move (h := h) g.val g.property x.val).mpr (in_class x)⟩

include h in
theorem inverse_mem (g : ParentStabilizer (A := A) F o) : F.r o (g.val⁻¹.forward s o) := by
  apply (class_move (h := h) g.val g.property _).mp
  change F.r o (g.val.forward s (g.val.backward s o))
  rw [g.val.forward_backward]

def inverse (g : ParentStabilizer (A := A) F o) : ParentStabilizer (A := A) F o :=
  ⟨g.val⁻¹, inverse_mem h o g⟩

def pointEquiv (g : ParentStabilizer (A := A) F o) : Point h.upper o ≃ Point h.upper o where
  toFun := movePoint h o g
  invFun := movePoint h o (inverse h o g)
  left_inv x := Subtype.ext (g.val.backward_forward s x.val)
  right_inv x := Subtype.ext (g.val.forward_backward s x.val)

def ownerMap (g : ParentStabilizer (A := A) F o) : Owner h o → Owner h o :=
  Quotient.map (movePoint h o g) (fun x y he =>
    (h.lower _ _ _ _ (g.val.preserves s s x.val y.val)).mpr he)

def ownerEquiv (g : ParentStabilizer (A := A) F o) : Owner h o ≃ Owner h o where
  toFun := ownerMap h o g
  invFun := ownerMap h o (inverse h o g)
  left_inv q := Quotient.inductionOn q (fun x => congrArg (Quotient.mk _) ((pointEquiv h o g).left_inv x))
  right_inv q := Quotient.inductionOn q (fun x => congrArg (Quotient.mk _) ((pointEquiv h o g).right_inv x))

variable {h o} (D : Data h o)

/-- The actual parent stabilizer acts by order automorphisms of its child values. -/
def action : let _ := D.ownerOrder; CutRigidity.Action (ParentStabilizer (A := A) F o) (Owner h o) := by
  let _ := D.ownerOrder
  dsimp only
  intro g
  refine ⟨ownerEquiv h o g, ?_⟩
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro a b
  rw [← not_lt,← not_lt]
  change ¬ Quotient.mk _ (movePoint h o g b) < Quotient.mk _ (movePoint h o g a) ↔
    ¬ Quotient.mk _ b < Quotient.mk _ a
  rw [D.owner_lt,D.owner_lt]
  change (¬ (¬ E.r (g.val.forward s b.val) (g.val.forward s a.val) ∧
    D.Forward (A.colour s s (g.val.forward s b.val) (g.val.forward s a.val)))) ↔
    ¬ (¬ E.r b.val a.val ∧ D.Forward (A.colour s s b.val a.val))
  rw [g.val.preserves]
  exact not_congr (and_congr (not_congr (h.lower _ _ _ _ (g.val.preserves s s b.val a.val))) Iff.rfl)

@[simp] theorem action_mk (g : ParentStabilizer (A := A) F o) (x : Point h.upper o) :
    let _ := D.ownerOrder
    action D g (Quotient.mk _ x) = Quotient.mk _ (movePoint h o g x) := rfl

/-- Actual fine pair alignment on a fixed parent induces alignment of the owners. -/
theorem pair_align (hh : (full A).EdgeTransitive) {a b c d : Point h.upper o}
    (hc : A.colour s s a.val b.val = A.colour s s c.val d.val) :
    let _ := D.ownerOrder
    ∃ g : ParentStabilizer (A := A) F o,
      action D g (Quotient.mk _ a) = Quotient.mk _ c ∧
      action D g (Quotient.mk _ b) = Quotient.mk _ d := by
  obtain ⟨g,_,hg⟩ := hh s s (a.val,b.val) (c.val,d.val) hc
  have ha : g.forward s a.val = c.val := congrArg Prod.fst hg
  have hb : g.forward s b.val = d.val := congrArg Prod.snd hg
  have he : F.r o (g.forward s o) := by
    have h' := (h.upper _ _ _ _ (g.preserves s s o a.val)).mpr (in_class a)
    rw [ha] at h'
    exact F.iseqv.trans (in_class c) (F.iseqv.symm h')
  refine ⟨⟨g,he⟩,?_,?_⟩
  · rw [action_mk]
    exact congrArg (Quotient.mk _) (Subtype.ext ha)
  · rw [action_mk]
    exact congrArg (Quotient.mk _) (Subtype.ext hb)

theorem transitive (hh : (full A).EdgeTransitive) :
    let _ := D.ownerOrder
    CutRigidity.Transitive (action D) := by
  let _ := D.ownerOrder
  dsimp only
  intro x y
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Quotient.mk_surjective y
  have hc : A.colour s s a.val a.val = A.colour s s b.val b.val := by
    rw [(A.identity_iff _ _ _).mpr rfl,(A.identity_iff _ _ _).mpr rfl]
  obtain ⟨g,hg,_⟩ := pair_align D hh hc
  exact ⟨g,hg⟩

/-- Finitely many realized fine colours suffice to represent all ordered pair orbits,
    even when no unique fine colour is assigned to an owner pair. -/
theorem finitePairs [Finite (A.Colour s s)] (hh : (full A).EdgeTransitive) :
    let _ := D.ownerOrder
    CutRigidity.FinitePairs (action D) := by
  let _ := D.ownerOrder
  dsimp only
  classical
  let C := {p : A.Colour s s // ∃ a b : Point h.upper o, A.colour s s a.val b.val = p}
  let : Fintype C := Fintype.ofFinite _
  let rep (p : C) : Owner h o × Owner h o :=
    (Quotient.mk _ (Classical.choose p.property), Quotient.mk _ (Classical.choose (Classical.choose_spec p.property)))
  refine ⟨Finset.univ.toList.map rep,?_⟩
  intro x y
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Quotient.mk_surjective y
  let p : C := ⟨A.colour s s a.val b.val,a,b,rfl⟩
  exact ⟨rep p,List.mem_map.mpr ⟨p,by simp,rfl⟩,
    pair_align D hh (Classical.choose_spec (Classical.choose_spec p.property))⟩

/-- A nontrivial invariant equivalence on the child values lifts to an invariant
    equivalence of the real class. Adjacency forces the lifted relation to be full. -/
theorem primitive (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I) :
    let _ := D.ownerOrder
    CutRigidity.Primitive (action D) := by
  let _ := D.ownerOrder
  dsimp only
  intro K hK hn
  let L : Setoid (Point h.upper o) := ⟨fun x y => K.r (Quotient.mk _ x) (Quotient.mk _ y),
    ⟨fun _ => K.iseqv.refl _, K.iseqv.symm, K.iseqv.trans⟩⟩
  have hL : ColourInvariant ((palette h.upper o).colour () ()) L := by
    intro a b c d he
    obtain ⟨g,hga,hgb⟩ := pair_align D (full_edge_transitive hh) he
    change K.r (Quotient.mk _ a) (Quotient.mk _ b) ↔ K.r (Quotient.mk _ c) (Quotient.mk _ d)
    have he := hK g (Quotient.mk _ a) (Quotient.mk _ b)
    rw [hga,hgb] at he
    exact he.symm
  have hfull : ¬ Proper L := by
    intro hp
    obtain ⟨x,y,hxy,hne⟩ := hn
    obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Quotient.mk_surjective y
    exact hne (Quotient.sound ((lower_top hh h o).largest L hL hp a b hxy))
  intro x y
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Quotient.mk_surjective y
  by_contra he
  exact hfull ⟨a,b,he⟩

/-- An invariant relation on the actual owner quotient is read on real representatives
    by their fine pair colours. -/
theorem read_relation (hh : (full A).EdgeTransitive)
    (R : Owner h o → Owner h o → Prop)
    (hi : let _ := D.ownerOrder; CutRigidity.Invariant (action D) R)
    {a b c d : Point h.upper o} (hc : A.colour s s a.val b.val = A.colour s s c.val d.val) :
    R (Quotient.mk _ a) (Quotient.mk _ b) ↔ R (Quotient.mk _ c) (Quotient.mk _ d) := by
  obtain ⟨g,ha,hb⟩ := pair_align D hh hc
  have he := hi g (Quotient.mk _ a) (Quotient.mk _ b)
  rw [ha,hb] at he
  exact he.symm

/-- The order signs in a second invariant linear order cannot vary between
    two forward fine colours. The required triangle is taken in the exact
    separated age, not in an assumed homogeneous owner palette. -/
theorem forward_implication (hh : (full A).EdgeTransitive)
    (R : Owner h o → Owner h o → Prop)
    (hi : let _ := D.ownerOrder; CutRigidity.Invariant (action D) R)
    (ht : ∀ a b c, R a b → R b c → R a c)
    {a b c d : Point h.upper o} :
    let _ := D.ownerOrder
    (Quotient.mk (lowerCut h.upper o E) a : Owner h o) < Quotient.mk _ b →
    (Quotient.mk (lowerCut h.upper o E) c : Owner h o) < Quotient.mk _ d →
    R (Quotient.mk _ a) (Quotient.mk _ b) → R (Quotient.mk _ c) (Quotient.mk _ d) := by
  let _ := D.ownerOrder
  dsimp only
  intro hab hcd hr
  have hp := ((D.owner_lt a b).mp hab).2
  have hq := ((D.owner_lt c d).mp hcd).2
  obtain ⟨x,y,z,hxy,hyz,hxz⟩ := D.free _ _ _ hp hp hq
  obtain ⟨i,j,k,hij,hjk,hik,_⟩ := TransversalAge.lift_triple D.age x y z
  have h₁ := (read_relation D hh R hi (hij.trans hxy)).mpr hr
  have h₂ := (read_relation D hh R hi (hjk.trans hyz)).mpr hr
  exact (read_relation D hh R hi (hik.trans hxz)).mp (ht _ _ _ h₁ h₂)

/-- The only invariant strict linear orders of the actual rank owners are
    its certified order and its reversal. -/
theorem uniqueOrder (hh : (full A).EdgeTransitive) :
    let _ := D.ownerOrder
    CutRigidity.UniqueOrder (action D) := by
  let _ := D.ownerOrder
  dsimp only
  intro R hir ht htotal hi
  have uniform (Q : Owner h o → Owner h o → Prop)
      (hqirr : ∀ x, ¬ Q x x) (hqt : ∀ a b c, Q a b → Q b c → Q a c)
      (hqi : CutRigidity.Invariant (action D) Q)
      (h : ∃ a b : Owner h o, a < b ∧ Q a b) : ∀ a b, Q a b ↔ a < b := by
    obtain ⟨x,y,hxy,hq⟩ := h
    have forward (c d : Owner h o) (hcd : c < d) : Q c d := by
      obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
      obtain ⟨b,rfl⟩ := Quotient.mk_surjective y
      obtain ⟨c,rfl⟩ := Quotient.mk_surjective c
      obtain ⟨d,rfl⟩ := Quotient.mk_surjective d
      exact forward_implication D hh Q hqi hqt hxy hcd hq
    intro a b
    refine ⟨?_,forward a b⟩
    intro hab
    rcases lt_trichotomy a b with h | rfl | h
    · exact h
    · exact (hqirr a hab).elim
    · exact (hqirr a (hqt a b a hab (forward b a h))).elim
  let _ : NoMaxOrder (Owner h o) := D.noMax
  let a : Owner h o := Quotient.mk _ (basePoint h.upper o)
  obtain ⟨b,hab⟩ := exists_gt a
  rcases htotal a b (ne_of_lt hab) with hr | hr
  · exact Or.inl (uniform R hir ht hi ⟨a,b,hab,hr⟩)
  · exact Or.inr (fun x y => uniform (fun a b => R b a) hir
      (fun a b c hab hbc => ht c b a hbc hab) (fun g a b => hi g b a) ⟨a,b,hab,hr⟩ y x)

/-- On a top rank the upper cut is full, so the common action is that of all
    relabellings of the slice, with no separate stabilizer per sort. -/
def globalAction (hall : ∀ a b, F.r a b) :
    let _ := D.ownerOrder
    CutRigidity.Action (Relabelling A) (Owner h o) := by
  let _ := D.ownerOrder
  dsimp only
  exact fun g => action D ⟨g,hall o (g.forward s o)⟩

@[simp] theorem globalAction_eq (hall : ∀ a b, F.r a b)
    (g : ParentStabilizer (A := A) F o) :
    let _ := D.ownerOrder
    globalAction D hall g.val = action D g := rfl

/-- The actual top actions on different sorts may use the same ambient group
    in the primitive cut rigidity and synchronization lemmas. -/
theorem global_inputs [Finite (A.Colour s s)]
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hall : ∀ a b, F.r a b) :
    let _ := D.ownerOrder
    CutRigidity.Transitive (globalAction D hall) ∧
    CutRigidity.Primitive (globalAction D hall) ∧
    CutRigidity.FinitePairs (globalAction D hall) ∧
    CutRigidity.UniqueOrder (globalAction D hall) := by
  let _ := D.ownerOrder
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro x y
    obtain ⟨g,hg⟩ := transitive D (full_edge_transitive hh) x y
    exact ⟨g.val, (globalAction_eq D hall g) ▸ hg⟩
  · intro K hK hn
    exact primitive D hh K (fun g x y => by
      simpa only [globalAction_eq D hall g] using hK g.val x y) hn
  · obtain ⟨reps,hr⟩ := finitePairs D (full_edge_transitive hh)
    refine ⟨reps,?_⟩
    intro x y
    obtain ⟨p,hp,g,hgx,hgy⟩ := hr x y
    exact ⟨p,hp,g.val,by simpa only [globalAction_eq D hall g] using hgx,
      by simpa only [globalAction_eq D hall g] using hgy⟩
  · intro R hi ht hl he
    exact uniqueOrder D (full_edge_transitive hh) R hi ht hl (fun g x y => by
      simpa only [globalAction_eq D hall g] using he g.val x y)

end NspFormalization.OrderedRankActions
