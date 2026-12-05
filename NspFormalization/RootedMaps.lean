import NspFormalization.RootedCuts

namespace NspFormalization.RootedMaps
open CutGeometry RootedSquares BipartiteComponents CoordinateForest BinaryExtraction OrderPlacement
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {J : S → Type v} (g : Assignment J X) {s t : S}

/-- The actual quotient of a rooted type by the restriction of a real cut. -/
def restrictedCut {s : S} (a : X s) (E : Setoid (X s)) : Setoid (Root (A := A) g a) :=
  ⟨fun x y => E.r x.val y.val,⟨fun x => E.iseqv.refl x.val,E.iseqv.symm,E.iseqv.trans⟩⟩

abbrev RootQuot {s : S} (a : X s) (E : Setoid (X s)) := Quotient (restrictedCut (A := A) g a E)

def read {s : S} (a : X s) (E : Setoid (X s)) : RootQuot (A := A) g a E → Quotient E :=
  Quotient.lift (fun x => Quotient.mk E x.val) (fun _ _ h => Quotient.sound h)

theorem read_injective {s : S} (a : X s) (E : Setoid (X s)) : Function.Injective (read (A := A) g a E) := by
  intro q r h
  revert h
  refine Quotient.inductionOn₂ q r ?_
  intro x y he
  change Quotient.mk E x.val = Quotient.mk E y.val at he
  exact Quotient.sound (Quotient.exact (s := E) he)

def rootProjection {s : S} (a : X s) (E F : Setoid (X s))
    (h : ∀ x y : Root (A := A) g a, E.r x.val y.val → F.r x.val y.val) :
    RootQuot (A := A) g a E → RootQuot (A := A) g a F :=
  Quotient.lift (fun x => Quotient.mk _ x) (fun x y e => Quotient.sound (h x y e))

/-- Pair alignment over the actual mixed frame, also when the two sorts
    coincide or a point belongs to the frame. -/
theorem align_pair (hJ : FiniteFamily J)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    {a : X s} {b : X t} (x : Root (A := A) g a) (y : Root (A := A) g b)
    (he : A.colour s t a b = A.colour s t x.val y.val) :
    ∃ e : Relabelling A, (∀ r j, e.forward r (g r j) = g r j) ∧
      e.forward s a = x.val ∧ e.forward t b = y.val := by
  let l : Assignment (FrameAnd (RefSlot.{u,v} s) (RefSlot.{u,v} t)) X := withFrame (unaryAssignment a) (unaryAssignment b)
  let r : Assignment (FrameAnd (RefSlot.{u,v} s) (RefSlot.{u,v} t)) X := withFrame (unaryAssignment x.val) (unaryAssignment y.val)
  have hf : FiniteFamily (FrameAnd (RefSlot.{u,v} s) (RefSlot.{u,v} t)) := (refSlot_finite s).sum (refSlot_finite t)
  have hc : frameDiagram A g l = frameDiagram A g r := by
    funext c d i j
    rcases i with i|i <;> rcases j with j|j
    · rfl
    · rcases j with ⟨⟨⟨hs⟩⟩⟩|⟨⟨⟨ht⟩⟩⟩
      · subst d; exact (x.property c i).symm
      · subst d; exact (y.property c i).symm
    · rcases i with ⟨⟨⟨hs⟩⟩⟩|⟨⟨⟨ht⟩⟩⟩
      · subst c
        change A.colour s d a (g d j) = A.colour s d x.val (g d j)
        rw [A.colour_converse d s (g d j) a,A.colour_converse d s (g d j) x.val,x.property d j]
      · subst c
        change A.colour t d b (g d j) = A.colour t d y.val (g d j)
        rw [A.colour_converse d t (g d j) b,A.colour_converse d t (g d j) y.val,y.property d j]
    · rcases i with ⟨⟨⟨hs⟩⟩⟩|⟨⟨⟨ht⟩⟩⟩ <;> rcases j with ⟨⟨⟨hs'⟩⟩⟩|⟨⟨⟨ht'⟩⟩⟩
      · subst c; subst d
        exact ((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm)
      · subst c; subst d; exact he
      · subst c; subst d
        change A.colour t s b a = A.colour t s y.val x.val
        rw [A.colour_converse s t a b,A.colour_converse s t x.val y.val,he]
      · subst c; subst d
        exact ((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm)
  obtain ⟨e,he,hm⟩ := align_frame_tuple g hJ hf (relocates_of_homogeneous hh) hc
  exact ⟨e,he,hm s (.inl ⟨⟨rfl⟩⟩),hm t (.inr ⟨⟨rfl⟩⟩)⟩

abbrev rootedOrbital {a : X s} {b : X t} (p : A.Colour s t) : Root (A := A) g a → Root (A := A) g b → Prop :=
  fun x y => orbital p x.val y.val

/-- A map from the source rooted quotient to the target rooted quotient,
    read on every edge of the adjacent rooted orbital. -/
def ReadsEdges {a : X s} {b : X t} (p : A.Colour s t) (E : Setoid (X s)) (H : Setoid (X t))
    (f : RootQuot (A := A) g b H → RootQuot (A := A) g a E) : Prop :=
  ∀ (x : Root (A := A) g a) (y : Root (A := A) g b), orbital p x.val y.val →
    f (Quotient.mk _ y) = Quotient.mk _ x

/-- Fixedness of a real cut value over the frame and one additional point
    gives the actual rooted map; its graph is read by the orbital of the
    two selected representatives. -/
theorem map_of_fixed (hJ : FiniteFamily J)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (a : X s) (b : X t) (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (fixed : ∀ e : Relabelling A, (∀ r j, e.forward r (g r j) = g r j) → e.forward t b = b → E.r a (e.forward s a)) :
    ∃ f : RootQuot (A := A) g b (Setoid.ker id) → RootQuot (A := A) g a E,
      ReadsEdges g (A.colour s t a b) E (Setoid.ker id) f := by
  classical
  let p := A.colour s t a b
  have ht := (rooted_total g hJ (fun _ => relocates_of_homogeneous hh) (o := a) (b := b) (p := p) rfl).2
  let pick (y : Root (A := A) g b) := Classical.choose (ht y)
  have hp (y : Root (A := A) g b) : orbital p (pick y).val y.val := Classical.choose_spec (ht y)
  have unique (x x' : Root (A := A) g a) (y : Root (A := A) g b)
      (hx : orbital p x.val y.val) (hx' : orbital p x'.val y.val) : E.r x.val x'.val := by
    obtain ⟨e,he,ea,eb⟩ := align_pair g hJ hh x y hx.symm
    obtain ⟨e',he',ea',eb'⟩ := align_pair g hJ hh x' y hx'.symm
    let k := e⁻¹ * e'
    have hk : ∀ r j, k.forward r (g r j) = g r j := by
      intro r j
      change e.backward r (e'.forward r (g r j)) = g r j
      calc
        _ = e.backward r (g r j) := congrArg (e.backward r) (he' r j)
        _ = e.backward r (e.forward r (g r j)) := congrArg (e.backward r) (he r j).symm
        _ = _ := e.backward_forward _ _
    have hb : k.forward t b = b := by
      change e.backward t (e'.forward t b) = b
      rw [eb',← eb,e.backward_forward]
    have h := fixed k hk hb
    have hh' : E.r (e.forward s a) (e.forward s (k.forward s a)) :=
      (hE _ _ _ _ (e.preserves _ _ _ _)).mpr h
    change E.r (e.forward s a) (e.forward s (e.backward s (e'.forward s a))) at hh'
    rw [e.forward_backward,ea,ea'] at hh'
    exact hh'
  let f : RootQuot (A := A) g b (Setoid.ker id) → RootQuot (A := A) g a E :=
    Quotient.lift (fun y => Quotient.mk _ (pick y)) (by
      intro y y' he
      have h : y.val = y'.val := he
      have e : y = y' := Subtype.ext h
      rw [e])
  exact ⟨f,fun x y h => Quotient.sound (unique (pick y) x y (hp y) h)⟩

/-- The target coarsening is chosen from comparable actual cuts, not an
    assumed new relation on quotient diagrams. -/
theorem choose_coarsening {a : X s} {p : A.Colour s t}
    (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (hcomp : ColourInvariant (A.colour s s) (components (orbital p)))
    (chain : Refines E (components (orbital p)) ∨ Refines (components (orbital p)) E)
    (hroot : ∀ x y : Root (A := A) g a, Connected (orbital p) x.val y.val → E.r x.val y.val) :
    ∃ F : Setoid (X s), ColourInvariant (A.colour s s) F ∧ Refines E F ∧
      Refines (components (orbital p)) F ∧
      ∀ x y : Root (A := A) g a, F.r x.val y.val ↔ E.r x.val y.val := by
  rcases chain with h | h
  · exact ⟨components (orbital p),hcomp,h,fun _ _ e => e,fun x y => ⟨hroot x y,h _ _⟩⟩
  · exact ⟨E,hE,fun _ _ e => e,h,fun _ _ => Iff.rfl⟩

/-- The actual quotient action of all real relabellings on an invariant cut. -/
def cutAction {s : S} (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) :
    OrbitAvoidance.Action (Relabelling A) (Quotient E) :=
  quotientAction (sortAction A s) E (fun a x y h => (hE _ _ _ _ (a.preserves s s x y)).mpr h)

/-- A rooted map factors through a restriction of a global equivariant
    cut bijection. The last two identities give the commuting diagram on
    actual quotients. -/
structure NormalForm {a : X s} {b : X t} (p : A.Colour s t)
    (E : Setoid (X s)) (H : Setoid (X t))
    (f : RootQuot (A := A) g b H → RootQuot (A := A) g a E) where
  target : Setoid (X s)
  source : Setoid (X t)
  target_inv : ColourInvariant (A.colour s s) target
  source_inv : ColourInvariant (A.colour t t) source
  target_coarsens : Refines E target
  target_same : ∀ x y : Root (A := A) g a, target.r x.val y.val ↔ E.r x.val y.val
  source_coarsens : ∀ x y : Root (A := A) g b, H.r x.val y.val → source.r x.val y.val
  globalEquiv : Quotient target ≃ Quotient source
  global_edges : ∀ x y, orbital p x y → globalEquiv (Quotient.mk _ x) = Quotient.mk _ y
  equivariant : ∀ e q, globalEquiv ((cutAction target target_inv).act e q) =
    (cutAction source source_inv).act e (globalEquiv q)
  rootedEquiv : RootQuot (A := A) g b source ≃ RootQuot (A := A) g a E
  factor : ∀ q, f q = rootedEquiv (rootProjection g b H source source_coarsens q)
  commutes : ∀ q, globalEquiv (read g a target
    (rootProjection g a E target (fun x y h => target_coarsens x.val y.val h) (rootedEquiv q))) = read g b source q

/-- The restricted component theorem and comparability imply the exact
    factorization. All other constructions are on actual invariant cuts. -/
theorem normal_form (hJ : FiniteFamily J)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : CutChain.ObstructionFree A)
    {a : X s} {b : X t} {p : A.Colour s t} (hab : orbital p a b)
    (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) (H : Setoid (X t))
    (f : RootQuot (A := A) g b H → RootQuot (A := A) g a E) (hf : ReadsEdges g p E H f)
    (bridge : ∀ x y : Root (A := A) g a, Connected (orbital p) x.val y.val →
      Connected (rootedOrbital g (a := a) (b := b) p) x y) :
    Nonempty (NormalForm g p E H f) := by
  classical
  let ht := orbital_total p (full_edge_transitive hh) ⟨a,b,hab⟩
  have rt := rooted_total g hJ (fun _ => relocates_of_homogeneous hh) hab
  have rc : Refines (components (rootedOrbital g (a := a) (b := b) p)) (restrictedCut g a E) := by
    apply components_least
    intro x x' y hx hx'
    exact Quotient.exact ((hf x y hx).symm.trans (hf x' y hx'))
  have hc := left_colourInvariant p (full_edge_transitive hh)
  have ha := PointAlign.of_pair (RootedCuts.pair_align (s := s) hh)
    (fun x y => ((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm))
  obtain ⟨F,hF,hEF,hCF,hFR⟩ := choose_coarsening g (a := a) E hE hc
    (CutChain.comparable hno E _ hE hc ha) (fun x y h => rc x y (bridge x y h))
  let K := ht.transportCut F hCF
  have hK : ColourInvariant (A.colour t t) K := orbital_transportCut_invariant p (full_edge_transitive hh) ⟨a,b,hab⟩ F hCF hF
  let e := ht.transportCutEquiv F hCF
  have he (x : X s) (y : X t) (h : orbital p x y) : e (Quotient.mk F x) = Quotient.mk K y :=
    ht.transportCutEquiv_edge F hCF h
  have eq (x x' : Root (A := A) g a) (y y' : Root (A := A) g b)
      (hx : orbital p x.val y.val) (hx' : orbital p x'.val y'.val) : K.r y.val y'.val ↔ E.r x.val x'.val :=
    (ht.transportCut_edge_iff F hCF hx hx').trans (hFR x x')
  let pick (y : Root (A := A) g b) := Classical.choose (rt.2 y)
  have hp (y : Root (A := A) g b) : orbital p (pick y).val y.val := Classical.choose_spec (rt.2 y)
  have hHK (y y' : Root (A := A) g b) (h : H.r y.val y'.val) : K.r y.val y'.val := by
    apply (eq (pick y) (pick y') y y' (hp y) (hp y')).mpr
    have ex : Quotient.mk (restrictedCut g b H) y = Quotient.mk _ y' := Quotient.sound h
    exact Quotient.exact (s := restrictedCut g a E) ((hf (pick y) y (hp y)).symm.trans ((congrArg f ex).trans (hf (pick y') y' (hp y'))))
  let k : RootQuot (A := A) g b K → RootQuot (A := A) g a E :=
    Quotient.lift (fun y => Quotient.mk _ (pick y)) (fun y y' h => Quotient.sound ((eq (pick y) (pick y') y y' (hp y) (hp y')).mp h))
  have hk (x : Root (A := A) g a) (y : Root (A := A) g b) (h : orbital p x.val y.val) :
      k (Quotient.mk _ y) = Quotient.mk _ x :=
    Quotient.sound ((eq (pick y) x y y (hp y) h).mp (K.iseqv.refl _))
  have inj : Function.Injective k := by
    intro q r h
    revert h
    refine Quotient.inductionOn₂ q r ?_
    intro y y' he
    change Quotient.mk (restrictedCut g a E) (pick y) = Quotient.mk _ (pick y') at he
    exact Quotient.sound ((eq (pick y) (pick y') y y' (hp y) (hp y')).mpr (Quotient.exact (s := restrictedCut g a E) he))
  have surj : Function.Surjective k := by
    intro q
    refine Quotient.inductionOn q ?_
    intro x
    obtain ⟨y,hy⟩ := rt.1 x
    exact ⟨Quotient.mk _ y,hk x y hy⟩
  let ke := Equiv.ofBijective k ⟨inj,surj⟩
  refine ⟨⟨F,K,hF,hK,hEF,hFR,hHK,e,he,?_,ke,?_,?_⟩⟩
  · intro a q
    exact respects_equivariant (sortAction A s) (sortAction A t) (orbital_invariant p) ht F K
      (fun a x y h => (hF _ _ _ _ (a.preserves s s x y)).mpr h)
      (fun a x y h => (hK _ _ _ _ (a.preserves t t x y)).mpr h) he a q
  · intro q
    refine Quotient.inductionOn q ?_
    intro y
    exact hf (pick y) y (hp y)
  · intro q
    refine Quotient.inductionOn q ?_
    intro y
    change e (Quotient.mk F (pick y).val) = Quotient.mk K y.val
    exact he _ _ (hp y)

/-- For an indispensable anchor, the rooted target has at least two
    values. The global cuts in the factorization are then both proper. -/
theorem proper_of_nonconstant {a : X s} {b : X t} {p : A.Colour s t}
    {E : Setoid (X s)} {H : Setoid (X t)} {f : RootQuot (A := A) g b H → RootQuot (A := A) g a E}
    (N : NormalForm g p E H f) (h : ∃ x y : Root (A := A) g a, ¬ E.r x.val y.val) :
    (∃ x y, ¬ N.target.r x y) ∧ (∃ x y, ¬ N.source.r x y) := by
  obtain ⟨x,y,hxy⟩ := h
  have he : ¬ N.target.r x.val y.val := fun h => hxy ((N.target_same x y).mp h)
  refine ⟨⟨x.val,y.val,he⟩,?_⟩
  obtain ⟨r,hr⟩ := Quotient.mk_surjective (N.globalEquiv (Quotient.mk N.target x.val))
  obtain ⟨r',hr'⟩ := Quotient.mk_surjective (N.globalEquiv (Quotient.mk N.target y.val))
  refine ⟨r,r',fun h => he (Quotient.exact (N.globalEquiv.injective ?_))⟩
  exact hr.symm.trans ((Quotient.sound h).trans hr')

end NspFormalization.RootedMaps
