import NspFormalization.ExteriorSpokeCuts
import NspFormalization.IndependentParentMotion

namespace NspFormalization.ExteriorSpokeCofinality
open CutGeometry RankTransversal RankOrdered ReferenceRankPlacement ExteriorSpokeExtrema ExteriorSpokeCuts
open RootedSquares TopCuts BinaryExtraction Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s t : S} {E F : Setoid (X s)} {h : Adjacent (A := A) E F} {o : X s}
variable [Finite S] [DecidableEq S] [∀ r u, Finite (A.Colour r u)] [∀ r, Countable (X r)] [Infinite (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (floor : AboveFloor A s E)
variable (D : Data h o)

/-- A strict comparison of cuts follows from one actual separating owner. -/
private theorem cut_lt_of_witness {Q : Type v} [LinearOrder Q] {L U : OpenCut Q}
    {q : Q} (hm : q ∈ U) (hnm : q ∉ L) : L < U :=
  lt_of_not_ge (fun he => hnm (OpenCut.mem_of_le he hm))

include hn hh hno floor in
/-- A nonempty spoke fibre that meets another parent has no upper bound in
    the actual child order. The proof uses the real rooted orbit of the
    anchor over two reference points and independent parent motion. -/
theorem unbounded {p : A.Colour s t} {y : X t} {a b : X s}
    (ha : Fibre (F := F) (o := o) p y a) (hb : A.colour s t b y = p) (hout : ¬ F.r o b) :
    ¬ Bounded D p y := by
  classical
  intro hbd
  obtain ⟨x,x',hx,hx'⟩ : ∃ x x' : X s, F.r x x' ∧ ¬ E.r x x' := by
    by_contra hn'
    apply h.strict
    intro x x' hx
    by_contra hx'
    exact hn' ⟨x,x',hx,hx'⟩
  have hr : RankColour E F (A.colour s s x x') := ⟨x,x',rfl,hx,hx'⟩
  obtain ⟨D₀⟩ := ordered_rank hn hh hno h b floor _ hr (D.acyclic _ hr)
  obtain ⟨D',hs⟩ := orient_like D D₀ hh
  let _ := D.ownerOrder
  let _ := D'.ownerOrder
  obtain ⟨e,_,he⟩ := full_edge_transitive hh s t (a,y) (b,y) (ha.2.trans hb.symm)
  have hea : e.forward s a = b := congrArg Prod.fst he
  have hey : e.forward t y = y := congrArg Prod.snd he
  have hep : F.r b (e.forward s o) := by
    have hm := (h.upper _ _ _ _ (e.preserves s s o a)).mpr ha.1
    rw [hea] at hm
    exact F.iseqv.symm hm
  have hbd' : Bounded D' p y := by
    have hh' := (bounded_move D D' hs e hep p y).mpr hbd
    rwa [hey] at hh'
  let g : Assignment (PairSlots s s) X := pairAssignment (a,b)
  let R := Root (A := A) g y
  let y₀ : R := ⟨y,fun _ _ => rfl⟩
  have fixA (e : Relabelling A) (he : ∀ r j, e.forward r (g r j) = g r j) : e.forward s a = a :=
    he s ⟨.inl ⟨rfl⟩⟩
  have fixB (e : Relabelling A) (he : ∀ r j, e.forward r (g r j) = g r j) : e.forward s b = b :=
    he s ⟨.inr ⟨rfl⟩⟩
  have fixParent (e : Relabelling A) (hea : e.forward s a = a) : F.r o (e.forward s o) := by
    have hm := (h.upper _ _ _ _ (e.preserves s s o a)).mpr ha.1
    rw [hea] at hm
    exact F.iseqv.trans ha.1 (F.iseqv.symm hm)
  have fixParent' (e : Relabelling A) (heb : e.forward s b = b) : F.r b (e.forward s b) :=
    heb.symm ▸ F.iseqv.refl b
  have frameFixed (e : Relabelling A) (hea : e.forward s a = a) (heb : e.forward s b = b) :
      ∀ r j, e.forward r (g r j) = g r j := by
    rintro r ⟨⟨he⟩ | ⟨he⟩⟩ <;> rcases he with ⟨he⟩ <;> subst r
    · exact hea
    · exact heb
  have rootA (z : R) : Fibre (F := F) (o := o) p z.val a :=
    ⟨ha.1,(z.property s ⟨.inl ⟨rfl⟩⟩).trans ha.2⟩
  have rootB (z : R) : Fibre (F := F) (o := b) p z.val b :=
    ⟨F.iseqv.refl b,(z.property s ⟨.inr ⟨rfl⟩⟩).trans hb⟩
  have boundA (z : R) : Bounded D p z.val := by
    obtain ⟨e,he,hz⟩ := (sameRoot_iff_orbit g (pairSlots_finite s s) (fun _ => relocates_of_homogeneous hh) y z.val).mp
      (fun r j => (z.property r j).symm)
    have hb' := (bounded_move D D (fun _ _ => Iff.rfl) e (fixParent e (fixA e he)) p y).mpr hbd
    rwa [hz] at hb'
  have boundB (z : R) : Bounded D' p z.val := by
    obtain ⟨e,he,hz⟩ := (sameRoot_iff_orbit g (pairSlots_finite s s) (fun _ => relocates_of_homogeneous hh) y z.val).mp
      (fun r j => (z.property r j).symm)
    have hb' := (bounded_move D' D' (fun _ _ => Iff.rfl) e (fixParent' e (fixB e he)) p y).mpr hbd'
    rwa [hz] at hb'
  have neA (z : R) : ∃ q, q ∈ Values (h := h) (o := o) p z.val := ⟨value h o a,a,rootA z,rfl⟩
  have neB (z : R) : ∃ q, q ∈ Values (h := h) (o := b) p z.val := ⟨value h b b,b,rootB z,rfl⟩
  let f (z : R) := cut D p z.val (neA z) (boundA z)
  let k (z : R) := cut D' p z.val (neB z) (boundB z)
  have readsA : RootedOrderRectangles.Reads g f :=
    root_reads D g (pairSlots_finite s s) hh (fun e he => fixParent e (fixA e he)) p neA boundA
  have readsB : RootedOrderRectangles.Reads g k :=
    root_reads D' g (pairSlots_finite s s) hh (fun e he => fixParent' e (fixB e he)) p neB boundB
  have hout' : ¬ F.r b a := fun h' => hout (F.iseqv.trans ha.1 (F.iseqv.symm h'))
  have pivA (z : R) : ∃ l r : X s, F.r o l ∧ F.r o r ∧ value h o a < value h o l ∧
      value h o l < value h o r ∧ value h o l ∈ f z ∧ value h o r ∉ f z :=
    pivots D hn hh hno floor (rootA z) (rootB z).2 hout (neA z) (boundA z)
  have pivB (z : R) : ∃ l r : X s, F.r b l ∧ F.r b r ∧ value h b b < value h b l ∧
      value h b l < value h b r ∧ value h b l ∈ k z ∧ value h b r ∉ k z :=
    pivots D' hn hh hno floor (rootB z) (rootA z).2 hout' (neB z) (boundB z)
  let moved (e : Relabelling A) (hea : e.forward s a = a) (heb : e.forward s b = b) : R :=
    ⟨e.forward t y,by
      intro r j
      calc
        _ = A.colour r t (e.forward r (g r j)) (e.forward t y) := by rw [frameFixed e hea heb r j]
        _ = _ := e.preserves r t _ _⟩
  have moveA (e : Relabelling A) (hea : e.forward s a = a) (heb : e.forward s b = b)
      {x : X s} (hx : F.r o x) :
      value h o (e.forward s x) ∈ f (moved e hea heb) ↔ value h o x ∈ f y₀ :=
    mem_cut_move D D (fun _ _ => Iff.rfl) e (fixParent e hea) p y (neA y₀) (boundA y₀)
      (neA (moved e hea heb)) (boundA (moved e hea heb)) hx
  have moveB (e : Relabelling A) (hea : e.forward s a = a) (heb : e.forward s b = b)
      {x : X s} (hx : F.r b x) :
      value h b (e.forward s x) ∈ k (moved e hea heb) ↔ value h b x ∈ k y₀ :=
    mem_cut_move D' D' (fun _ _ => Iff.rfl) e (fixParent' e heb) p y (neB y₀) (boundB y₀)
      (neB (moved e hea heb)) (boundB (moved e hea heb)) hx
  obtain ⟨l,r,hl,hr,hal,hlr,hlmem,hrnot⟩ := pivA y₀
  obtain ⟨l',r',hl',hr',hbl',hlr',hlmem',hrnot'⟩ := pivB y₀
  have rect : RootedOrderRectangles.Rectangles g f k := by
    intro u v
    obtain ⟨lv,rv,hlv,hrv,halv,hlrv,hlvmem,hrvnot⟩ := pivA v
    obtain ⟨lu,ru,hlu,hru,hblu,hlru,hlumem,hruNot⟩ := pivB u
    constructor
    · obtain ⟨e,hea,heb,_,_,hm,hm'⟩ := IndependentParentMotion.move_two_rays hn hh hno floor D D'
        hout ha.1 (F.iseqv.refl b) hl hr' hrv hlu true false hal (halv.trans hlrv) (hbl'.trans hlr') hblu
      let z := moved e hea heb
      refine ⟨z,?_,?_⟩
      · exact cut_lt_of_witness ((moveA e hea heb hl).mpr hlmem)
          (fun hm₀ => hrvnot ((f v).lower (le_of_lt hm) hm₀))
      · exact cut_lt_of_witness ((k u).lower (le_of_lt hm') hlumem)
          (fun hm₀ => hrnot' ((moveB e hea heb hr').mp hm₀))
    · obtain ⟨e,hea,heb,_,_,hm,hm'⟩ := IndependentParentMotion.move_two_rays hn hh hno floor D D'
        hout ha.1 (F.iseqv.refl b) hl hl' hrv hru true true hal (halv.trans hlrv) hbl' (hblu.trans hlru)
      let z := moved e hea heb
      refine ⟨z,?_,?_⟩
      · exact cut_lt_of_witness ((moveA e hea heb hl).mpr hlmem)
          (fun hm₀ => hrvnot ((f v).lower (le_of_lt hm) hm₀))
      · exact cut_lt_of_witness ((moveB e hea heb hl').mpr hlmem')
          (fun hm₀ => hruNot ((k u).lower (le_of_lt hm') hm₀))
  exact RootedOrderRectangles.no_rectangles g (pairSlots_finite s s) hn hh hno f k readsA readsB rect

include hn hh hno floor in
/-- Every nonempty exterior spoke fibre meeting another parent is cofinal
    and coinitial in the actual ordered child quotient. -/
theorem cofinal_coinitial {p : A.Colour s t} {y : X t} {a b : X s}
    (ha : Fibre (F := F) (o := o) p y a) (hb : A.colour s t b y = p) (hout : ¬ F.r o b) :
    let _ := D.ownerOrder
    ∀ q : Owner h o, (∃ x, Fibre (F := F) (o := o) p y x ∧ q < value h o x) ∧
      (∃ x, Fibre (F := F) (o := o) p y x ∧ value h o x < q) := by
  let _ := D.ownerOrder
  dsimp only
  intro q
  constructor
  · by_contra hn'
    apply unbounded hn hh hno floor D ha hb hout
    refine ⟨q,?_⟩
    rintro r ⟨x,hx,rfl⟩
    exact le_of_not_gt (fun hlt => hn' ⟨x,hx,hlt⟩)
  · by_contra hn'
    apply unbounded hn hh hno floor (reverseData D) ha hb hout
    refine ⟨q,?_⟩
    rintro r ⟨x,hx,rfl⟩
    apply (reverse_value_le D _ _).mpr
    exact le_of_not_gt (fun hlt => hn' ⟨x,hx,hlt⟩)

include hn hh hno floor in
/-- The exterior condition may be given by a single actual repeated-spoke
    square witness crossing the parent cut anywhere in the real structure. -/
theorem of_crossing_square {p : A.Colour s t} {y : X t} {a : X s}
    (ha : Fibre (F := F) (o := o) p y a)
    (hcross : ∃ x x' : X s, ∃ z : X t, A.colour s t x z = p ∧ A.colour s t x' z = p ∧ ¬ F.r x x') :
    let _ := D.ownerOrder
    ∀ q : Owner h o, (∃ x, Fibre (F := F) (o := o) p y x ∧ q < value h o x) ∧
      (∃ x, Fibre (F := F) (o := o) p y x ∧ value h o x < q) := by
  obtain ⟨x,x',z,hxz,hx'z,hnF⟩ := hcross
  obtain ⟨e,_,he⟩ := full_edge_transitive hh s t (x,z) (a,y) (hxz.trans ha.2.symm)
  have hx : e.forward s x = a := congrArg Prod.fst he
  have hz : e.forward t z = y := congrArg Prod.snd he
  have hb : A.colour s t (e.forward s x') y = p := by
    rw [← hz,e.preserves,hx'z]
  have hout : ¬ F.r o (e.forward s x') := by
    intro he'
    apply hnF
    apply (h.upper _ _ _ _ (e.preserves s s x x')).mp
    rw [hx]
    exact F.iseqv.trans (F.iseqv.symm ha.1) he'
  exact cofinal_coinitial hn hh hno floor D ha hb hout

end NspFormalization.ExteriorSpokeCofinality
