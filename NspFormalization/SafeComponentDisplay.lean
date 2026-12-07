import NspFormalization.SafeComponentProduct

namespace NspFormalization.SafeComponentDisplay
open OrderPlacement OrderPlacement.LocalOrder SafeComponentIndependence SafeComponentProduct
open Cslib.Complexity
universe v a
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Network
variable {K : Type v} {B : K → Type v} {V : S → Type v}
variable {J : K → S → Type v} {g : ∀ k, Assignment (J k) X}
variable {Q : K → Type a} [∀ k, LinearOrder (Q k)]
variable (L : ∀ k, LocalOrder A (g k) (Q k))
variable (node : ∀ k, B k → Sigma V) (cs : List (BinaryConstraint A V))

/-- The extra named frames impose no additional membership test on this
    particular component. They are available for the other components. -/
noncomputable def familyList (k : K) (t r : S) (p : Sigma (fun l => J l t)) : A.Colour t r → Prop := by
  classical
  exact if h : p.1 = k then (L k).domainList t r (h ▸ p.2) else fun _ => True

theorem family_domain_iff (k : K) (t : S) (x : X t) :
    domainByLists A (familyFrame (g := g)) t (fun r p => familyList L k r t p) x ↔ (L k).Domain t x := by
  classical
  constructor
  · intro hx r j
    have h := hx r ⟨k,j⟩
    simpa [familyList,familyFrame] using h
  · intro hx r p
    rcases p with ⟨l,j⟩
    by_cases h : l = k
    · subst l
      simpa [familyList,familyFrame] using hx r j
    · simp [familyList,h]

noncomputable def familyOrder (k : K) : LocalOrder A (familyFrame (g := g)) (Q k) where
  value := (L k).value
  domainList := familyList L k
  lessList := (L k).lessList
  reads t r x y hx hy := (L k).reads t r x y ((family_domain_iff L k t x).mp hx)
    ((family_domain_iff L k r y).mp hy)

theorem familyOrder_domain (k : K) (t : S) (x : X t) :
    (familyOrder L k).Domain t x ↔ (L k).Domain t x := family_domain_iff L k t x

variable [Finite K] [∀ k, Finite (B k)]

/-- Exact pp definition of the full multi-component network. Membership
    and distinctness are asserted for every selected factor, not just for
    the one whose order will be used in a real display test. -/
noncomputable def ppFamily (hJ : ∀ k, FiniteFamily (J k)) (hV : FiniteFamily V) :
    PPDefinition A (familyFrame (g := g)) (Valid L node cs) := by
  classical
  let F := fun t => Sigma (fun k => J k t)
  let W := FrameAnd F V
  let hF := familyFrame_finite (J := J) hJ
  let : Fintype (Sigma B) := Fintype.ofFinite (Sigma B)
  let : Fintype (Comparison B) := Fintype.ofFinite (Comparison B)
  let bs := (Finset.univ : Finset (Sigma B)).toList
  let ps := ((Finset.univ : Finset (Comparison B)).toList).filter (fun p => decide (p.2.1 ≠ p.2.2))
  let fs := Classical.choose hF
  have covers (i : Sigma B) : i ∈ bs := by simp [bs]
  have frames (j : Sigma F) : j ∈ fs := Classical.choose_spec hF j
  have pairs (p : Comparison B) : p ∈ ps ↔ p.2.1 ≠ p.2.2 := by simp [ps]
  let dom (j : Sigma F) (i : Sigma B) : BinaryConstraint A W :=
    ⟨j.1,(node i.1 i.2).1,.inl j.2,.inr (node i.1 i.2).2,
      (familyOrder L i.1).domainList j.1 (node i.1 i.2).1 j.2⟩
  let neq (p : Comparison B) : BinaryConstraint A W :=
    ⟨(node p.1 p.2.1).1,(node p.1 p.2.2).1,.inr (node p.1 p.2.1).2,.inr (node p.1 p.2.2).2,
      (L p.1).differentList (node p.1 p.2.1).1 (node p.1 p.2.2).1⟩
  let ds := fs.flatMap (fun j => bs.map (dom j))
  let es := ps.map neq
  let ls : List (BinaryConstraint A W) := cs.map (fun c => c.reindex (fun _ x => Sum.inr x))
  refine { Var := W
           finite := hF.sum hV
           frameVar := fun _ => Sum.inl
           terminalVar := fun _ => Sum.inr
           constraints := ds ++ es ++ ls
           correct := ?_ }
  intro w
  constructor
  · intro hw
    refine ⟨withFrame (familyFrame (g := g)) w,fun _ _ => rfl,fun _ _ => rfl,?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hc
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
        exact ((familyOrder_domain L i.1 _ _).mpr (hw.1 i.1 i.2)) j.1 j.2
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
        exact ((L p.1).different_iff (hw.1 p.1 p.2.1) (hw.1 p.1 p.2.2)).mpr
          (fun he => (pairs p).mp hp (hw.2.1 p.1 he))
    · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
      exact hw.2.2 d hd
  · rintro ⟨f,hp,ht,hcs⟩
    have he : f = withFrame (familyFrame (g := g)) w := by
      funext t x
      cases x with
      | inl x => exact hp t x
      | inr x => exact ht t x
    subst f
    have hf (k : K) (i : B k) : (L k).Domain (node k i).1 (w (node k i).1 (node k i).2) := by
      apply (familyOrder_domain L k _ _).mp
      intro t j
      exact hcs (dom ⟨t,j⟩ ⟨k,i⟩) (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
        (List.mem_flatMap.mpr ⟨⟨t,j⟩,frames _,List.mem_map.mpr ⟨⟨k,i⟩,covers _,rfl⟩⟩)))))
    refine ⟨hf,?_,?_⟩
    · intro k i j h
      by_contra hn
      let p : Comparison B := ⟨k,i,j⟩
      have hm : neq p ∈ es := List.mem_map.mpr ⟨p,(pairs p).mpr hn,rfl⟩
      exact ((L k).different_iff (hf k i) (hf k j)).mp (hcs _
        (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hm))))) h
    · intro c hc
      exact hcs _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨c,hc,rfl⟩)))

variable [∀ k, DenselyOrdered (Q k)] [∀ k, NoMinOrder (Q k)] [∀ k, NoMaxOrder (Q k)]
variable [∀ k, Nonempty (Q k)]
variable (ref : K → S) (P : ∀ k, Geometry (L k) (ref k))
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)

/-- The selected reference, with all finite naming frames included. -/
noncomputable def familyReference (k : K) : Reference A (familyFrame (g := g)) (ref k) (Q k) :=
  (familyOrder L k).reference (ref k) (fun a b hab => by
    obtain ⟨x,hx,ha,hb⟩ := (P k).dense a b hab
    exact ⟨x,(familyOrder_domain L k _ _).mpr hx,ha,hb⟩)

omit [Finite K] [∀ k, DenselyOrdered (Q k)] [∀ k, NoMinOrder (Q k)] [∀ k, NoMaxOrder (Q k)] [∀ k, Nonempty (Q k)] in
theorem familyReference_domain (k : K) (x : X (ref k)) :
    (familyReference L ref P k).Domain x ↔ (L k).Domain (ref k) x := familyOrder_domain L k _ _

/-- A selected factor in the full multi-component network is a real test
    over the joint frame. Moving it retains validity of the whole network. -/
noncomputable def familyDisplay (hJ : ∀ k, FiniteFamily (J k)) (hV : FiniteFamily V)
    (hsep : ∀ k l, k ≠ l → ∀ t x, (L l).Domain t x → ¬ (L k).Domain t x) (k : K) :
    RealDisplay (familyReference L ref P k) (B k) V where
  test := {
    valid := Valid L node cs
    pos := networkPos (L k) (node k)
    distinct := fun _ h => h.2.1 k
    place := by
      intro w hw lo hi hint hord
      obtain ⟨z,hz,_,_,hp⟩ := factor_place L node cs ref P hn hh hsep k w hw lo hi hint hord
      exact ⟨z,hz,hp⟩ }
  node := node k
  value := fun i => (L k).value (node k i).1
  pos_eq := fun _ _ => rfl
  pp := ppFamily L node cs hJ hV
  betweenList i j := (L k).lessList (node k i).1 (node k j).1
  leftList i := (L k).lessList (ref k) (node k i).1
  rightList i := (L k).lessList (node k i).1 (ref k)
  reads_between w z hw hz i j := (L k).reads _ _ _ _ (hw.1 k i) (hz.1 k j)
  reads_left x w hw i := (L k).reads _ _ _ _ ((familyReference_domain L ref P k x.val).mp x.property) (hw.1 k i)
  reads_right w x hw i := (L k).reads _ _ _ _ (hw.1 k i) ((familyReference_domain L ref P k x.val).mp x.property)

include hh in
/-- Nonhardness supplies one prepend orientation for every test over the
    selected reference and the entire finite joint naming frame. -/
theorem family_orientation [Finite S] [DecidableEq S] [∀ t, Countable (X t)]
    [∀ t r, Finite (A.Colour t r)]
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hJ : ∀ k, FiniteFamily (J k)) (k : K) :
    (familyReference L ref P k).PrependRule ∨ (familyReference L ref P k).reverse.PrependRule := by
  let R := familyReference L ref P k
  obtain ⟨o,_⟩ := R.point_above (Classical.choice (inferInstance : Nonempty (Q k)))
  rcases R.uniform_orientation (familyFrame_finite hJ) hh o with hf | hr | hb
  · exact Or.inl hf
  · exact Or.inr hr
  · exact (StandardNonhard.no_nae hno (fun _ => relocates_of_homogeneous hh) hb).elim

include hn hh in
/-- The selected factor can prepend a feasible first block while preserving
    the strict order on its remaining blocks. The witnesses satisfy all
    original constraints, including all other selected parent pins. -/
theorem prepend_factor (hJ : ∀ k, FiniteFamily (J k)) (hV : FiniteFamily V)
    (hsep : ∀ k l, k ≠ l → ∀ t x, (L l).Domain t x → ¬ (L k).Domain t x)
    (k : K) (hr : (familyReference L ref P k).PrependRule) (x : B k)
    (w : Assignment V X) (hw : Valid L node cs w)
    (hf : ∃ a, Valid L node cs a ∧ ∀ i, i ≠ x → networkPos (L k) (node k) a x < networkPos (L k) (node k) a i) :
    ∃ a, Valid L node cs a ∧
      (∀ i, i ≠ x → networkPos (L k) (node k) a x < networkPos (L k) (node k) a i) ∧
      ∀ i j, i ≠ x → j ≠ x →
        (networkPos (L k) (node k) a i < networkPos (L k) (node k) a j ↔
          networkPos (L k) (node k) w i < networkPos (L k) (node k) w j) := by
  let D := familyDisplay L node cs ref P hn hh hJ hV hsep k
  exact (familyReference L ref P k).prepend_order hr D x w hw hf

include hn hh in
/-- The other orientation gives the corresponding append property. -/
theorem append_factor (hJ : ∀ k, FiniteFamily (J k)) (hV : FiniteFamily V)
    (hsep : ∀ k l, k ≠ l → ∀ t x, (L l).Domain t x → ¬ (L k).Domain t x)
    (k : K) (hr : (familyReference L ref P k).reverse.PrependRule) (x : B k)
    (w : Assignment V X) (hw : Valid L node cs w)
    (hf : ∃ a, Valid L node cs a ∧ ∀ i, i ≠ x → networkPos (L k) (node k) a i < networkPos (L k) (node k) a x) :
    ∃ a, Valid L node cs a ∧
      (∀ i, i ≠ x → networkPos (L k) (node k) a i < networkPos (L k) (node k) a x) ∧
      ∀ i j, i ≠ x → j ≠ x →
        (networkPos (L k) (node k) a i < networkPos (L k) (node k) a j ↔
          networkPos (L k) (node k) w i < networkPos (L k) (node k) w j) := by
  let D := (familyDisplay L node cs ref P hn hh hJ hV hsep k).reverse
  obtain ⟨a,ha,hx,hs⟩ := (familyReference L ref P k).reverse.prepend_order hr D x w hw hf
  exact ⟨a,ha,hx,fun i j hi hj => hs j i hj hi⟩

end Network
section Transport
variable {J H : S → Type v} {g : Assignment J X} {h : Assignment H X}
variable {s : S} {α β : Type a} [LinearOrder α] [LinearOrder β]
variable (R : Reference A g s α) (T : Reference A h s β)

/-- The extra frame is named without changing the domain of the reference. -/
def extendList (t : S) : FrameAnd J H t → A.Colour t s → Prop :=
  Sum.elim (R.domainList t) (fun _ _ => True)

theorem extend_domain_iff (z : Assignment H X) (x : X s) :
    domainByLists A (withFrame g z) s (extendList R) x ↔ R.Domain x := by
  constructor
  · intro hx t j
    exact hx t (.inl j)
  · intro hx t j
    cases j with
    | inl j => exact hx t j
    | inr j => trivial

def extendReference (z : Assignment H X) : Reference A (withFrame g z) s α where
  value := R.value
  domainList := extendList R
  lessList := R.lessList
  reads x y hx hy := R.reads x y ((extend_domain_iff R z x).mp hx) ((extend_domain_iff R z y).mp hy)
  dense a b hab := by
    obtain ⟨x,hx,ha,hb⟩ := R.dense a b hab
    exact ⟨x,(extend_domain_iff R z x).mpr hx,ha,hb⟩

/-- Transfer a strict comparison clause through a map commuting with the
    operations. No quotient operation is needed. -/
theorem max_transfer {n : Nat} (φ : R.Point → T.Point)
    (hlt : ∀ x y, R.val x < R.val y ↔ T.val (φ x) < T.val (φ y))
    (F : (Fin n → R.Point) → R.Point) (G : (Fin n → T.Point) → T.Point)
    (hop : ∀ xs, φ (F xs) = G (fun i => φ (xs i))) (hG : T.MaxClosed G) : R.MaxClosed F := by
  intro x y z hx
  have h := hG (fun i => φ (x i)) (fun i => φ (y i)) (fun i => φ (z i))
    (fun i => (hx i).elim (fun h => Or.inl ((hlt _ _).mp h)) (fun h => Or.inr ((hlt _ _).mp h)))
  rw [← hop x,← hop y,← hop z] at h
  exact h.elim (fun h => Or.inl ((hlt _ _).mpr h)) (fun h => Or.inr ((hlt _ _).mpr h))

/-- Conjugate one real list-preserving operation by an ambient relabelling. -/
def conjugate {n : Nat} (a : Relabelling A) (f : Operation X n) : Operation X n :=
  fun t xs => a.forward t (f t (fun i => a.backward t (xs i)))

theorem backward_colour (a : Relabelling A) (t r : S) (x : X t) (y : X r) :
    A.colour t r (a.backward t x) (a.backward r y) = A.colour t r x y := by
  have h := a.preserves t r (a.backward t x) (a.backward r y)
  rw [a.forward_backward,a.forward_backward] at h
  exact h.symm

theorem conjugate_preserves {n : Nat} (a : Relabelling A) {f : Operation X n} (hf : ListPreserving A f) :
    ListPreserving A (conjugate a f) := by
  apply (listPreserving_iff _).mpr
  intro t r ls xs ys hxy
  change ls (A.colour t r (a.forward t _) (a.forward r _))
  rw [a.preserves]
  exact (listPreserving_iff f).mp hf t r ls _ _ (fun i => by rw [backward_colour]; exact hxy i)

theorem conjugate_pins {n : Nat} (a : Relabelling A) {f : Operation X n}
    (hp : Pins (fun t j => a.backward t (h t j)) f) : Pins h (conjugate a f) := by
  intro t j
  change a.forward t (f t (fun _ => a.backward t (h t j))) = h t j
  have hpin : f t (fun _ => a.backward t (h t j)) = a.backward t (h t j) := hp t j
  rw [hpin,a.forward_backward]

/-- A forward transport of actual reference points with their strict
    order readout. The two naming frames need not be related. -/
structure Transport where
  move : Relabelling A
  domain : ∀ x, R.Domain x ↔ T.Domain (move.forward s x)
  lt_iff : ∀ x y, R.Domain x → R.Domain y →
    (R.value x < R.value y ↔ T.value (move.forward s x) < T.value (move.forward s y))

namespace Transport
variable {R T}

def reverse (b : Transport R T) : Transport R.reverse T.reverse where
  move := b.move
  domain := b.domain
  lt_iff x y hx hy := b.lt_iff y x hy hx

def point (b : Transport R T) (x : R.Point) : T.Point :=
  ⟨b.move.forward s x.val,(b.domain _).mp x.property⟩

theorem point_lt (b : Transport R T) (x y : R.Point) :
    R.val x < R.val y ↔ T.val (b.point x) < T.val (b.point y) :=
  b.lt_iff _ _ x.property y.property

/-- The transport commutes with the conjugated real operation. -/
theorem point_op (b : Transport R T) {n : Nat} {f : Operation X n}
    (hf : ListPreserving A f) (hp : Pins g f)
    (hq : Pins h (conjugate b.move f)) (xs : Fin n → R.Point) :
    b.point (R.op f hf hp xs) = T.op (conjugate b.move f) (conjugate_preserves b.move hf) hq
      (fun i => b.point (xs i)) := by
  apply Subtype.ext
  change b.move.forward s (f s (fun i => (xs i).val)) =
    b.move.forward s (f s (fun i => b.move.backward s (b.move.forward s (xs i).val)))
  simp only [b.move.backward_forward]


/-- The actual transport can be inverted. -/
def symm (b : Transport R T) : Transport T R where
  move := {
    forward := b.move.backward
    backward := b.move.forward
    backward_forward := b.move.forward_backward
    forward_backward := b.move.backward_forward
    preserves := backward_colour b.move }
  domain x := by
    change T.Domain x ↔ R.Domain (b.move.backward s x)
    simpa only [b.move.forward_backward] using (b.domain (b.move.backward s x)).symm
  lt_iff x y hx hy := by
    have hx' : R.Domain (b.move.backward s x) := (b.domain _).mpr (by rwa [b.move.forward_backward])
    have hy' : R.Domain (b.move.backward s y) := (b.domain _).mpr (by rwa [b.move.forward_backward])
    simpa only [b.move.forward_backward] using (b.lt_iff _ _ hx' hy').symm

/-- Transports compose as actual ambient automorphisms. -/
def trans {I : S → Type v} {i : Assignment I X} {γ : Type a} [LinearOrder γ]
    {U : Reference A i s γ} (b : Transport R T) (c : Transport T U) : Transport R U where
  move := b.move.thenMove c.move
  domain x := (b.domain x).trans (c.domain _)
  lt_iff x y hx hy := (b.lt_iff x y hx hy).trans (c.lt_iff _ _ ((b.domain x).mp hx) ((b.domain y).mp hy))

end Transport

variable [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α]
variable [DenselyOrdered β] [NoMinOrder β] [NoMaxOrder β]
variable [Countable S] [∀ t, Countable (X t)] [∀ t r, Finite (A.Colour t r)]

omit [NoMinOrder β] in
/-- Opposite failures over two different finite frames can be combined.
    Pull the second frame back along the actual transport, pin both frames,
    and conjugate the operation for the second failure. -/
theorem opposite_obstruction (hJ : FiniteFamily J) (hH : FiniteFamily H)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (o : R.Point) (b : Transport R T) (F : R.FailedTest) (G : T.reverse.FailedTest) :
    CoordinateCharts.Coordinate.HasNAEObstruction A := by
  let z : Assignment H X := fun t j => b.move.backward t (h t j)
  let U := extendReference R z
  have hd (x : U.Point) : R.Domain x.val := (extend_domain_iff R z x.val).mp x.property
  let p : U.Point := ⟨o.val,(extend_domain_iff R z o.val).mpr o.property⟩
  apply U.obstruction_of_clauses (hJ.sum hH) hh p
  · intro n f hf hp
    have hpR : Pins g f := fun t j => hp t (.inl j)
    let φ (x : U.Point) : R.Point := ⟨x.val,hd x⟩
    exact max_transfer U R φ (fun _ _ => Iff.rfl) (U.op f hf hp) (R.op f hf hpR)
      (fun _ => rfl) (F.max_closed (R := R) n f hf hpR)
  · intro n f hf hp
    have hpz : Pins z f := fun t j => hp t (.inr j)
    have hpT : Pins h (conjugate b.move f) := conjugate_pins b.move hpz
    let b' : Transport U.reverse T.reverse := {
      move := b.move
      domain := fun x => (extend_domain_iff R z x).trans (b.domain x)
      lt_iff := fun x y hx hy => b.lt_iff y x ((extend_domain_iff R z y).mp hy)
        ((extend_domain_iff R z x).mp hx) }
    change U.reverse.MaxClosed (U.reverse.op f hf hp)
    exact max_transfer U.reverse T.reverse b'.point b'.point_lt (U.reverse.op f hf hp)
      (T.reverse.op (conjugate b.move f) (conjugate_preserves b.move hf) hpT)
      (fun xs => b'.point_op hf hp hpT xs)
      (G.max_closed (R := T.reverse) n (conjugate b.move f) (conjugate_preserves b.move hf) hpT)

end Transport

section Uniform
universe k
variable {K : Type k} {J : K → S → Type v} {g : ∀ k, Assignment (J k) X} {s : S}
variable {Q : K → Type a} [∀ k, LinearOrder (Q k)]
variable [∀ k, DenselyOrdered (Q k)] [∀ k, NoMinOrder (Q k)] [∀ k, NoMaxOrder (Q k)]
variable [Finite S] [DecidableEq S] [∀ t, Countable (X t)] [∀ t r, Finite (A.Colour t r)]
variable (R : ∀ k, Reference A (g k) s (Q k))

/-- One orientation works over an entire transport class of references,
    even when the class is infinite and all finite naming frames differ. -/
theorem uniform_transport_family
    (hJ : ∀ k, FiniteFamily (J k))
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hpoint : ∀ k, Nonempty (R k).Point)
    (ht : ∀ k l, Nonempty (Transport (R k) (R l))) :
    (∀ k, (R k).PrependRule) ∨ ∀ k, (R k).reverse.PrependRule := by
  classical
  by_cases hf : ∀ k, ¬ Nonempty (R k).FailedTest
  · exact Or.inl (fun k => (R k).rule_of_no_failure (hf k))
  · push Not at hf
    obtain ⟨k,⟨F⟩⟩ := hf
    obtain ⟨o⟩ := hpoint k
    refine Or.inr (fun l => (R l).reverse.rule_of_no_failure ?_)
    rintro ⟨G⟩
    obtain ⟨b⟩ := ht k l
    exact StandardNonhard.no_nae hno (fun _ => relocates_of_homogeneous hh)
      (opposite_obstruction (R k) (R l) (hJ k) (hJ l) hh o b F G)

/-- It suffices to give one common reference and actual transport from
    it to every member of the family. -/
theorem uniform_from_base (k₀ : K)
    (hJ : ∀ k, FiniteFamily (J k))
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hpoint : Nonempty (R k₀).Point)
    (ht : ∀ k, Nonempty (Transport (R k₀) (R k))) :
    (∀ k, (R k).PrependRule) ∨ ∀ k, (R k).reverse.PrependRule := by
  apply uniform_transport_family R hJ hh hno
  · intro k
    obtain ⟨o⟩ := hpoint
    obtain ⟨b⟩ := ht k
    exact ⟨b.point o⟩
  · intro k l
    obtain ⟨b⟩ := ht k
    obtain ⟨c⟩ := ht l
    exact ⟨b.symm.trans c⟩

end Uniform
end NspFormalization.SafeComponentDisplay
