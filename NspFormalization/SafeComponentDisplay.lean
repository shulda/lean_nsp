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
end NspFormalization.SafeComponentDisplay
