import NspFormalization.RootedCuts

namespace NspFormalization.TopCuts
open CutGeometry CoordinateForest BipartiteComponents BinaryExtraction OrbitAvoidance
open PacketSwaps
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {s t : S}

abbrev Proper {α : Type v} (E : Setoid α) : Prop := ∃ x y, ¬ E.r x y

/-- The largest proper real invariant cut on a nontrivial sort. -/
structure IsTop (A : Palette S X) (s : S) (E : Setoid (X s)) : Prop where
  invariant : ColourInvariant (A.colour s s) E
  proper : Proper E
  largest : ∀ F : Setoid (X s), ColourInvariant (A.colour s s) F → Proper F → Refines F E

theorem exists_top [Finite (A.Colour s s)] (hno : CutChain.ObstructionFree A)
    (ha : PointAlign (A.colour s s)) (nontrivial : ∃ a b : X s, a ≠ b) :
    ∃ E : Setoid (X s), IsTop A s E := by
  classical
  let I := {E : Setoid (X s) // ColourInvariant (A.colour s s) E}
  let : Finite I := CutChain.finite_cuts (A.colour s s)
  let : Fintype I := Fintype.ofFinite _
  let D : I := ⟨Setoid.ker id,fun a b c d h => by
    change a = b ↔ c = d
    rw [← A.identity_iff s a b,← A.identity_iff s c d,h]⟩
  have hd : Proper D.val := nontrivial
  have choose (l : List I) : ∃ E : I, Proper E.val ∧ ∀ F ∈ l, Proper F.val → Refines F.val E.val := by
    induction l with
    | nil => exact ⟨D,hd,by simp⟩
    | cons F fs ih =>
      obtain ⟨E,hE,hm⟩ := ih
      by_cases hF : Proper F.val
      · rcases CutChain.comparable hno F.val E.val F.property E.property ha with h | h
        · refine ⟨E,hE,fun G hg hp => ?_⟩
          rcases List.mem_cons.mp hg with rfl | hg
          · exact h
          · exact hm G hg hp
        · refine ⟨F,hF,fun G hg hp => ?_⟩
          rcases List.mem_cons.mp hg with rfl | hg
          · exact fun _ _ e => e
          · exact fun x y e => h x y (hm G hg hp x y e)
      · refine ⟨E,hE,fun G hg hp => ?_⟩
        rcases List.mem_cons.mp hg with rfl | hg
        · exact (hF hp).elim
        · exact hm G hg hp
  obtain ⟨E,hE,hm⟩ := choose (Finset.univ.toList)
  exact ⟨E.val,E.property,hE,fun F hF hp => hm ⟨F,hF⟩ (by simp) hp⟩

theorem top_unique {E F : Setoid (X s)} (hE : IsTop A s E) (hF : IsTop A s F) : E = F :=
  Setoid.ext (fun x y => ⟨hF.largest E hE.invariant hE.proper x y,hE.largest F hF.invariant hF.proper x y⟩)

/-- The matching floor is expressed without selecting a matching when none exists. -/
def AboveFloor (A : Palette S X) (s : S) (E : Setoid (X s)) : Prop :=
  ∀ F : Setoid (X s), ColourInvariant (A.colour s s) F → TwoPointClasses F → Refines F E

theorem top_above_floor [Infinite (X s)] {E : Setoid (X s)} (hE : IsTop A s E) : AboveFloor A s E := by
  intro F hF hm
  apply hE.largest F hF
  by_contra hn
  have hall (x y : X s) : F.r x y := by
    by_contra h; exact hn ⟨x,y,h⟩
  let o : X s := Classical.choice (inferInstance : Nonempty (X s))
  obtain ⟨a,_,_,hc⟩ := hm o
  classical
  let code (x : X s) : Bool := decide (x = o)
  have hi : Function.Injective code := by
    intro x y he
    have hx := hc x (hall o x)
    have hy := hc y (hall o y)
    rcases hx with rfl|hx <;> rcases hy with rfl|hy
    · rfl
    · have h : y = o := of_decide_eq_true (by simpa [code] using he.symm)
      exact h.symm
    · exact of_decide_eq_true (by simpa [code] using he)
    · exact hx.trans hy.symm
  exact Infinite.not_finite (Finite.of_injective code hi)

/-- Use the existing quotient action; this local abbreviation introduces
    no action other than that of the actual real relabellings. -/
private abbrev qAction {s : S} (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) :
    Action (Relabelling A) (Quotient E) :=
  quotientAction (sortAction A s) E (fun a x y h => (hE _ _ _ _ (a.preserves s s x y)).mpr h)

def toCut (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) : Hom (sortAction A s) (qAction E hE) :=
  ⟨Quotient.mk E,fun _ _ => rfl⟩

theorem toCut_surjective (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) :
    Function.Surjective (toCut E hE) := Quotient.mk_surjective

def project {E F : Setoid (X s)} (hE : ColourInvariant (A.colour s s) E) (hF : ColourInvariant (A.colour s s) F)
    (href : Refines E F) : Hom (qAction E hE) (qAction F hF) where
  toFun := Quotient.lift (fun x => Quotient.mk F x) (fun x y h => Quotient.sound (href x y h))
  equivariant _ q := Quotient.inductionOn q (fun _ => rfl)

theorem project_surjective {E F : Setoid (X s)} (hE : ColourInvariant (A.colour s s) E) (hF : ColourInvariant (A.colour s s) F)
    (href : Refines E F) : Function.Surjective (project hE hF href) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro x; exact ⟨Quotient.mk E x,rfl⟩

theorem quotient_transitive (hh : (full A).EdgeTransitive) (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) :
    Hom.Transitive (qAction E hE) := by
  intro a b
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective a
  obtain ⟨y,rfl⟩ := Quotient.mk_surjective b
  obtain ⟨g,hg⟩ := sort_transitive hh s x y
  exact ⟨g,congrArg (Quotient.mk E) hg⟩

/-- Fixed cut values over one cut value are finite, even if the fine
    colours of representatives are not well defined on the quotient. -/
theorem quotient_fixed_finite [Finite (A.Colour s s)] (hh : (full A).EdgeTransitive)
    (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E) (o : Quotient E) :
    Finite {q : Quotient E // Hom.Fixed (qAction E hE) (qAction E hE) o q} := by
  classical
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective o
  let T := qAction E hE
  let F := {q : Quotient E // Hom.Fixed T T (Quotient.mk E a) q}
  let rep (x : F) : X s := Classical.choose (Quotient.mk_surjective x.val)
  have hr (x : F) : Quotient.mk E (rep x) = x.val := Classical.choose_spec (Quotient.mk_surjective x.val)
  apply Finite.of_injective (fun x : F => A.colour s s a (rep x))
  intro x y he
  obtain ⟨g,_,hg⟩ := hh s s (a,rep x) (a,rep y) he
  have ha : g.forward s a = a := congrArg Prod.fst hg
  have hb : g.forward s (rep x) = rep y := congrArg Prod.snd hg
  have hfix : T.act g (Quotient.mk E a) = Quotient.mk E a := congrArg (Quotient.mk E) ha
  have hxy : T.act g x.val = y.val := by
    rw [← hr x,← hr y]
    exact congrArg (Quotient.mk E) hb
  exact Subtype.ext ((x.property g hfix).symm.trans hxy)

/-- A self-map of an actual quotient action above the bottom matching
    must be the identity. The finite section used in the proof is a
    section of the original fine sort, not an assumed normal quotient. -/
theorem quotient_self_id [Finite (A.Colour s s)] (hh : (full A).EdgeTransitive)
    (hno : CutChain.ObstructionFree A) (E : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (floor : AboveFloor A s E) (f : Hom (qAction E hE) (qAction E hE)) : f = Hom.id _ := by
  classical
  apply Hom.ext
  intro q
  let T := qAction E hE
  have hfin := quotient_fixed_finite hh E hE q
  have hinj := Hom.self_injective f (quotient_transitive hh E hE) q hfin
  have he := Hom.stab_eq_of_injective f hinj q
  let F : Setoid (X s) := {
    r x y := Hom.StabEq T (Quotient.mk E x) (Quotient.mk E y)
    iseqv := ⟨fun _ => (Hom.stabSetoid T).iseqv.refl _,fun h => (Hom.stabSetoid T).iseqv.symm h,
      fun h k => (Hom.stabSetoid T).iseqv.trans h k⟩ }
  have href : Refines E F := by
    intro x y h
    change Hom.StabEq T (Quotient.mk E x) (Quotient.mk E y)
    rw [Quotient.sound h]
    exact (Hom.stabSetoid T).iseqv.refl _
  have hF : ColourInvariant (A.colour s s) F := by
    intro a b c d hc
    obtain ⟨g,_,hg⟩ := hh s s (a,b) (c,d) hc
    have ha : g.forward s a = c := congrArg Prod.fst hg
    have hb : g.forward s b = d := congrArg Prod.snd hg
    have ha' : T.act g (Quotient.mk E a) = Quotient.mk E c := congrArg (Quotient.mk E) ha
    have hb' : T.act g (Quotient.mk E b) = Quotient.mk E d := congrArg (Quotient.mk E) hb
    change Hom.StabEq T (Quotient.mk E a) (Quotient.mk E b) ↔ Hom.StabEq T (Quotient.mk E c) (Quotient.mk E d)
    rw [← ha',← hb']
    constructor
    · exact Hom.stab_invariant T g
    · intro h
      have h' := Hom.stab_invariant T g⁻¹ h
      rwa [T.inv_act,T.inv_act] at h'
  obtain ⟨a,ha⟩ := Quotient.mk_surjective q
  obtain ⟨b,hb⟩ := Quotient.mk_surjective (f q)
  have hab : F.r a b := by
    change Hom.StabEq T (Quotient.mk E a) (Quotient.mk E b)
    rw [ha,hb]; exact he
  by_contra hne
  have hstrict : ¬ Refines F E := by
    intro h
    have e := Quotient.sound (h a b hab)
    rw [ha,hb] at e
    exact hne e.symm
  have hfc : Finite (CutClass (Hom.stabSetoid T) q) := Hom.stab_class_finite q hfin
  let U := CoordinateCharts.Coordinate.restrictedSetoid E F a
  let k : Quotient U → CutClass (Hom.stabSetoid T) q := Quotient.lift
    (fun x => ⟨Quotient.mk E x.val,by rw [← ha]; exact x.property⟩)
    (fun x y h => Subtype.ext (Quotient.sound h))
  have hki : Function.Injective k := by
    intro x y h
    revert h
    refine Quotient.inductionOn₂ x y ?_
    intro x y h
    exact Quotient.sound (Quotient.exact (s := E) (congrArg Subtype.val h))
  let : Finite (Quotient U) := Finite.of_injective k hki
  have hp : PointAlign (A.colour s s) := by
    intro x y
    obtain ⟨g,hg⟩ := sort_transitive hh s x y
    exact ⟨⟨g.forward s,g.backward s,g.backward_forward s,g.forward_backward s⟩,hg,g.preserves s s⟩
  have hmatching := (CutChain.finite_section hno E F hE hF hp href hstrict a).2
  exact hstrict (floor F hF hmatching)

/-- The factor maps to the top of a sort use the largest proper cut,
    after reading the kernel on the original real sort. -/
theorem factor_top (hh : (full A).EdgeTransitive)
    {T : Setoid (X s)} (hT : IsTop A s T)
    {F : Setoid (X t)} (hF : ColourInvariant (A.colour t t) F) (hp : Proper F)
    (f : Hom (sortAction A s) (qAction F hF)) (hs : Function.Surjective f) :
    ∃ k : Hom (qAction F hF) (qAction T hT.invariant),
      ∀ x, k (f x) = Quotient.mk T x := by
  have hK := real_kernel_invariant _ f hh
  have hproper : Proper (Hom.kernel f) := by
    obtain ⟨a,b,hab⟩ := hp
    obtain ⟨x,hx⟩ := hs (Quotient.mk F a)
    obtain ⟨y,hy⟩ := hs (Quotient.mk F b)
    refine ⟨x,y,fun e => hab (Quotient.exact ?_)⟩
    exact hx.symm.trans (e.trans hy)
  have href : Refines (Hom.kernel f) T := hT.largest _ hK hproper
  let k := Hom.factor f (toCut T hT.invariant) hs
    (fun x y e => Quotient.sound (href x y e))
  exact ⟨k,Hom.factor_apply f (toCut T hT.invariant) hs _⟩

/-- Actual equivariant equivalence of cut actions. -/
structure CutEquiv {E : Setoid (X s)} {F : Setoid (X t)}
    (hE : ColourInvariant (A.colour s s) E) (hF : ColourInvariant (A.colour t t) F) where
  equiv : Quotient E ≃ Quotient F
  equivariant : ∀ a q, equiv ((qAction E hE).act a q) = (qAction F hF).act a (equiv q)

namespace CutEquiv
variable {E : Setoid (X s)} {F : Setoid (X t)}
variable {hE : ColourInvariant (A.colour s s) E} {hF : ColourInvariant (A.colour t t) F}

def hom (e : CutEquiv hE hF) : Hom (qAction E hE) (qAction F hF) := ⟨e.equiv,e.equivariant⟩

def symm (e : CutEquiv hE hF) : CutEquiv hF hE where
  equiv := e.equiv.symm
  equivariant a q := by
    apply e.equiv.injective
    rw [e.equiv.apply_symm_apply,e.equivariant,e.equiv.apply_symm_apply]

end CutEquiv

/-- An equivalence between any two proper invariant cut quotients
    descends to an equivalence at their actual top cuts, preserving the
    matched values. No freeness or triangle normality of quotient palettes
    is used in this descent. -/
theorem top_transport (hh : (full A).EdgeTransitive)
    {E : Setoid (X s)} {F : Setoid (X t)}
    (hE : ColourInvariant (A.colour s s) E) (hF : ColourInvariant (A.colour t t) F)
    (hpE : Proper E) (hpF : Proper F)
    {T : Setoid (X s)} {U : Setoid (X t)} (hT : IsTop A s T) (hU : IsTop A t U)
    (e : CutEquiv hE hF) :
    ∃ d : CutEquiv hT.invariant hU.invariant,
      ∀ x y, e.equiv (Quotient.mk E x) = Quotient.mk F y →
        d.equiv (Quotient.mk T x) = Quotient.mk U y := by
  let f := (project hF hU.invariant (hU.largest F hF hpF)).comp (e.hom.comp (toCut E hE))
  let k := (project hE hT.invariant (hT.largest E hE hpE)).comp (e.symm.hom.comp (toCut F hF))
  have hf : Function.Surjective f := (project_surjective hF hU.invariant (hU.largest F hF hpF)).comp
    (e.equiv.surjective.comp (toCut_surjective E hE))
  have hk : Function.Surjective k := (project_surjective hE hT.invariant (hT.largest E hE hpE)).comp
    (e.equiv.symm.surjective.comp (toCut_surjective F hF))
  obtain ⟨back,hback⟩ := factor_top hh hT hU.invariant hU.proper f hf
  obtain ⟨forth,hforth⟩ := factor_top hh hU hT.invariant hT.proper k hk
  have matched (x : X s) (y : X t) (h : e.equiv (Quotient.mk E x) = Quotient.mk F y) :
      back (Quotient.mk U y) = Quotient.mk T x ∧ forth (Quotient.mk T x) = Quotient.mk U y := by
    have h₁ : f x = Quotient.mk U y := by
      change project hF hU.invariant (hU.largest F hF hpF) (e.equiv (Quotient.mk E x)) = _
      rw [h]; rfl
    have h₂ : k y = Quotient.mk T x := by
      change project hE hT.invariant (hT.largest E hE hpE) (e.equiv.symm (Quotient.mk F y)) = _
      rw [← h,e.equiv.symm_apply_apply]; rfl
    exact ⟨h₁ ▸ hback x,h₂ ▸ hforth y⟩
  let d : Quotient T ≃ Quotient U := {
    toFun := forth
    invFun := back
    left_inv := by
      intro q
      refine Quotient.inductionOn q ?_
      intro x
      obtain ⟨y,hy⟩ := Quotient.mk_surjective (e.equiv (Quotient.mk E x))
      have h := matched x y hy.symm
      change back (forth (Quotient.mk T x)) = _
      rw [h.2,h.1]
    right_inv := by
      intro q
      refine Quotient.inductionOn q ?_
      intro y
      obtain ⟨x,hx⟩ := Quotient.mk_surjective (e.equiv.symm (Quotient.mk F y))
      have h := matched x y (by rw [hx,e.equiv.apply_symm_apply])
      change forth (back (Quotient.mk U y)) = _
      rw [h.1,h.2] }
  exact ⟨⟨d,forth.equivariant⟩,fun x y h => (matched x y h).2⟩

/-- Comparable real kernels and rigidity of the target imply uniqueness
    of global maps on arbitrary actual invariant cut quotients. -/
theorem quotient_map_unique [Finite (A.Colour t t)] (hh : (full A).EdgeTransitive)
    (hno : CutChain.ObstructionFree A)
    {E : Setoid (X s)} {F : Setoid (X t)} (hE : ColourInvariant (A.colour s s) E)
    (hF : ColourInvariant (A.colour t t) F) (floor : AboveFloor A t F)
    (f k : Hom (qAction E hE) (qAction F hF)) : f = k := by
  by_cases hn : Nonempty (X s)
  · let o := Classical.choice hn
    let f' := f.comp (toCut E hE)
    let k' := k.comp (toCut E hE)
    have hp : PointAlign (A.colour s s) := by
      intro x y
      obtain ⟨g,hg⟩ := sort_transitive hh s x y
      exact ⟨⟨g.forward s,g.backward s,g.backward_forward s,g.forward_backward s⟩,hg,g.preserves s s⟩
    have hf := f.surjective (quotient_transitive hh F hF) (Quotient.mk E o)
    have hk := k.surjective (quotient_transitive hh F hF) (Quotient.mk E o)
    rcases CutChain.comparable hno (Hom.kernel f') (Hom.kernel k')
        (real_kernel_invariant _ f' hh) (real_kernel_invariant _ k' hh) hp with h | h
    · have hker (x y : Quotient E) (he : f x = f y) : k x = k y := by
        obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
        obtain ⟨b,rfl⟩ := Quotient.mk_surjective y
        exact h a b he
      have hid := quotient_self_id hh hno F hF floor (Hom.factor f k hf hker)
      apply Hom.ext
      intro x
      have h := Hom.factor_apply f k hf hker x
      rw [hid] at h
      exact h
    · have hker (x y : Quotient E) (he : k x = k y) : f x = f y := by
        obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
        obtain ⟨b,rfl⟩ := Quotient.mk_surjective y
        exact h a b he
      have hid := quotient_self_id hh hno F hF floor (Hom.factor k f hk hker)
      apply Hom.ext
      intro x
      have h := Hom.factor_apply k f hk hker x
      rw [hid] at h
      exact h.symm
  · apply Hom.ext
    intro q
    obtain ⟨x,_⟩ := Quotient.mk_surjective q
    exact (hn ⟨x⟩).elim

/-- Any two equivariant top identifications of infinite real sorts agree. -/
theorem top_transport_unique [Finite (A.Colour t t)] [Infinite (X t)]
    (hh : (full A).EdgeTransitive) (hno : CutChain.ObstructionFree A)
    {T : Setoid (X s)} {U : Setoid (X t)} (hT : IsTop A s T) (hU : IsTop A t U)
    (f k : CutEquiv hT.invariant hU.invariant) : f.equiv = k.equiv := by
  have he := quotient_map_unique hh hno hT.invariant hU.invariant (top_above_floor hU) f.hom k.hom
  apply Equiv.ext
  intro x
  exact congrArg (fun h : Hom (qAction T hT.invariant) (qAction U hU.invariant) => h x) he

/-- A proper real cut of an infinite nonhard sort has infinitely many
    owners, by the finite-section obstruction on the original sort. -/
theorem proper_quotient_infinite [Infinite (X s)] (hno : CutChain.ObstructionFree A)
    (ha : PointAlign (A.colour s s)) (E : Setoid (X s))
    (hE : ColourInvariant (A.colour s s) E) (hp : Proper E) : Infinite (Quotient E) := by
  classical
  apply not_finite_iff_infinite.mp
  intro hfin
  obtain ⟨o,b,hob⟩ := hp
  let U : Setoid (X s) := ⟨fun _ _ => True,⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩⟩
  have hU : ColourInvariant (A.colour s s) U := fun _ _ _ _ _ => Iff.rfl
  let V := CoordinateCharts.Coordinate.restrictedSetoid E U o
  let k : Quotient V → Quotient E := Quotient.map Subtype.val (fun _ _ h => h)
  have hk : Function.Injective k := by
    intro q r e
    revert e
    refine Quotient.inductionOn₂ q r ?_
    intro x y he
    exact Quotient.sound (Quotient.exact (s := E) he)
  let : Finite (Quotient V) := Finite.of_injective k hk
  have hm := (CutChain.finite_section hno E U hE hU ha (fun _ _ _ => trivial)
    (fun h => hob (h o b trivial)) o).2
  obtain ⟨a,_,_,hc⟩ := hm o
  let code (x : X s) : Bool := decide (x = o)
  have hi : Function.Injective code := by
    intro x y he
    by_cases hx : x = o
    · have hy : y = o := of_decide_eq_true (by simpa [code,hx] using he.symm)
      exact hx.trans hy.symm
    · have hy : y ≠ o := by
        intro hy
        exact hx (of_decide_eq_true (by simpa [code,hy] using he))
      exact ((hc x trivial).resolve_left hx).trans ((hc y trivial).resolve_left hy).symm
  exact Infinite.not_finite (Finite.of_injective code hi)

end NspFormalization.TopCuts
