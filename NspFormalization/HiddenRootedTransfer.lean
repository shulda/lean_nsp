import NspFormalization.RootedMaps

namespace NspFormalization.HiddenRootedTransfer
open OrbitAvoidance CoordinateForest CutGeometry RootedSquares RootedMaps RootedCuts BinaryExtraction
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {s : S} {H : SubgroupData (Relabelling A)} {o : X s}

abbrev Sites (A : Palette S X) (H : SubgroupData (Relabelling A)) (o : X s) :=
  (sortAction A s).Orbit H o

/-- The actual orbit of the subgroup, not a formal list of colours. -/
def move (g : Relabelling A) (hg : H.mem g) (x : Sites A H o) : Sites A H o :=
  ⟨g.forward s x.val,by
    obtain ⟨h,hh,he⟩ := x.property
    exact ⟨g*h,H.mul_mem hg hh,by
      rw [(sortAction A s).mul_act,he]; rfl⟩⟩

theorem align (x y : Sites A H o) : ∃ g : Relabelling A, ∃ hg : H.mem g, move g hg x = y := by
  obtain ⟨g,hg,hx⟩ := x.property
  obtain ⟨h,hh,hy⟩ := y.property
  refine ⟨h*g⁻¹,H.mul_mem hh (H.inv_mem hg),Subtype.ext ?_⟩
  change (sortAction A s).act (h*g⁻¹) x.val = y.val
  rw [← hx,(sortAction A s).mul_act,(sortAction A s).inv_act,hy]

def Invariant (K : Setoid (Sites A H o)) : Prop :=
  ∀ (g : Relabelling A) (hg : H.mem g) (x y : Sites A H o), K.r x y → K.r (move g hg x) (move g hg y)

/-- The realization input asks for an actual finite real frame whose fixer
    lies in H and over which all four bottom-separated points have one type. -/
def FourFrame (F : Setoid (X s)) (A : Palette S X) (H : SubgroupData (Relabelling A)) (o : X s) : Prop :=
  ∀ a b x y : Sites A H o,
    ¬ F.r a.val b.val → ¬ F.r a.val x.val → ¬ F.r a.val y.val →
    ¬ F.r b.val x.val → ¬ F.r b.val y.val → ¬ F.r x.val y.val →
    ∃ (J : S → Type v) (g : Assignment J X), FiniteFamily J ∧
      (∀ e : Relabelling A, (∀ t j, e.forward t (g t j) = g t j) → H.mem e) ∧
      SameRoot (A := A) g b.val a.val ∧ SameRoot (A := A) g x.val a.val ∧
      SameRoot (A := A) g y.val a.val

/-- The real rooted-cut theorem, with its exact hypotheses exposed. -/
def RealCuts (A : Palette S X) (s : S) : Prop :=
  ∀ (J : S → Type v) (g : Assignment J X), FiniteFamily J → ∀ a : X s,
    ∀ K : Setoid (Root (A := A) g a), RootInvariant g K →
      ∃ E : Setoid (X s), ColourInvariant (A.colour s s) E ∧
        ∀ x y : Root (A := A) g a, K.r x y ↔ E.r x.val y.val

variable {F : Setoid (X s)} (hF : ColourInvariant (A.colour s s) F)

include hF in
/-- One actual subgroup element moves both owners of a witness pair away
    from both owners of the test pair, by the finite coset avoidance lemma. -/
theorem avoid_pair (a b x y : Sites A H o)
    (ha : Infinite ((cutAction F hF).Orbit H (Quotient.mk F a.val)))
    (hb : Infinite ((cutAction F hF).Orbit H (Quotient.mk F b.val))) :
    ∃ (g : Relabelling A) (hg : H.mem g),
      ¬ F.r (move g hg a).val x.val ∧ ¬ F.r (move g hg a).val y.val ∧
      ¬ F.r (move g hg b).val x.val ∧ ¬ F.r (move g hg b).val y.val := by
  let T := cutAction F hF
  let aa := Quotient.mk F a.val
  let bb := Quotient.mk F b.val
  let xx := Quotient.mk F x.val
  let yy := Quotient.mk F y.val
  let L := [(aa,xx),(aa,yy),(bb,xx),(bb,yy)]
  have hinf : ∀ p ∈ L, Infinite (T.Orbit H p.1) := by
    intro p hp
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ha
    · exact ha
    · exact hb
    · exact hb
  obtain ⟨g,hg,havoid⟩ := T.avoid H L hinf
  refine ⟨g,hg,?_,?_,?_,?_⟩
  · intro h; exact havoid (aa,xx) (by simp [L]) (Quotient.sound h)
  · intro h; exact havoid (aa,yy) (by simp [L]) (Quotient.sound h)
  · intro h; exact havoid (bb,xx) (by simp [L]) (Quotient.sound h)
  · intro h; exact havoid (bb,yy) (by simp [L]) (Quotient.sound h)

variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable {K : Setoid (Sites A H o)} (hK : Invariant K)

include hh hK in
/-- Restrict the subgroup equivalence to a real rooted type. Real ROOT
    extends it to a cut on the entire real sort. -/
theorem restrict_real {J : S → Type v} (g : Assignment J X) (hJ : FiniteFamily J)
    (hfix : ∀ e : Relabelling A, (∀ t j, e.forward t (g t j) = g t j) → H.mem e)
    (root : Sites A H o) (real : RealCuts A s) :
    ∃ D : Setoid (X s), ColourInvariant (A.colour s s) D ∧
      ∀ x y : Sites A H o, SameRoot (A := A) g x.val root.val → SameRoot (A := A) g y.val root.val →
        (K.r x y ↔ D.r x.val y.val) := by
  have member (x : Root (A := A) g root.val) : ∃ e, H.mem e ∧ (sortAction A s).act e o = x.val := by
    obtain ⟨a,ha,hm⟩ := (sameRoot_iff_orbit g hJ (fun _ => relocates_of_homogeneous hh) root.val x.val).mp
      (fun t j => (x.property t j).symm)
    obtain ⟨b,hb,hr⟩ := root.property
    refine ⟨a*b,H.mul_mem (hfix a ha) hb,?_⟩
    rw [(sortAction A s).mul_act,hr]
    exact hm
  let inc (x : Root (A := A) g root.val) : Sites A H o := ⟨x.val,member x⟩
  let R : Setoid (Root (A := A) g root.val) := ⟨fun x y => K.r (inc x) (inc y),
    ⟨fun _ => K.iseqv.refl _,K.iseqv.symm,K.iseqv.trans⟩⟩
  have hR : RootInvariant g R := by
    intro x y e he x' y' hx hy hr
    have ex : move e (hfix e he) (inc x) = inc x' := Subtype.ext hx
    have ey : move e (hfix e he) (inc y) = inc y' := Subtype.ext hy
    change K.r (inc x') (inc y')
    rw [← ex,← ey]
    exact hK e (hfix e he) (inc x) (inc y) hr
  obtain ⟨D,hD,hd⟩ := real J g hJ root.val R hR
  refine ⟨D,hD,fun x y hx hy => ?_⟩
  have ex : inc ⟨x.val,hx⟩ = x := Subtype.ext rfl
  have ey : inc ⟨y.val,hy⟩ = y := Subtype.ext rfl
  have he := hd ⟨x.val,hx⟩ ⟨y.val,hy⟩
  change K.r (inc ⟨x.val,hx⟩) (inc ⟨y.val,hy⟩) ↔ D.r x.val y.val at he
  rwa [ex,ey] at he

include hF hh hK in
/-- An external related witness transfers its generated cut to any external
    test pair. The four points are first made bottom-separated. -/
theorem external_transfer (frame : FourFrame F A H o) (real : RealCuts A s)
    (a b : Sites A H o) (hab : K.r a b) (hneq : ¬ F.r a.val b.val)
    (ha : Infinite ((cutAction F hF).Orbit H (Quotient.mk F a.val)))
    (hb : Infinite ((cutAction F hF).Orbit H (Quotient.mk F b.val)))
    (x y : Sites A H o) (hxy : (generated (A.colour s s a.val b.val)).r x.val y.val)
    (hnxy : ¬ F.r x.val y.val) : K.r x y := by
  obtain ⟨e,he,hax,hay,hbx,hby⟩ := avoid_pair hF a b x y ha hb
  let a' := move e he a
  let b' := move e he b
  have hc : A.colour s s a'.val b'.val = A.colour s s a.val b.val := e.preserves s s _ _
  have hn : ¬ F.r a'.val b'.val := fun h => hneq ((hF _ _ _ _ hc).mp h)
  obtain ⟨J,g,hJ,hfix,hrb,hrx,hry⟩ := frame a' b' x y hn hax hay hbx hby hnxy
  obtain ⟨D,hD,hd⟩ := restrict_real hh hK g hJ hfix a' real
  have hdab : D.r a'.val b'.val := (hd a' b' (fun _ _ => rfl) hrb).mp (hK e he a b hab)
  have href : Refines (generated (A.colour s s a.val b.val)) D := by
    apply generated_least
    intro u v huv
    exact (hD _ _ _ _ (hc.trans huv.symm)).mp hdab
  exact (hd x y hrx hry).mpr (href _ _ hxy)

include hF hh hK in
/-- Once an external witness generates a cut, relatedness transfers to
    every pair inside that cut, also to mates by a common external neighbour. -/
theorem external_closure (frame : FourFrame F A H o) (real : RealCuts A s)
    (a b : Sites A H o) (hab : K.r a b) (hneq : ¬ F.r a.val b.val)
    (ha : Infinite ((cutAction F hF).Orbit H (Quotient.mk F a.val)))
    (hb : Infinite ((cutAction F hF).Orbit H (Quotient.mk F b.val)))
    (x y : Sites A H o) (hxy : (generated (A.colour s s a.val b.val)).r x.val y.val) : K.r x y := by
  classical
  by_cases hn : F.r x.val y.val
  · obtain ⟨e,he,hx⟩ := align a x
    let z := move e he b
    have hc : A.colour s s x.val z.val = A.colour s s a.val b.val := by
      rw [← hx]; exact e.preserves s s _ _
    have hxz : (generated (A.colour s s a.val b.val)).r x.val z.val := generated_edge hc
    have hnz : ¬ F.r x.val z.val := fun h => hneq ((hF _ _ _ _ hc).mp h)
    have hyz : ¬ F.r y.val z.val := fun h => hnz (F.iseqv.trans hn h)
    have hcut : (generated (A.colour s s a.val b.val)).r y.val z.val :=
      (generated _).iseqv.trans ((generated _).iseqv.symm hxy) hxz
    exact K.iseqv.trans (external_transfer hF hh hK frame real a b hab hneq ha hb x z hxz hnz)
      (K.iseqv.symm (external_transfer hF hh hK frame real a b hab hneq ha hb y z hcut hyz))
  · exact external_transfer hF hh hK frame real a b hab hneq ha hb x y hxy hn

include hF hK in
/-- The bottom case needs only uniqueness of a distinct mate. If the
    witness is diagonal, its generated cut is equality. -/
theorem bottom_closure (small : ∀ x y z : X s, F.r x y → F.r x z → y ≠ x → z ≠ x → y = z)
    (a b : Sites A H o) (hab : K.r a b) (hbot : F.r a.val b.val)
    (x y : Sites A H o) (hxy : (generated (A.colour s s a.val b.val)).r x.val y.val) : K.r x y := by
  classical
  have href : Refines (generated (A.colour s s a.val b.val)) F :=
    generated_least _ F (fun u v huv => (hF _ _ _ _ huv).mpr hbot)
  by_cases hd : a.val = b.val
  · have hEq : Refines (generated (A.colour s s a.val b.val)) (Setoid.ker id) := by
      apply generated_least
      intro u v huv
      apply (A.identity_iff s u v).mp
      exact huv.trans ((A.identity_iff s _ _).mpr hd)
    have h : x = y := Subtype.ext (hEq _ _ hxy)
    rw [h]
  by_cases h : x = y
  · rw [h]
  obtain ⟨e,he,hx⟩ := align a x
  let z := move e he b
  have hz : z.val ≠ x.val := by
    intro h'
    apply hd
    exact (sortAction A s).act_injective e (by
      change e.forward s a.val = e.forward s b.val
      have ha' : e.forward s a.val = x.val := congrArg Subtype.val hx
      exact ha'.trans h'.symm)
  have hcol : A.colour s s x.val z.val = A.colour s s a.val b.val := by
    rw [← hx]; exact e.preserves s s _ _
  have hfz : F.r x.val z.val := (hF _ _ _ _ hcol).mpr hbot
  have hy : y.val ≠ x.val := fun heq => h (Subtype.ext heq.symm)
  have heq : z = y := Subtype.ext (small _ _ _ hfz (href _ _ hxy) hz hy)
  have hk := hK e he a b hab
  rw [hx,show move e he b = y from heq] at hk
  exact hk

include hF hh hK in
/-- Every invariant equivalence on a hidden stabilizer orbit is a real
    cut restriction once the four-point real-frame realization is known.
    Only nontrivial bottom-owner orbits need be infinite. -/
theorem classify [Finite (A.Colour s s)] (frame : FourFrame F A H o) (real : RealCuts A s)
    (small : ∀ x y z : X s, F.r x y → F.r x z → y ≠ x → z ≠ x → y = z)
    (inf : (∃ a b : Sites A H o, ¬ F.r a.val b.val) → ∀ a : Sites A H o,
      Infinite ((cutAction F hF).Orbit H (Quotient.mk F a.val)))
    (chain : ∀ E D : Setoid (X s), ColourInvariant (A.colour s s) E → ColourInvariant (A.colour s s) D →
      Refines E D ∨ Refines D E) :
    ∃ E : Setoid (X s), ColourInvariant (A.colour s s) E ∧ ∀ x y : Sites A H o, K.r x y ↔ E.r x.val y.val := by
  classical
  let P (p : A.Colour s s) := ∃ x y : Sites A H o, K.r x y ∧ A.colour s s x.val y.val = p
  let a : Sites A H o := ⟨o,1,H.one_mem,(sortAction A s).one_act o⟩
  have hp : ∃ p, P p := ⟨_,a,a,K.iseqv.refl _,rfl⟩
  have inv (p : A.Colour s s) : ColourInvariant (A.colour s s) (generated p) := generated_invariant (pair_align hh) p
  have close (p : A.Colour s s) (hp : P p) (x y : Sites A H o) (he : (generated p).r x.val y.val) : K.r x y := by
    obtain ⟨a,b,hab,rfl⟩ := hp
    by_cases hbot : F.r a.val b.val
    · exact bottom_closure hF hK small a b hab hbot x y he
    · have h := inf ⟨a,b,hbot⟩
      exact external_closure hF hh hK frame real a b hab hbot (h a) (h b) x y he
  have choose (l : List (A.Colour s s)) : ∃ p, P p ∧ ∀ q ∈ l, P q → Refines (generated q) (generated p) := by
    induction l with
    | nil => obtain ⟨p,hp⟩ := hp; exact ⟨p,hp,by simp⟩
    | cons q qs ih =>
      obtain ⟨p,hp,hm⟩ := ih
      by_cases hq : P q
      · rcases chain (generated q) (generated p) (inv q) (inv p) with hl | hr
        · refine ⟨p,hp,fun r hmem hR => ?_⟩
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact hl
          · exact hm r hmem hR
        · refine ⟨q,hq,fun r hmem hR => ?_⟩
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact fun _ _ e => e
          · exact fun x y e => hr x y (hm r hmem hR x y e)
      · refine ⟨p,hp,fun r hmem hR => ?_⟩
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact (hq hR).elim
        · exact hm r hmem hR
  let : Fintype (A.Colour s s) := Fintype.ofFinite _
  obtain ⟨p,hp,hm⟩ := choose (Finset.univ.toList)
  refine ⟨generated p,inv p,fun x y => ⟨?_,close p hp x y⟩⟩
  intro hxy
  exact hm (A.colour s s x.val y.val) (by simp) ⟨x,y,hxy,rfl⟩ _ _ (generated_edge rfl)

end NspFormalization.HiddenRootedTransfer
