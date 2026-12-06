import NspFormalization.ReferenceRankPlacement
import NspFormalization.StandardRootedCuts

namespace NspFormalization.RootedOrderRectangles
open CutGeometry RootedSquares RankTransversal RankOrdered RankSigns TopCuts
open Cslib.Complexity
universe v u w
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {J : S → Type v} (g : Assignment J X) {s : S} {o : X s}

abbrev R := Root (A := A) g o

def col (a b : R (A := A) g (o := o)) := A.colour s s a.val b.val

def Reads {B : Type u} [LT B] (f : R (A := A) g (o := o) → B) : Prop :=
  ∀ a b c d, col g a b = col g c d → (f a < f b ↔ f c < f d)

def Rectangles {B : Type u} {C : Type w} [LT B] [LT C]
    (f : R (A := A) g (o := o) → B) (k : R (A := A) g (o := o) → C) : Prop :=
  ∀ a b, (∃ z, f b < f z ∧ k z < k a) ∧ (∃ z, f b < f z ∧ k a < k z)

section Cuts
variable [Finite (A.Colour s s)]
variable (chain : ∀ F G : Setoid (X s), ColourInvariant (A.colour s s) F →
  ColourInvariant (A.colour s s) G → Refines F G ∨ Refines G F)
include chain

/-- The greatest rank present on a nontrivial rooted orbit. -/
theorem top_rank (hne : ∃ a b : R (A := A) g (o := o), a ≠ b) :
    ∃ E H : Setoid (X s), Adjacent (A := A) E H ∧
      (∀ a b : R (A := A) g (o := o), H.r a.val b.val) ∧
      (∃ a b : R (A := A) g (o := o), ¬ E.r a.val b.val) := by
  classical
  let I := {G : Setoid (X s) // ColourInvariant (A.colour s s) G}
  let : Finite I := CutChain.finite_cuts (A.colour s s)
  let : Fintype I := Fintype.ofFinite I
  let P (G : I) := ∀ a b : R (A := A) g (o := o), G.val.r a.val b.val
  let U : I := ⟨⟨fun _ _ => True,⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩⟩,
    fun _ _ _ _ _ => Iff.rfl⟩
  let B : I := ⟨⟨Eq,⟨Eq.refl,Eq.symm,Eq.trans⟩⟩,fun a b c d hc => by
    change a = b ↔ c = d
    rw [← A.identity_iff s a b,← A.identity_iff s c d,hc]⟩
  have hnB : ¬ P B := by
    obtain ⟨a,b,hab⟩ := hne
    exact fun h => hab (Subtype.ext (h a b))
  have minUpper (l : List I) : ∃ H : I, P H ∧
      ∀ G ∈ l, P G → Refines H.val G.val := by
    induction l with
    | nil => exact ⟨U,fun _ _ => trivial,by simp⟩
    | cons G gs ih =>
      obtain ⟨H,hH,hm⟩ := ih
      by_cases hg : P G
      · rcases chain H.val G.val H.property G.property with h | h
        · refine ⟨H,hH,fun K hk hp => ?_⟩
          rcases List.mem_cons.mp hk with rfl | hk
          · exact h
          · exact hm K hk hp
        · refine ⟨G,hg,fun K hk hp => ?_⟩
          rcases List.mem_cons.mp hk with rfl | hk
          · exact fun _ _ e => e
          · exact fun a b e => hm K hk hp a b (h a b e)
      · refine ⟨H,hH,fun K hk hp => ?_⟩
        rcases List.mem_cons.mp hk with rfl | hk
        · exact (hg hp).elim
        · exact hm K hk hp
  have maxLower (l : List I) : ∃ E : I, ¬ P E ∧
      ∀ G ∈ l, ¬ P G → Refines G.val E.val := by
    induction l with
    | nil => exact ⟨B,hnB,by simp⟩
    | cons G gs ih =>
      obtain ⟨E,hE,hm⟩ := ih
      by_cases hg : P G
      · refine ⟨E,hE,fun K hk hp => ?_⟩
        rcases List.mem_cons.mp hk with rfl | hk
        · exact (hp hg).elim
        · exact hm K hk hp
      · rcases chain G.val E.val G.property E.property with h | h
        · refine ⟨E,hE,fun K hk hp => ?_⟩
          rcases List.mem_cons.mp hk with rfl | hk
          · exact h
          · exact hm K hk hp
        · refine ⟨G,hg,fun K hk hp => ?_⟩
          rcases List.mem_cons.mp hk with rfl | hk
          · exact fun _ _ e => e
          · exact fun a b e => h a b (hm K hk hp a b e)
  obtain ⟨H,hH,hmH⟩ := minUpper Finset.univ.toList
  obtain ⟨E,hE,hmE⟩ := maxLower Finset.univ.toList
  have hs : ¬ Refines H.val E.val := fun h => hE (fun a b => h _ _ (hH a b))
  have hr := (chain E.val H.val E.property H.property).resolve_right hs
  refine ⟨E.val,H.val,⟨E.property,H.property,hr,hs,?_⟩,hH,?_⟩
  · intro G hG _ hstrict
    have hnG : ¬ P ⟨G,hG⟩ := fun he => hstrict (hmH ⟨G,hG⟩ (by simp) he)
    exact hmE ⟨G,hG⟩ (by simp) hnG
  · by_contra hn
    exact hE (fun a b => by by_contra h; exact hn ⟨a,b,h⟩)

end Cuts

section Native
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)]
variable (hJ : FiniteFamily J)
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))

include hJ hn hh hno in
/-- A nonconstant ordered reading cannot identify any pair at the greatest
    rank present in the rooted orbit. -/
theorem distinct_at_top {B : Type u} [LinearOrder B] (f : R (A := A) g (o := o) → B)
    (hf : Reads g f) (hnc : ∃ a b, f a ≠ f b)
    {E H : Setoid (X s)} (h : Adjacent (A := A) E H)
    (hall : ∀ a b : R (A := A) g (o := o), H.r a.val b.val)
    {a b : R (A := A) g (o := o)} (hab : ¬ E.r a.val b.val) : f a ≠ f b := by
  let K : Setoid (R (A := A) g (o := o)) := ⟨fun a b => f a = f b,⟨fun _ => rfl,Eq.symm,Eq.trans⟩⟩
  have hK : RootedCuts.RootInvariant g K := by
    intro a b e _ c d ha hb he
    change f a = f b at he
    change f c = f d
    have hc : col g a b = col g c d := by
      unfold col; rw [← ha,← hb,e.preserves]
    have hc' : col g b a = col g d c := by
      unfold col; rw [← ha,← hb,e.preserves]
    apply le_antisymm
    · exact le_of_not_gt (fun h => (lt_irrefl (f a)) (he ▸ (hf _ _ _ _ hc').mpr h))
    · exact le_of_not_gt (fun h => (lt_irrefl (f a)) (he ▸ (hf _ _ _ _ hc).mpr h))
  obtain ⟨G,hG,hread⟩ := StandardRootedCuts.rooted_cut g hJ hn hh hno K hK
  intro he
  have hg : G.r a.val b.val := (hread a b).mp he
  have hGE : ¬ Refines G E := fun hr => hab (hr _ _ hg)
  have hHG : Refines H G := by
    rcases StandardNonhard.comparable hno hh G H hG h.upper with hr | hr
    · by_contra hnG
      exact hGE (h.maximal G hG hr hnG)
    · exact hr
  obtain ⟨c,d,hcd⟩ := hnc
  exact hcd ((hread c d).mpr (hHG _ _ (hall c d)))

omit [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)] in
include hJ hn hh in
/-- Copy any realized triangle whose three pair colours occur on the actual
    rooted orbit. No homogeneity of a projected diagram is needed. -/
theorem copy_triangle {p q r : A.Colour s s} (ht : Triangle A s s s p q r)
    (hp : ∃ a b : R (A := A) g (o := o), col g a b = p)
    (hq : ∃ a b : R (A := A) g (o := o), col g a b = q)
    (hr : ∃ a b : R (A := A) g (o := o), col g a b = r) :
    ∃ a b c : R (A := A) g (o := o), col g a b = p ∧ col g b c = q ∧ col g a c = r := by
  obtain ⟨x,y,z,hxy,hyz,hxz⟩ := ht
  let Av (x y : X s) := ∃ a b : R (A := A) g (o := o), col g a b = A.colour s s x y
  have edge {a b : X s} {p : A.Colour s s} (h : A.colour s s a b = p)
      (hp : ∃ x y : R (A := A) g (o := o), col g x y = p) : Av a b := by
    obtain ⟨u,v,huv⟩ := hp
    exact ⟨u,v,huv.trans h.symm⟩
  have reverse {a b : X s} (h : Av a b) : Av b a := by
    obtain ⟨u,v,h⟩ := h
    refine ⟨v,u,?_⟩
    unfold col at *
    rw [A.colour_converse s s u.val v.val,A.colour_converse s s a b,h]
  have diag (a : X s) : Av a a :=
    ⟨⟨o,fun _ _ => rfl⟩,⟨o,fun _ _ => rfl⟩,((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm)⟩
  let f (i : ULift.{v} (Fin 3)) : X s := if i.down = 0 then x else if i.down = 1 then y else z
  have hav (i j : ULift.{v} (Fin 3)) : Av (f i) (f j) := by
    have hi : i.down = 0 ∨ i.down = 1 ∨ i.down = 2 := by omega
    have hj : j.down = 0 ∨ j.down = 1 ∨ j.down = 2 := by omega
    rcases hi with hi|hi|hi <;> rcases hj with hj|hj|hj <;> simp [f,hi,hj] <;> first
      | exact diag _
      | exact edge hxy hp
      | exact edge hyz hq
      | exact edge hxz hr
      | exact reverse (edge hxy hp)
      | exact reverse (edge hyz hq)
      | exact reverse (edge hxz hr)
  obtain ⟨t,ht,ht'⟩ := RootedCopy.copy_single g hJ hn hh f o (by
    intro i j
    obtain ⟨a,b,h⟩ := hav i j
    exact ⟨a.val,b.val,a.property,b.property,h⟩)
  exact ⟨⟨t ⟨0⟩,ht' ⟨0⟩⟩,⟨t ⟨1⟩,ht' ⟨1⟩⟩,⟨t ⟨2⟩,ht' ⟨2⟩⟩,
    (ht ⟨0⟩ ⟨1⟩).trans hxy,(ht ⟨1⟩ ⟨2⟩).trans hyz,(ht ⟨0⟩ ⟨2⟩).trans hxz⟩

omit [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)] in
include hJ hn hh in
/-- The order signs of any two actual rank colours of the same orientation
    agree for every colour-read ordered image of the rooted orbit. -/
theorem same_sign_comparison {B : Type u} [LinearOrder B] (f : R (A := A) g (o := o) → B)
    (hf : Reads g f) {E H : Setoid (X s)} {h : Adjacent (A := A) E H}
    (D : Data h o) {a b c d : R (A := A) g (o := o)}
    (hp : RankColour E H (col g a b)) (hq : RankColour E H (col g c d))
    (hs : D.Forward (col g a b) ↔ D.Forward (col g c d)) :
    f a < f b ↔ f c < f d := by
  have step (a b c d : R (A := A) g (o := o))
      (hp : RankColour E H (col g a b)) (hq : RankColour E H (col g c d))
      (hs : D.Forward (col g a b) ↔ D.Forward (col g c d))
      (hab : f a < f b) : f c < f d := by
    obtain ⟨x,y,z,hxy,hyz,hxz⟩ := copy_triangle g hJ hn hh
      (uniform_triangle D hh hp hp hq Iff.rfl hs) ⟨a,b,rfl⟩ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact (hf _ _ _ _ hxz).mp (((hf _ _ _ _ hxy).mpr hab).trans ((hf _ _ _ _ hyz).mpr hab))
  exact ⟨step a b c d hp hq hs,step c d a b hq hp hs.symm⟩

include hJ hn hh hno in
/-- Two colour-read linear orders on a single actual rooted type cannot
    have independent upper-left and upper-right quadrants. -/
theorem no_rectangles {B : Type u} {C : Type w} [LinearOrder B] [LinearOrder C]
    (f : R (A := A) g (o := o) → B) (k : R (A := A) g (o := o) → C)
    (hf : Reads g f) (hk : Reads g k) : ¬ Rectangles g f k := by
  intro rect
  let base : R (A := A) g (o := o) := ⟨o,fun _ _ => rfl⟩
  obtain ⟨a,ha,hka⟩ := (rect base base).1
  obtain ⟨b,hb,_⟩ := (rect base a).1
  have fnc : ∃ a b, f a ≠ f b := ⟨base,a,ne_of_lt ha⟩
  have knc : ∃ a b, k a ≠ k b := ⟨a,base,ne_of_lt hka⟩
  obtain ⟨E,H,h,hall,x,y,hxy⟩ := top_rank g
    (fun G K hG hK => StandardNonhard.comparable hno hh G K hG hK)
    ⟨base,a,fun e => (ne_of_lt ha) (congrArg f e)⟩
  have floor : AboveFloor A s E := by
    intro G hG htwo
    by_contra hnG
    have hHG : Refines H G := by
      rcases StandardNonhard.comparable hno hh G H hG h.upper with hr | hr
      · by_contra hnHG
        exact hnG (h.maximal G hG hr hnHG)
      · exact hr
    obtain ⟨m,_,_,hm⟩ := htwo base.val
    have ham := hm a.val (hHG _ _ (hall base a))
    have hbm := hm b.val (hHG _ _ (hall base b))
    rcases ham with he | he
    · exact (ne_of_lt ha) (congrArg f (Subtype.ext he.symm))
    rcases hbm with he' | he'
    · exact (ne_of_lt (ha.trans hb)) (congrArg f (Subtype.ext he'.symm))
    · exact (ne_of_lt hb) (congrArg f (Subtype.ext (he.trans he'.symm)))
  have neqf (a b : R (A := A) g (o := o)) (he : ¬ E.r a.val b.val) : f a ≠ f b :=
    distinct_at_top g hJ hn hh hno f hf fnc h hall he
  have neqk (a b : R (A := A) g (o := o)) (he : ¬ E.r a.val b.val) : k a ≠ k b :=
    distinct_at_top g hJ hn hh hno k hk knc h hall he
  have rank (a b : R (A := A) g (o := o)) (he : ¬ E.r a.val b.val) : RankColour E H (col g a b) :=
    ⟨a.val,b.val,rfl,hall a b,he⟩
  have rev {a b : R (A := A) g (o := o)} (he : ¬ E.r a.val b.val) : ¬ E.r b.val a.val :=
    fun e => he (E.iseqv.symm e)
  have pair : ∃ x y : R (A := A) g (o := o), ¬ E.r x.val y.val ∧ f x < f y := by
    rcases lt_or_gt_of_ne (neqf x y hxy) with he | he
    · exact ⟨x,y,hxy,he⟩
    · exact ⟨y,x,rev hxy,he⟩
  obtain ⟨x,y,hxy,hfx⟩ := pair
  rcases RankRecurrent.rank_cases hn hh hno h o floor with hr | hD
  · have cyc := (RankRecurrent.mono_and_cyclic hn hh hno h o floor hr (rank x y hxy)).2
    have hrev : col g y x = A.converse s s (col g x y) := A.colour_converse s s _ _
    obtain ⟨i,j,l,hij,hjl,hil⟩ := copy_triangle g hJ hn hh cyc ⟨x,y,rfl⟩ ⟨x,y,rfl⟩ ⟨y,x,hrev⟩
    have hli : col g l i = col g x y := by
      unfold col at *
      rw [A.colour_converse s s i.val l.val,hil]
      exact DiagramGlue.converse_twice ⟨x.val,y.val,rfl⟩
    exact (lt_irrefl (f i)) (((hf _ _ _ _ hij).mpr hfx).trans (((hf _ _ _ _ hjl).mpr hfx).trans ((hf _ _ _ _ hli).mpr hfx)))
  · obtain ⟨D⟩ := hD
    let Q := ReferenceRankPlacement.Owner h o
    let : LinearOrder Q := D.ownerOrder
    let q (a : R (A := A) g (o := o)) : Q := Quotient.mk _ (ofClass h.upper o ⟨a.val,hall base a⟩)
    have read (a b : R (A := A) g (o := o)) (he : ¬ E.r a.val b.val) :
        q a < q b ↔ D.Forward (col g a b) := by
      change (Quotient.mk _ (ofClass h.upper o ⟨a.val,hall base a⟩) <
        Quotient.mk _ (ofClass h.upper o ⟨b.val,hall base b⟩)) ↔ _
      rw [D.owner_lt]
      change (¬ E.r a.val b.val ∧ D.Forward (col g a b)) ↔ _
      simp [he]
    have eq (a b : R (A := A) g (o := o)) (he : E.r a.val b.val) : q a = q b := Quotient.sound he
    have fsign (a b : R (A := A) g (o := o)) (he : ¬ E.r a.val b.val) (hab : f a < f b) :
        D.Forward (col g x y) ↔ D.Forward (col g a b) := by
      by_contra hsign
      have hc : col g b a = A.converse s s (col g a b) := A.colour_converse s s _ _
      have hs : D.Forward (col g x y) ↔ D.Forward (col g b a) := by
        rw [hc,converse_forward D (rank a b he)]
        by_cases hx : D.Forward (col g x y) <;> by_cases hy : D.Forward (col g a b) <;> simp_all
      have hba := (same_sign_comparison g hJ hn hh f hf D (rank x y hxy) (rank b a (rev he)) hs).mp hfx
      exact lt_asymm hab hba
    have cross (z : R (A := A) g (o := o)) (hz : f y < f z) : ¬ E.r x.val z.val := by
      intro he
      have hzy : ¬ E.r z.val y.val := fun hzy => hxy (E.iseqv.trans he hzy)
      have hs : D.Forward (col g x y) ↔ D.Forward (col g z y) := by
        rw [← read x y hxy,← read z y hzy,eq x z he]
      exact lt_asymm hz ((same_sign_comparison g hJ hn hh f hf D (rank x y hxy) (rank z y hzy) hs).mp hfx)
    have compare (z : R (A := A) g (o := o)) (hz : f y < f z) : k x < k y ↔ k x < k z := by
      have he := cross z hz
      exact same_sign_comparison g hJ hn hh k hk D (rank x y hxy) (rank x z he) (fsign x z he (hfx.trans hz))
    rcases lt_or_gt_of_ne (neqk x y hxy) with he | he
    · obtain ⟨z,hz,hkz⟩ := (rect x y).1
      exact lt_asymm hkz ((compare z hz).mp he)
    · obtain ⟨z,hz,hkz⟩ := (rect x y).2
      exact lt_asymm he ((compare z hz).mpr hkz)

end Native
end NspFormalization.RootedOrderRectangles
