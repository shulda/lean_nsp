import NspFormalization.RankSigns

namespace NspFormalization.RankMenuGeometry
open CutGeometry RankTransversal RankOrdered RankSigns TopCuts Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {s : S}

/-- A new point with prescribed outgoing spokes is realized over the actual
    finite frame whenever all the corresponding triangles are realized. -/
theorem extend_spokes {I : Type v} [Finite I] [Nonempty I]
    (hn : ∀ J : S → Type v, TriangleNormal A J)
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (b : I → X s) (r : I → A.Colour s s)
    (ht : ∀ i j, Triangle A s s s (r i) (A.colour s s (b i) (b j)) (r j)) :
    ∃ x : X s, ∀ i, A.colour s s x (b i) = r i := by
  classical
  let B := StandardSortFactors.selfPalette A s
  let d : Option I → Option I → A.Colour s s := fun i j =>
    match i, j with
    | none, none => A.identity s
    | none, some j => r j
    | some i, none => A.converse s s (r i)
    | some i, some j => A.colour s s (b i) (b j)
  have real (i : I) : ∃ a c : X s, A.colour s s a c = r i := by
    obtain ⟨a,c,_,hac,_,_⟩ := ht i i
    exact ⟨a,c,hac⟩
  have conv (i j : Option I) : d j i = A.converse s s (d i j) := by
    cases i <;> cases j
    · let i : I := Classical.choice inferInstance
      have he := (A.identity_iff s (b i) (b i)).mpr rfl
      change A.identity s = A.converse s s (A.identity s)
      rw [← he, ← A.colour_converse]
    · rfl
    · rename_i i
      exact (DiagramGlue.converse_twice (real i)).symm
    · exact A.colour_converse s s _ _
  let C (i j k : Option I) := Triangle A s s s (d i j) (d j k) (d i k)
  have swap₁ (i j k : Option I) (h : C i j k) : C j i k := by
    unfold C at *; rw [conv i j]; exact h.swap12
  have swap₂ (i j k : Option I) (h : C i j k) : C i k j := by
    unfold C at *; rw [conv j k]; exact h.swap23
  have two_none (i : I) : C none none (some i) := by
    obtain ⟨a,c,hac⟩ := real i
    exact ⟨a,a,c,(A.identity_iff s a a).mpr rfl,hac,hac⟩
  have one_none (i j : I) : C none (some i) (some j) := ht i j
  have all (i j k : Option I) : C i j k := by
    cases i <;> cases j <;> cases k
    · let i : I := Classical.choice inferInstance
      exact ⟨b i,b i,b i,(A.identity_iff _ _ _).mpr rfl,(A.identity_iff _ _ _).mpr rfl,(A.identity_iff _ _ _).mpr rfl⟩
    · exact two_none _
    · rename_i i
      exact swap₂ none none (some i) (two_none i)
    · exact one_none _ _
    · rename_i i
      exact swap₁ none (some i) none (swap₂ none none (some i) (two_none i))
    · rename_i i j
      exact swap₁ none (some i) (some j) (one_none i j)
    · rename_i i j
      exact swap₂ (some i) none (some j) (swap₁ none (some i) (some j) (one_none i j))
    · exact ⟨b _,b _,b _,rfl,rfl,rfl⟩
  let J : Unit → Type v := fun _ => Option I
  let K : Unit → Type v := fun _ => I
  let lab : Labels B J := fun _ _ i j => d i j
  have hadm : Admissible B lab := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨⟩ i; cases i
      · rfl
      · exact (A.identity_iff _ _ _).mpr rfl
    · rintro ⟨⟩ ⟨⟩ i j; exact conv i j
    · rintro ⟨⟩ ⟨⟩ ⟨⟩ i j k; exact all i j k
  let : Fintype I := Fintype.ofFinite I
  have hfJ : FiniteFamily J := ⟨Finset.univ.toList.map (fun i : Option I => ⟨(),i⟩),by rintro ⟨⟨⟩,i⟩; simp⟩
  have hfK : FiniteFamily K := ⟨Finset.univ.toList.map (fun i : I => ⟨(),i⟩),by rintro ⟨⟨⟩,i⟩; simp⟩
  have agree : ∀ t u (i : K t) (j : K u), B.colour t u (b i) (b j) = lab t u (some i) (some j) := by
    rintro ⟨⟩ ⟨⟩ i j; rfl
  obtain ⟨f,hf,hfix⟩ := realize_over_frame hadm hfJ (StandardSortFactors.self_normal hn _)
    (relocates_of_homogeneous (StandardSortFactors.self_homogeneous hh)) hfK (fun _ i => some i) (fun _ => b) agree
  refine ⟨f () none,fun i => ?_⟩
  have hc := hf () () none (some i)
  change A.colour s s (f () none) (f () (some i)) = r i at hc
  rw [hfix () i] at hc
  exact hc

/-- Three prescribed new spokes can be checked using just the three
    triangles on pairs of old frame positions. -/
theorem extend_three (hn : ∀ J : S → Type v, TriangleNormal A J)
    (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    (u y z : X s) (r p q : A.Colour s s)
    (hy : Triangle A s s s r p (A.colour s s u y))
    (hz : Triangle A s s s r q (A.colour s s u z))
    (hyz : Triangle A s s s p (A.colour s s y z) q) :
    ∃ x : X s, A.colour s s u x = r ∧ A.colour s s x y = p ∧ A.colour s s x z = q := by
  let b : ULift.{v} (Fin 3) → X s := fun i => if i.down = 0 then u else if i.down = 1 then y else z
  let c : ULift.{v} (Fin 3) → A.Colour s s := fun i => if i.down = 0 then A.converse s s r else if i.down = 1 then p else q
  have diag (a : X s) (t : A.Colour s s) (hr : ∃ a b : X s, A.colour s s a b = t) :
      Triangle A s s s t (A.colour s s a a) t := by
    obtain ⟨x,y,h⟩ := hr
    exact ⟨x,y,y,h,((A.identity_iff s y y).mpr rfl).trans ((A.identity_iff s a a).mpr rfl).symm,h⟩
  have tri (i j : ULift.{v} (Fin 3)) : Triangle A s s s (c i) (A.colour s s (b i) (b j)) (c j) := by
    have cover (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    obtain ⟨i⟩ := i; obtain ⟨j⟩ := j
    have d0 : ∃ a b : X s, A.colour s s a b = A.converse s s r := by
      obtain ⟨a,b,_,h,_,_⟩ := hy
      exact ⟨b,a,(A.colour_converse _ _ _ _).trans (congrArg (A.converse s s) h)⟩
    have d1 : ∃ a b : X s, A.colour s s a b = p := by
      obtain ⟨_,b,c,_,h,_⟩ := hy; exact ⟨b,c,h⟩
    have d2 : ∃ a b : X s, A.colour s s a b = q := by
      obtain ⟨_,b,c,_,h,_⟩ := hz; exact ⟨b,c,h⟩
    rcases cover i with rfl|rfl|rfl <;> rcases cover j with rfl|rfl|rfl
    · simpa [b,c] using diag u _ d0
    · simpa [b,c] using hy.swap12
    · simpa [b,c] using hz.swap12
    · simpa [b,c,← A.colour_converse] using hy.swap12.swap23
    · simpa [b,c] using diag y _ d1
    · simpa [b,c] using hyz
    · simpa [b,c,← A.colour_converse] using hz.swap12.swap23
    · simpa [b,c,← A.colour_converse] using hyz.swap23
    · simpa [b,c] using diag z _ d2
  obtain ⟨x,hx⟩ := extend_spokes hn hh b c tri
  have hu : A.colour s s x u = A.converse s s r := by simpa [b,c] using hx ⟨0⟩
  have hr : ∃ a b : X s, A.colour s s a b = r := by
    obtain ⟨a,b,_,h,_,_⟩ := hy; exact ⟨a,b,h⟩
  refine ⟨x,?_,by simpa [b,c] using hx ⟨1⟩,by simpa [b,c] using hx ⟨2⟩⟩
  rw [A.colour_converse,hu,DiagramGlue.converse_twice hr]

/-- A mixed menu is read on a triangle with the common exterior anchor
    in the last position. -/
def Menu (p q a : A.Colour s s) : Prop := Triangle A s s s a q p

section UpperOrder
variable {T R : Setoid (X s)} {k : Adjacent (A := A) T R} {u : X s}

/-- Two states at a common exterior anchor have the same upper sign if
    their sources share the same upper owner. -/
theorem same_upper_sign (D : Data k u) {v y : X s} (huv : T.r u v)
    (huy : R.r u y) (hout : ¬ T.r u y) :
    D.Forward (A.colour s s u y) ↔ D.Forward (A.colour s s v y) := by
  let a := basePoint k.upper u
  let b := ofClass k.upper u ⟨v,k.refines _ _ huv⟩
  let c := ofClass k.upper u ⟨y,huy⟩
  have he : Quotient.mk (lowerCut k.upper u T) a = Quotient.mk (lowerCut k.upper u T) b := Quotient.sound huv
  have h₁ := D.owner_lt a c
  have h₂ := D.owner_lt b c
  change @LT.lt _ D.ownerOrder.toLT (Quotient.mk _ a) (Quotient.mk _ c) ↔ ¬ T.r u y ∧ D.Forward (A.colour s s u y) at h₁
  change @LT.lt _ D.ownerOrder.toLT (Quotient.mk _ b) (Quotient.mk _ c) ↔ ¬ T.r v y ∧ D.Forward (A.colour s s v y) at h₂
  rw [he] at h₁
  have h := h₁.symm.trans h₂
  have hout' : ¬ T.r v y := fun e => hout (T.iseqv.trans huv e)
  exact ⟨fun hp => (h.mp ⟨hout,hp⟩).2,fun hq => (h.mpr ⟨hout',hq⟩).2⟩

/-- If two rank colours have the same sign, the third edge between their
    two distinct target owners may have either sign. Swapping the two
    outgoing colours is therefore legal. -/
theorem fork_swap (D : Data k u) (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
    {p q t : A.Colour s s} (hp : RankColour T R p) (hq : RankColour T R q)
    (ht : RankColour T R t) (hs : D.Forward p ↔ D.Forward q) :
    Triangle A s s s p t q ∧ Triangle A s s s q t p := by
  classical
  by_cases he : D.Forward p ↔ D.Forward t
  · exact ⟨uniform_triangle D hh hp ht hq he hs,uniform_triangle D hh hq ht hp (hs.symm.trans he) hs.symm⟩
  · have hc : D.Forward p ↔ D.Forward (A.converse s s t) := by
      rw [converse_forward D ht]; tauto
    have twice : A.converse s s (A.converse s s t) = t := by
      obtain ⟨a,b,h,_,_⟩ := ht
      exact DiagramGlue.converse_twice ⟨a,b,h⟩
    have h₁ := (uniform_triangle D hh hq (converse_rank ht) hp (hs.symm.trans hc) hs.symm).swap23
    have h₂ := (uniform_triangle D hh hp (converse_rank ht) hq hc hs).swap23
    exact ⟨by simpa only [twice] using h₁,by simpa only [twice] using h₂⟩
end UpperOrder

section Native
variable [Finite S] [DecidableEq S] [∀ a b, Finite (A.Colour a b)] [∀ a, Countable (X a)] [Infinite (X s)]
variable (hn : ∀ J : S → Type v, TriangleNormal A J)
variable (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {E F T R : Setoid (X s)} (h : Adjacent (A := A) E F)
include hn hh hno h

/-- A state outside an upper class can be duplicated across the lower
    owners of that class by the actual repeated square. -/
theorem duplicate_state (floor : AboveFloor A s E) {u v y : X s}
    (huv : F.r u v) (hout : ¬ F.r v y) :
    ∃ w, F.r u w ∧ ¬ E.r u w ∧ A.colour s s w y = A.colour s s v y := by
  classical
  by_cases he : E.r u v
  · obtain ⟨v',hFv',hEv'⟩ := CutChain.strict_witness E F h.lower h.upper
      (BinarySections.pointAlign_of_homogeneous hh s) h.strict v
    have floorF : AboveFloor A s F := fun G hG hGtwo a b hab => h.refines _ _ (floor G hG hGtwo _ _ hab)
    obtain ⟨z,hvz,hv'z⟩ := TransversalCuts.square_contains hn hh hno h.upper floorF hout v v' hFv'
    obtain ⟨g,hg,hgy,hcol⟩ := RootedCuts.pair_align hh v z v y hvz
    refine ⟨g v',F.iseqv.trans huv ?_,?_,?_⟩
    · rw [← hg]
      exact (h.upper _ _ _ _ (hcol v v')).mpr hFv'
    · intro he'
      apply hEv'
      apply (h.lower _ _ _ _ (hcol v v')).mp
      rw [hg]
      exact E.iseqv.trans (E.iseqv.symm he) he'
    · calc
        A.colour s s (g v') y = A.colour s s (g v') (g z) := by rw [hgy]
        _ = A.colour s s v' z := hcol v' z
        _ = A.colour s s v y := hv'z
  · exact ⟨v,huv,he,rfl⟩

/-- The ordered higher-rank case of the two-sign menu lemma. -/
theorem both_signs (floor : AboveFloor A s E) (k : Adjacent (A := A) T R)
    (hFT : Refines F T) {u v y : X s} (D : Data k u)
    (huv : F.r u v) (huy : R.r u y) (hout : ¬ T.r u y) :
    ∃ a : A.Colour s s, RankColour E F a ∧
      Menu (A.colour s s u y) (A.colour s s v y) a ∧
      Menu (A.colour s s u y) (A.colour s s v y) (A.converse s s a) := by
  classical
  let p := A.colour s s u y
  let q := A.colour s s v y
  have hvout : ¬ T.r v y := fun e => hout (T.iseqv.trans (hFT _ _ huv) e)
  obtain ⟨v',hFuv',hEuv',hv'y⟩ := duplicate_state hn hh hno h floor huv (fun e => hvout (hFT _ _ e))
  let r := A.colour s s u v'
  have hr : RankColour E F r := ⟨u,v',rfl,hFuv',hEuv'⟩
  have hp : RankColour T R p := ⟨u,y,rfl,huy,hout⟩
  have hq : RankColour T R q := ⟨v,y,rfl,R.iseqv.trans (R.iseqv.symm (k.refines _ _ (hFT _ _ huv))) huy,hvout⟩
  have hs := same_upper_sign D (hFT _ _ huv) huy hout
  have floorF : AboveFloor A s F := fun G hG hGtwo a b hab => h.refines _ _ (floor G hG hGtwo _ _ hab)
  have floorT : AboveFloor A s T := fun G hG hGtwo a b hab => hFT _ _ (floorF G hG hGtwo _ _ hab)
  obtain ⟨z,huz,_,hTuz,_,hTzy⟩ := TransversalCuts.fresh_successor hn hh hno k.lower floorT ⟨u,y,hout⟩ (T.iseqv.refl u) hout
  have hRuz := (k.upper _ _ _ _ huz).mpr huy
  have ht : RankColour T R (A.colour s s y z) := ⟨y,z,rfl,R.iseqv.trans (R.iseqv.symm huy) hRuz,fun e => hTzy (T.iseqv.symm e)⟩
  obtain ⟨hpq,hqp⟩ := fork_swap D hh hp hq ht hs
  have hmix : Triangle A s s s r q p := ⟨u,v',y,rfl,hv'y,rfl⟩
  obtain ⟨a₀,h₁,h₂⟩ := TransversalCuts.square_contains hn hh hno h.upper floorF (fun e => hout (hFT _ _ e)) u v' hFuv'
  have hpp : Triangle A s s s r p p := ⟨u,v',a₀,rfl,h₂,h₁⟩
  obtain ⟨a,hau,hay,haz⟩ := extend_three hn hh u y z r p q hpp (by rw [huz]; exact hmix) hpq
  obtain ⟨b,hbu,hby,hbz⟩ := extend_three hn hh u y z r q p hmix (by rw [huz]; exact hpp) hqp
  have hFa : F.r u a := (rank_edge h hr hau).1
  have hFb : F.r u b := (rank_edge h hr hbu).1
  have hEb : ¬ E.r u b := (rank_edge h hr hbu).2
  have hEy : ¬ E.r y b := fun he => hout (T.iseqv.trans (hFT _ _ hFb) (hFT _ _ (h.refines _ _ (E.iseqv.symm he))))
  have hEz : ¬ E.r z b := fun he => hTuz (T.iseqv.trans (hFT _ _ hFb) (hFT _ _ (h.refines _ _ (E.iseqv.symm he))))
  let fr : Fin 3 → X s := fun i => if i = 0 then u else if i = 1 then y else z
  let bad : List (X s × Quotient E) := [(b,Quotient.mk E a)]
  have hbad : ∀ w ∈ bad, ∀ i, ¬ E.r (fr i) w.1 := by
    intro w hw i
    rw [List.mem_singleton.mp hw]
    have hc : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hc with rfl|rfl|rfl <;> simp [fr,hEb,hEy,hEz]
  obtain ⟨g,hg,havoid⟩ := SelfOwnerFreshness.avoid_owners hn hh hno E h.lower floor ⟨u,v',hEuv'⟩ fr bad hbad
  let b' := g.forward s b
  have gu : g.forward s u = u := by simpa [fr] using hg 0
  have gy : g.forward s y = y := by simpa [fr] using hg 1
  have gz : g.forward s z = z := by simpa [fr] using hg 2
  have hbu' : A.colour s s u b' = r := by
    have he := g.preserves s s u b; rw [gu] at he; exact he.trans hbu
  have hby' : A.colour s s b' y = q := by
    have he := g.preserves s s b y; rw [gy] at he; exact he.trans hby
  have hbz' : A.colour s s b' z = p := by
    have he := g.preserves s s b z; rw [gz] at he; exact he.trans hbz
  have hEab : ¬ E.r a b' := fun he => havoid (b,Quotient.mk E a) (by simp [bad]) (Quotient.sound (E.iseqv.symm he))
  have hFab : F.r a b' := F.iseqv.trans (F.iseqv.symm hFa) (rank_edge h hr hbu').1
  refine ⟨A.colour s s a b',⟨a,b',rfl,hFab,hEab⟩,⟨a,b',y,rfl,hby',hay⟩,?_⟩
  exact ⟨b',a,z,A.colour_converse _ _ _ _,haz,hbz'⟩
/-- A repeated exterior state admits every fine colour in the lower rank. -/
theorem repeated_full (floor : AboveFloor A s E) {u y : X s}
    (hout : ¬ F.r u y) {r : A.Colour s s} (hr : RankColour E F r) :
    Menu (A.colour s s u y) (A.colour s s u y) r := by
  have floorF : AboveFloor A s F := fun G hG hGtwo a b hab => h.refines _ _ (floor G hG hGtwo _ _ hab)
  obtain ⟨a,b,hab,hF,_⟩ := hr
  obtain ⟨z,haz,hbz⟩ := TransversalCuts.square_contains hn hh hno h.upper floorF hout a b hF
  exact ⟨a,b,z,hab,hbz,haz⟩

/-- The higher ordered rank needs only a single realized acyclic colour.
    On an ordered lower rank the two admitted colours have opposite signs. -/
theorem ordered_menu_signs (floor : AboveFloor A s E) (k : Adjacent (A := A) T R)
    (hFT : Refines F T) {u v y : X s} (Dlow : Data h u)
    {t : A.Colour s s} (ht : RankColour T R t)
    (hacyc : ¬ TransversalRecurrence.Returns (fun a b : X s => A.colour s s a b = t))
    (huv : F.r u v) (huy : R.r u y) (hout : ¬ T.r u y) :
    ∃ a b : A.Colour s s, RankColour E F a ∧ RankColour E F b ∧ Dlow.Forward a ∧ ¬ Dlow.Forward b ∧
      Menu (A.colour s s u y) (A.colour s s v y) a ∧ Menu (A.colour s s u y) (A.colour s s v y) b := by
  classical
  have floorT : AboveFloor A s T := fun G hG hGtwo a b hab => hFT _ _ (h.refines _ _ (floor G hG hGtwo _ _ hab))
  obtain ⟨D⟩ := ordered_rank hn hh hno k u floorT t ht hacyc
  obtain ⟨a,ha,hm,hm'⟩ := both_signs hn hh hno h floor k hFT D huv huy hout
  by_cases hf : Dlow.Forward a
  · exact ⟨a,A.converse s s a,ha,converse_rank ha,hf,fun hc => (converse_forward Dlow ha).mp hc hf,hm,hm'⟩
  · exact ⟨A.converse s s a,a,converse_rank ha,ha,(converse_forward Dlow ha).mpr hf,hf,hm',hm⟩

end Native

end NspFormalization.RankMenuGeometry
