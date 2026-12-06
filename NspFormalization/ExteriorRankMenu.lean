import NspFormalization.RankRecurrent

namespace NspFormalization.ExteriorRankMenu
open CutGeometry RankTransversal RankOrdered RankMenuGeometry TopCuts Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {s : S}

section Cuts
variable [Finite (A.Colour s s)]
variable (chain : ∀ F G : Setoid (X s), ColourInvariant (A.colour s s) F →
  ColourInvariant (A.colour s s) G → Refines F G ∨ Refines G F)
include chain

/-- The first cut containing an actual pair and the last one not containing
    it give a genuine adjacent rank, above any prescribed cut excluding it. -/
theorem adjacent_of_pair {F : Setoid (X s)} (hF : ColourInvariant (A.colour s s) F)
    {x y : X s} (hout : ¬ F.r x y) :
    ∃ T R : Setoid (X s), Adjacent (A := A) T R ∧ Refines F T ∧ R.r x y ∧ ¬ T.r x y := by
  classical
  let I := {G : Setoid (X s) // ColourInvariant (A.colour s s) G}
  let : Finite I := CutChain.finite_cuts (A.colour s s)
  let : Fintype I := Fintype.ofFinite I
  let U : I := ⟨⟨fun _ _ => True,⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩⟩,
    fun _ _ _ _ _ => Iff.rfl⟩
  let B : I := ⟨F,hF⟩
  have chooseUpper (l : List I) : ∃ R : I, R.val.r x y ∧
      ∀ G ∈ l, G.val.r x y → Refines R.val G.val := by
    induction l with
    | nil => exact ⟨U,trivial,by simp⟩
    | cons G gs ih =>
      obtain ⟨R,hR,hm⟩ := ih
      by_cases hg : G.val.r x y
      · rcases chain R.val G.val R.property G.property with h | h
        · refine ⟨R,hR,fun K hk hp => ?_⟩
          rcases List.mem_cons.mp hk with rfl | hk
          · exact h
          · exact hm K hk hp
        · refine ⟨G,hg,fun K hk hp => ?_⟩
          rcases List.mem_cons.mp hk with rfl | hk
          · exact fun _ _ e => e
          · exact fun a b e => hm K hk hp a b (h a b e)
      · refine ⟨R,hR,fun K hk hp => ?_⟩
        rcases List.mem_cons.mp hk with rfl | hk
        · exact (hg hp).elim
        · exact hm K hk hp
  have chooseLower (l : List I) : ∃ T : I, ¬ T.val.r x y ∧
      ∀ G ∈ l, ¬ G.val.r x y → Refines G.val T.val := by
    induction l with
    | nil => exact ⟨B,hout,by simp⟩
    | cons G gs ih =>
      obtain ⟨T,hT,hm⟩ := ih
      by_cases hg : G.val.r x y
      · refine ⟨T,hT,fun K hk hp => ?_⟩
        rcases List.mem_cons.mp hk with rfl | hk
        · exact (hp hg).elim
        · exact hm K hk hp
      · rcases chain G.val T.val G.property T.property with h | h
        · refine ⟨T,hT,fun K hk hp => ?_⟩
          rcases List.mem_cons.mp hk with rfl | hk
          · exact h
          · exact hm K hk hp
        · refine ⟨G,hg,fun K hk hp => ?_⟩
          rcases List.mem_cons.mp hk with rfl | hk
          · exact fun _ _ e => e
          · exact fun a b e => h a b (hm K hk hp a b e)
  obtain ⟨R,hR,hmR⟩ := chooseUpper (Finset.univ.toList)
  obtain ⟨T,hT,hmT⟩ := chooseLower (Finset.univ.toList)
  have hTR : Refines T.val R.val := (chain T.val R.val T.property R.property).resolve_right (fun k => hT (k x y hR))
  refine ⟨T.val,R.val,⟨T.property,R.property,hTR,fun k => hT (k x y hR),?_⟩,
    hmT B (by simp) hout,hR,hT⟩
  intro G hG _ hstrict
  have hnot : ¬ G.r x y := fun he => hstrict (hmR ⟨G,hG⟩ (by simp) he)
  exact hmT ⟨G,hG⟩ (by simp) hnot

end Cuts

section Native
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)] [Infinite (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {E F : Setoid (X s)} (h : Adjacent (A := A) E F)
variable (floor : AboveFloor A s E)
include hn hh hno floor

/-- Every mixed menu to a reference-sort anchor outside the actual parent
    contains the whole ordered rank, without choosing the anchor rank. -/
theorem exterior_full {u w y : X s} (D : Data h u) (huw : F.r u w) (hout : ¬ F.r u y)
    {r : A.Colour s s} (hr : RankColour E F r) :
    Menu (A.colour s s u y) (A.colour s s w y) r := by
  obtain ⟨T,R,k,hFT,hR,hT⟩ := adjacent_of_pair
    (fun G H hG hH => StandardNonhard.comparable hno hh G H hG hH) h.upper hout
  exact RankRecurrent.full_menu hn hh hno h k hFT floor D huw hR hT hr

/-- The ordered certificate may name another real representative of the
    parent: transport the actual triangle result along a real automorphism. -/
theorem exterior_full_class {o u w y : X s} (D : Data h o) (hu : F.r o u) (hw : F.r o w)
    (hout : ¬ F.r o y) {r : A.Colour s s} (hr : RankColour E F r) :
    Menu (A.colour s s u y) (A.colour s s w y) r := by
  obtain ⟨g,hg,hcol⟩ := BinarySections.pointAlign_of_homogeneous hh s u o
  have hgw : F.r o (g w) := by
    rw [← hg]
    exact (h.upper _ _ _ _ (hcol u w)).mpr (F.iseqv.trans (F.iseqv.symm hu) hw)
  have hgy : ¬ F.r o (g y) := by
    rw [← hg]
    exact fun he => hout (F.iseqv.trans hu ((h.upper _ _ _ _ (hcol u y)).mp he))
  have hm := exterior_full hn hh hno h floor D hgw hgy hr
  rw [← hg,hcol u y,hcol w y] at hm
  exact hm

end Native
end NspFormalization.ExteriorRankMenu
