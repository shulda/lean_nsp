import NspFormalization.RankFold
import NspFormalization.RankTransversal
import NspFormalization.PrimitiveAcyclicOrder

namespace NspFormalization.RankOrderReadout
open CutGeometry AgeExtensionSchedule TransversalAge RankFold OrderedRootActions
open PrimitiveAcyclicOrder Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {s : S}
variable {E : Setoid (X s)} {M : Model.{0,v,0} (language A s)}

abbrev self (M : Model.{0,v,0} (language A s)) := StandardSortFactors.selfPalette M.palette ()

section Readout
variable [LinearOrder (M.Point ())]

/-- Read the sign of a fine colour on the exact transversal, only on
    pairs crossing the separating cut. -/
def Read (E : Setoid (X s)) (M : Model.{0,v,0} (language A s))
    [LinearOrder (M.Point ())] (a b : X s) : Prop :=
  ¬ E.r a b ∧ Forward (A := self M) (A.colour s s a b)

omit [LinearOrder (M.Point ())] in
/-- Real pairs with distinct owners occur in the exact transversal. -/
theorem pair_realized (hAge : ExactAge E M) {a b : X s} (hab : ¬ E.r a b) :
    ∃ x y : M.Point (), A.colour s s a b = M.colour () () x y := by
  classical
  let F : Finset (X s) := {a,b}
  have hs : ∀ x ∈ F, ∀ y ∈ F, E.r x y → x = y := by
    intro x hx y hy he
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · rfl
    · exact (hab he).elim
    · exact (hab (E.iseqv.symm he)).elim
    · rfl
  let U : Index E := ⟨F,hs⟩
  obtain ⟨k⟩ := (hAge (model A s U) (model_finite U)).mpr
    ⟨toAmbient U,fun x y he => Subtype.ext (hs x.val x.property y.val y.property he)⟩
  let x : (model A s U).Point () := ⟨a,by simp [F,U]⟩
  let y : (model A s U).Point () := ⟨b,by simp [F,U]⟩
  exact ⟨k.map () x,k.map () y,(k.preserves () () x y).symm⟩

theorem read_iff (ho : OrderReads M.palette ()) {a b : X s} {x y : M.Point ()} (hab : ¬ E.r a b)
    (hc : A.colour s s a b = M.colour () () x y) : Read E M a b ↔ x < y := by
  constructor
  · rintro ⟨_,u,v,huv,hu⟩
    exact (ho _ _ _ _ (hc.symm.trans hu.symm)).mpr huv
  · intro h
    exact ⟨hab,x,y,h,hc.symm⟩

theorem reads (hE : ColourInvariant (A.colour s s) E) : Reads (A.colour s s) (Read E M) := by
  intro a b c d h
  exact and_congr (not_congr (hE _ _ _ _ h)) (by rw [h])

omit [LinearOrder (M.Point ())] in
private theorem converse_pair {a b : X s} {x y : M.Point ()}
    (hc : A.colour s s a b = M.colour () () x y) :
    A.colour s s b a = M.colour () () y x := by
  rw [A.colour_converse,M.converse,hc]
  rfl

theorem orientation (ho : OrderReads M.palette ()) (hAge : ExactAge E M) : Orientation E (Read E M) := by
  refine ⟨fun _ _ h => h.1,?_,?_,?_⟩
  · intro a b hab hba
    obtain ⟨x,y,hc⟩ := pair_realized hAge hab.1
    exact lt_asymm ((read_iff ho hab.1 hc).mp hab) ((read_iff ho hba.1 (converse_pair hc)).mp hba)
  · intro a b hab
    obtain ⟨x,y,hc⟩ := pair_realized hAge hab
    have hne : x ≠ y := by
      intro he
      exact hab (((A.identity_iff _ _ _).mp (hc.trans ((M.identity_iff _ _ _).mpr he))) ▸ E.iseqv.refl a)
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl ((read_iff ho hab hc).mpr h)
    · exact Or.inr ((read_iff ho (fun he => hab (E.iseqv.symm he)) (converse_pair hc)).mpr h)
  · intro a b c hab hbc hac
    obtain ⟨x,y,z,hx,hy,hz⟩ := TransversalCuts.real_triangle hAge hab.1 hbc.1 hac
    exact (read_iff ho hac hz).mpr (((read_iff ho hab.1 hx).mp hab).trans ((read_iff ho hbc.1 hy).mp hbc))

omit [LinearOrder (M.Point ())] in
/-- Lift a separated triangle, retaining all three inequalities of owners. -/
theorem lift_three (hAge : ExactAge E M) {x y z : M.Point ()}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    ∃ a b c : X s, A.colour s s a b = M.colour () () x y ∧
      A.colour s s b c = M.colour () () y z ∧ A.colour s s a c = M.colour () () x z ∧
      ¬ E.r a b ∧ ¬ E.r b c ∧ ¬ E.r a c := by
  classical
  let F : Finset (M.Point ()) := {x,y,z}
  obtain ⟨k,hk,hsep⟩ := lift_finite hAge F
  let a : {x : M.Point () // x ∈ F} := ⟨x,by simp [F]⟩
  let b : {x : M.Point () // x ∈ F} := ⟨y,by simp [F]⟩
  let c : {x : M.Point () // x ∈ F} := ⟨z,by simp [F]⟩
  exact ⟨k a,k b,k c,hk a b,hk b c,hk a c,
    fun he => hxy (congrArg Subtype.val (hsep a b he)),
    fun he => hyz (congrArg Subtype.val (hsep b c he)),
    fun he => hxz (congrArg Subtype.val (hsep a c he))⟩

/-- All forward triangles lift to the real fine class, separated by the cut. -/
theorem free_triangle (ho : OrderReads M.palette ()) (hAge : ExactAge E M) (hf : Free (self M))
    (p q d : A.Colour s s) (hp : Forward (A := self M) p)
    (hq : Forward (A := self M) q) (hd : Forward (A := self M) d) :
    ∃ a b c : X s, A.colour s s a b = p ∧ A.colour s s b c = q ∧ A.colour s s a c = d ∧
      Read E M a b ∧ Read E M b c ∧ Read E M a c := by
  obtain ⟨x,y,z,hx,hy,hz⟩ := hf p q d hp hq hd
  have hxy : x < y := forward_reads (A := self M) ho hp hx
  have hyz : y < z := forward_reads (A := self M) ho hq hy
  obtain ⟨a,b,c,ha,hb,hc,hab,hbc,hac⟩ := lift_three hAge (ne_of_lt hxy) (ne_of_lt hyz) (ne_of_lt (hxy.trans hyz))
  have hp' := ha.trans hx
  have hq' := hb.trans hy
  have hd' := hc.trans hz
  exact ⟨a,b,c,hp',hq',hd',⟨hab,by rw [hp']; exact hp⟩,⟨hbc,by rw [hq']; exact hq⟩,⟨hac,by rw [hd']; exact hd⟩⟩

/-- Prescribe the other two forward colours while fixing the outside edge. -/
theorem between (ho : OrderReads M.palette ()) (hAge : ExactAge E M) (hf : Free (self M))
    (hE : ColourInvariant (A.colour s s) E) (ha : PairAlign (A.colour s s))
    {x y : X s} (hxy : Read E M x y) (p q : A.Colour s s)
    (hp : Forward (A := self M) p) (hq : Forward (A := self M) q) :
    ∃ z, Read E M x z ∧ Read E M z y ∧ A.colour s s x z = p ∧ A.colour s s z y = q := by
  obtain ⟨a,b,c,hab,hbc,hac,hr,hr',_⟩ := free_triangle ho hAge hf p q (A.colour s s x y) hp hq hxy.2
  obtain ⟨g,gx,gy,hg⟩ := ha a c x y hac
  have hx : A.colour s s x (g b) = A.colour s s a b := by rw [← gx,hg]
  have hy : A.colour s s (g b) y = A.colour s s b c := by rw [← gy,hg]
  exact ⟨g b,(reads hE _ _ _ _ hx).mpr hr,(reads hE _ _ _ _ hy).mpr hr',hx.trans hab,hy.trans hbc⟩

/-- Either endpoint of any oriented edge can be extended outwards. -/
theorem outside (ho : OrderReads M.palette ()) (hAge : ExactAge E M) (hf : Free (self M))
    (hE : ColourInvariant (A.colour s s) E) (ha : PairAlign (A.colour s s))
    {x y : X s} (hxy : Read E M x y) :
    (∃ z, Read E M z x) ∧ (∃ z, Read E M y z) := by
  let p := A.colour s s x y
  obtain ⟨a,b,c,hab,hbc,_,hr,hr',_⟩ := free_triangle ho hAge hf p p p hxy.2 hxy.2 hxy.2
  obtain ⟨g,gx,_,hg⟩ := ha b c x y hbc
  obtain ⟨f,_,fy,hf'⟩ := ha a b x y hab
  have h1 : A.colour s s (g a) x = A.colour s s a b := by rw [← gx,hg]
  have h2 : A.colour s s y (f c) = A.colour s s b c := by rw [← fy,hf']
  exact ⟨⟨g a,(reads hE _ _ _ _ h1).mpr hr⟩,⟨f c,(reads hE _ _ _ _ h2).mpr hr'⟩⟩

/-- The order on the actual owner quotient is dense and has no endpoints. -/
theorem quotient_order (ho : OrderReads M.palette ()) (hAge : ExactAge E M) (hf : Free (self M))
    (hE : ColourInvariant (A.colour s s) E) (ha : PairAlign (A.colour s s))
    (proper : TopCuts.Proper E) (hc : Coherent E (Read E M)) :
    ∃ O : LinearOrder (Quotient E),
      (∀ a b : X s, @LT.lt _ O.toLT (Quotient.mk E a) (Quotient.mk E b) ↔ Read E M a b) ∧
      @DenselyOrdered _ O.toLT ∧ @NoMinOrder _ O.toLT ∧ @NoMaxOrder _ O.toLT := by
  let R := before E (Read E M) hc
  have hor := orientation ho hAge
  let O := strictOrder R ⟨before_irrefl hor hc,fun {_ _ _} => before_trans hor hc _ _ _⟩ (before_total hor hc)
  let : LinearOrder (Quotient E) := O
  have hread (a b : X s) : Quotient.mk E a < Quotient.mk E b ↔ Read E M a b := Iff.rfl
  have hd : ∀ a b, Read E M a b → ∃ z, Read E M a z ∧ Read E M z b := by
    intro a b h
    obtain ⟨z,h1,h2,_,_⟩ := between ho hAge hf hE ha h _ _ h.2 h.2
    exact ⟨z,h1,h2⟩
  have ends (a : X s) : (∃ b, Read E M b a) ∧ (∃ b, Read E M a b) := by
    obtain ⟨x,y,hxy⟩ := proper
    have hex : ∃ b, ¬ E.r a b := by
      by_cases h : E.r a x
      · exact ⟨y,fun he => hxy (E.iseqv.trans (E.iseqv.symm h) he)⟩
      · exact ⟨x,h⟩
    obtain ⟨b,hab⟩ := hex
    rcases hor.total a b hab with h|h
    · exact ⟨(outside ho hAge hf hE ha h).1,⟨b,h⟩⟩
    · exact ⟨⟨b,h⟩,(outside ho hAge hf hE ha h).2⟩
  refine ⟨O,hread,⟨?_⟩,⟨?_⟩,⟨?_⟩⟩
  · exact before_dense hc hd
  · intro a
    induction a using Quotient.inductionOn with
    | _ a => obtain ⟨b,hb⟩ := (ends a).1; exact ⟨Quotient.mk E b,(hread b a).mpr hb⟩
  · intro a
    induction a using Quotient.inductionOn with
    | _ a => obtain ⟨b,hb⟩ := (ends a).2; exact ⟨Quotient.mk E b,(hread a b).mpr hb⟩

/-- A realized nonidentity colour in a colour-read order has no return. -/
theorem no_returns (ho : OrderReads M.palette ()) (p : A.Colour s s)
    (hr : ∃ a b : M.Point (), M.colour () () a b = p) (hne : p ≠ A.identity s) :
    ¬ TransversalRecurrence.Returns (fun a b : M.Point () => M.colour () () a b = p) := by
  obtain ⟨a,b,hab⟩ := hr
  have hne' : a ≠ b := fun he => hne (hab.symm.trans ((M.identity_iff _ _ _).mpr he))
  rintro ⟨x,n,hn,w⟩
  have hw : PrimitiveForks.closure (A := self M) p x x := ⟨n,hn,w⟩
  rcases lt_or_gt_of_ne hne' with h|h
  · have hs : PrimitiveForks.Strict (fun u v : M.Point () => u < v) := ⟨lt_irrefl,fun {_ _ _} => lt_trans⟩
    have he (u v : M.Point ()) (hc : M.colour () () u v = p) : u < v :=
      (ho _ _ _ _ (hc.trans hab.symm)).mpr h
    exact lt_irrefl x (PrimitiveForks.closure_le hs he x x hw)
  · have hs : PrimitiveForks.Strict (fun u v : M.Point () => v < u) :=
      ⟨lt_irrefl,fun {_ _ _} h₁ h₂ => h₂.trans h₁⟩
    have he (u v : M.Point ()) (hc : M.colour () () u v = p) : v < u :=
      by
        have hu : u ≠ v := fun he => hne (hc.symm.trans ((M.identity_iff _ _ _).mpr he))
        rcases lt_or_gt_of_ne hu with ht|ht
        · exact (lt_asymm h ((ho _ _ _ _ (hc.trans hab.symm)).mp ht)).elim
        · exact ht
    exact lt_irrefl x (PrimitiveForks.closure_le hs he x x hw)

section Native
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)] [Infinite (X s)]

/-- The actual native hypotheses discharge coherence, without assuming
    an injection on the simultaneous multisorted quotient. -/
theorem native_quotient_order (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hE : ColourInvariant (A.colour s s) E) (floor : TopCuts.AboveFloor A s E)
    (proper : TopCuts.Proper E) (ho : OrderReads M.palette ()) (hAge : ExactAge E M) (hf : Free (self M)) :
    ∃ O : LinearOrder (Quotient E),
      (∀ a b : X s, @LT.lt _ O.toLT (Quotient.mk E a) (Quotient.mk E b) ↔ Read E M a b) ∧
      @DenselyOrdered _ O.toLT ∧ @NoMinOrder _ O.toLT ∧ @NoMaxOrder _ O.toLT := by
  have hc := RankFold.native_coherent hn hh hno hE floor (orientation ho hAge) (reads (M := M) hE)
  have ha := ModuleFreeInjection.pair_align (StandardSortFactors.self_homogeneous (s := s) hh)
  exact quotient_order ho hAge hf hE ha proper hc

end Native
end Readout
end NspFormalization.RankOrderReadout
