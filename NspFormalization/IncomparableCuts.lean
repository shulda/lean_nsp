import NspFormalization.BinarySections
import NspFormalization.LargeSections
import NspFormalization.BooleanTerms

namespace NspFormalization.IncomparableCuts
open OrderPlacement (RefSlot unaryAssignment entry entry_unary refSlot_finite)
open CutGeometry
open BooleanCode (Copies NotAllEqual component copies_finite)
open CoordinateCharts.Coordinate (HasNAEObstruction)
open LargeSections (HasColouringObstruction)
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X} {s : S}

/-- The nonempty anchored two-class domain, only one of whose classes
    must contain at least two points. -/
structure TwoClasses (A : Palette S X) (s : S) where
  anchor : X s
  domainList : A.Colour s s → Prop
  sameList : A.Colour s s → Prop
  bit : X s → Bool
  onto : ∀ b : Bool, ∃ x, domainList (A.colour s s anchor x) ∧ bit x = b
  same_iff : ∀ x y, domainList (A.colour s s anchor x) → domainList (A.colour s s anchor y) →
    (sameList (A.colour s s x y) ↔ bit x = bit y)
  other_true : ∀ x, domainList (A.colour s s anchor x) → bit x = true →
    ∃ y, domainList (A.colour s s anchor y) ∧ bit y = true ∧ x ≠ y

/-- Five of the six NAE tuples suffice. -/
def Safe (x y z : Bool) : Prop := BooleanTerms.NAE x y z ∧ ¬ (x = false ∧ y = true ∧ z = false)

theorem safe_bridge (x y z : Bool) : BooleanTerms.NAE x y z →
    ∃ t : Bool, Safe x y t ∧ Safe (!z) (!y) t := by
  unfold Safe BooleanTerms.NAE
  cases x <;> cases y <;> cases z <;> decide

theorem bridge_sound (x y z t : Bool) : BooleanTerms.NAE x y t →
    BooleanTerms.NAE (!z) (!y) t → BooleanTerms.NAE x y z := by
  unfold BooleanTerms.NAE
  cases x <;> cases y <;> cases z <;> cases t <;> decide

namespace TwoClasses
variable (D : TwoClasses A s)

def Domain (x : X s) : Prop := D.domainList (A.colour s s D.anchor x)

def code : BooleanCode X (RefSlot.{u,v} s) where
  domain t := D.Domain (entry t)
  bit t := D.bit (entry t)
  onto b := by
    obtain ⟨x,hx,hb⟩ := D.onto b
    exact ⟨unaryAssignment x,hx,hb⟩

def eqOrCross (c : A.Colour s s) : Prop := c = A.identity s ∨ ¬ D.sameList c

theorem eqOrCross_iff {x y : X s} (hx : D.Domain x) (hy : D.Domain y) :
    D.eqOrCross (A.colour s s x y) ↔ x = y ∨ D.bit x ≠ D.bit y := by
  rw [eqOrCross,A.identity_iff,D.same_iff x y hx hy]

def Witness (x y z a b c : X s) : Prop :=
  D.Domain a ∧ D.Domain b ∧ D.Domain c ∧
  D.bit x = D.bit a ∧ D.bit y = D.bit b ∧ D.bit z = D.bit c ∧
  (a = b ∨ D.bit a ≠ D.bit b) ∧ (b = c ∨ D.bit b ≠ D.bit c) ∧ c ≠ a

theorem witness_sound {x y z a b c : X s} (h : D.Witness x y z a b c) :
    BooleanTerms.NAE (D.bit x) (D.bit y) (D.bit z) := by
  rcases h with ⟨_,_,_,ha,hb,hc,h01,h12,hne⟩
  by_contra hn
  have hxy : D.bit x = D.bit y := by by_contra h; exact hn (Or.inl h)
  have hyz : D.bit y = D.bit z := by by_contra h; exact hn (Or.inr h)
  have hab := h01.resolve_right (not_not_intro (ha.symm.trans (hxy.trans hb)))
  have hbc := h12.resolve_right (not_not_intro (hb.symm.trans (hyz.trans hc)))
  exact hne (hab.trans hbc).symm

theorem witness_safe {x y z : X s} (hx : D.Domain x) (hy : D.Domain y) (hz : D.Domain z)
    (h : Safe (D.bit x) (D.bit y) (D.bit z)) : ∃ a b c, D.Witness x y z a b c := by
  by_cases hxy : D.bit x = D.bit y
  · have hyz := h.1.resolve_left (not_not_intro hxy)
    refine ⟨x,x,z,hx,hx,hz,rfl,hxy.symm,rfl,Or.inl rfl,Or.inr (hxy.trans_ne hyz),?_⟩
    exact fun he => hyz (hxy.symm.trans (congrArg D.bit he).symm)
  · by_cases hyz : D.bit y = D.bit z
    · refine ⟨x,y,y,hx,hy,hy,rfl,rfl,hyz.symm,Or.inr hxy,Or.inl rfl,?_⟩
      exact fun he => hxy (congrArg D.bit he).symm
    · have hxt : D.bit x = true := by
        cases h0 : D.bit x <;> cases h1 : D.bit y <;> cases h2 : D.bit z <;> simp_all [Safe]
      have hzt : D.bit z = true := by
        cases h0 : D.bit x <;> cases h1 : D.bit y <;> cases h2 : D.bit z <;> simp_all
      obtain ⟨c,hc,hct,hne⟩ := D.other_true x hx hxt
      exact ⟨x,y,c,hx,hy,hc,rfl,rfl,hzt.trans hct.symm,Or.inr hxy,
        Or.inr (fun he => hyz (he.trans (hct.trans hzt.symm))),Ne.symm hne⟩

/-- A fixed finite list network joins two weak witnesses by opposite
    class constraints. Slots 0,1,2 are the terminals. -/
def Config (p : Fin 12 → X s) : Prop :=
  (∀ i, D.Domain (p i)) ∧ D.bit (p 1) ≠ D.bit (p 3) ∧ D.bit (p 2) ≠ D.bit (p 4) ∧
  D.Witness (p 0) (p 1) (p 5) (p 6) (p 7) (p 8) ∧
  D.Witness (p 4) (p 3) (p 5) (p 9) (p 10) (p 11)

theorem config_sound {p : Fin 12 → X s} (h : D.Config p) :
    BooleanTerms.NAE (D.bit (p 0)) (D.bit (p 1)) (D.bit (p 2)) := by
  have h3 : D.bit (p 3) = !(D.bit (p 1)) := by
    have hn := h.2.1; cases h1 : D.bit (p 1) <;> cases h3 : D.bit (p 3) <;> simp_all
  have h4 : D.bit (p 4) = !(D.bit (p 2)) := by
    have hn := h.2.2.1; cases h2 : D.bit (p 2) <;> cases h4 : D.bit (p 4) <;> simp_all
  have h2 := D.witness_sound h.2.2.2.2
  rw [h3,h4] at h2
  exact bridge_sound _ _ _ _ (D.witness_sound h.2.2.2.1) h2

theorem config_complete (x y z : X s) (hx : D.Domain x) (hy : D.Domain y) (hz : D.Domain z)
    (h : BooleanTerms.NAE (D.bit x) (D.bit y) (D.bit z)) :
    ∃ p : Fin 12 → X s, p 0 = x ∧ p 1 = y ∧ p 2 = z ∧ D.Config p := by
  obtain ⟨t,ht,ht'⟩ := safe_bridge _ _ _ h
  obtain ⟨u,hu,hub⟩ := D.onto (!(D.bit y))
  obtain ⟨v,hv,hvb⟩ := D.onto (!(D.bit z))
  obtain ⟨w,hw,hwb⟩ := D.onto t
  obtain ⟨a,b,c,habc⟩ := D.witness_safe hx hy hw (by rwa [hwb])
  obtain ⟨d,e,f,hdef⟩ := D.witness_safe hv hu hw (by rwa [hvb,hub,hwb])
  let p : Fin 12 → X s := fun i =>
    if i = 0 then x else if i = 1 then y else if i = 2 then z else if i = 3 then u else
    if i = 4 then v else if i = 5 then w else if i = 6 then a else if i = 7 then b else
    if i = 8 then c else if i = 9 then d else if i = 10 then e else f
  refine ⟨p,rfl,rfl,rfl,?_,?_,?_,habc,hdef⟩
  · intro i
    rcases habc with ⟨ha,hb,hc,_,_,_,_,_,_⟩
    rcases hdef with ⟨hd,he,hf,_,_,_,_,_,_⟩
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · change D.bit y ≠ D.bit u
    rw [hub]; cases D.bit y <;> decide
  · change D.bit z ≠ D.bit v
    rw [hvb]; cases D.bit z <;> decide

abbrev Var (s : S) := FrameAnd (RefSlot.{u,v} s) (Copies (RefSlot.{u,v} s) 12)
abbrev root (s : S) : Var.{u,v} s s := .inl ⟨⟨rfl⟩⟩
abbrev slot (s : S) (i : Fin 12) : Var.{u,v} s s := .inr (i,⟨⟨rfl⟩⟩)

def edge (x y : Var.{u,v} s s) (allowed : A.Colour s s → Prop) : BinaryConstraint A (Var s) :=
  ⟨s,s,x,y,allowed⟩

def constraints : List (BinaryConstraint A (Var.{u,v} s)) :=
  (List.finRange 12).map (fun i => edge (root s) (slot s i) D.domainList) ++
  [edge (slot s 1) (slot s 3) (fun c => ¬ D.sameList c),
   edge (slot s 2) (slot s 4) (fun c => ¬ D.sameList c),
   edge (slot s 0) (slot s 6) D.sameList,edge (slot s 1) (slot s 7) D.sameList,edge (slot s 5) (slot s 8) D.sameList,
   edge (slot s 6) (slot s 7) D.eqOrCross,edge (slot s 7) (slot s 8) D.eqOrCross,edge (slot s 8) (slot s 6) (fun c => c ≠ A.identity s),
   edge (slot s 4) (slot s 9) D.sameList,edge (slot s 3) (slot s 10) D.sameList,edge (slot s 5) (slot s 11) D.sameList,
   edge (slot s 9) (slot s 10) D.eqOrCross,edge (slot s 10) (slot s 11) D.eqOrCross,edge (slot s 11) (slot s 9) (fun c => c ≠ A.identity s)]

theorem constraints_iff (f : Assignment (Var.{u,v} s) X) (ho : f s (root s) = D.anchor) :
    (∀ c ∈ D.constraints, c.Holds f) ↔ D.Config (fun i => f s (slot s i)) := by
  let p : Fin 12 → X s := fun i => f s (slot s i)
  simp only [constraints,List.forall_mem_append,List.forall_mem_map,List.mem_finRange,
    List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,edge,BinaryConstraint.Holds,ho]
  change ((∀ i, D.Domain (p i)) ∧ _) ↔ D.Config p
  constructor
  · rintro ⟨hd,h13,h24,h06,h17,h58,h67,h78,h86,h49,h310,h511,h910,h1011,h119,_⟩
    exact ⟨hd,fun h => h13 ((D.same_iff _ _ (hd 1) (hd 3)).mpr h),
      fun h => h24 ((D.same_iff _ _ (hd 2) (hd 4)).mpr h),
      ⟨hd 6,hd 7,hd 8,(D.same_iff _ _ (hd 0) (hd 6)).mp h06,(D.same_iff _ _ (hd 1) (hd 7)).mp h17,
       (D.same_iff _ _ (hd 5) (hd 8)).mp h58,(D.eqOrCross_iff (hd 6) (hd 7)).mp h67,
       (D.eqOrCross_iff (hd 7) (hd 8)).mp h78,fun h => h86 ((A.identity_iff _ _ _).mpr h)⟩,
      ⟨hd 9,hd 10,hd 11,(D.same_iff _ _ (hd 4) (hd 9)).mp h49,(D.same_iff _ _ (hd 3) (hd 10)).mp h310,
       (D.same_iff _ _ (hd 5) (hd 11)).mp h511,(D.eqOrCross_iff (hd 9) (hd 10)).mp h910,
       (D.eqOrCross_iff (hd 10) (hd 11)).mp h1011,fun h => h119 ((A.identity_iff _ _ _).mpr h)⟩⟩
  · rintro ⟨hd,h13,h24,⟨_,_,_,h06,h17,h58,h67,h78,h86⟩,⟨_,_,_,h49,h310,h511,h910,h1011,h119⟩⟩
    exact ⟨hd,fun h => h13 ((D.same_iff _ _ (hd 1) (hd 3)).mp h),
      fun h => h24 ((D.same_iff _ _ (hd 2) (hd 4)).mp h),
      (D.same_iff _ _ (hd 0) (hd 6)).mpr h06,(D.same_iff _ _ (hd 1) (hd 7)).mpr h17,
      (D.same_iff _ _ (hd 5) (hd 8)).mpr h58,(D.eqOrCross_iff (hd 6) (hd 7)).mpr h67,
      (D.eqOrCross_iff (hd 7) (hd 8)).mpr h78,fun h => h86 ((A.identity_iff _ _ _).mp h),
      (D.same_iff _ _ (hd 4) (hd 9)).mpr h49,(D.same_iff _ _ (hd 3) (hd 10)).mpr h310,
      (D.same_iff _ _ (hd 5) (hd 11)).mpr h511,(D.eqOrCross_iff (hd 9) (hd 10)).mpr h910,
      (D.eqOrCross_iff (hd 10) (hd 11)).mpr h1011,fun h => h119 ((A.identity_iff _ _ _).mp h),fun _ => trivial⟩

def terminalIndex (i : Fin 3) : Fin 12 := ⟨i.val,by omega⟩

def assemble (p : Fin 12 → X s) : Assignment (Var.{u,v} s) X := fun r j => match j with
  | .inl j => unaryAssignment D.anchor r j
  | .inr (i,j) => unaryAssignment (p i) r j

noncomputable def ppDefinition : PPDefinition A (unaryAssignment D.anchor) D.code.NAERelation where
  Var := Var s
  finite := (refSlot_finite s).sum (copies_finite (refSlot_finite s) 12)
  frameVar := fun _ j => .inl j
  terminalVar := fun _ p => .inr (terminalIndex p.1,p.2)
  constraints := D.constraints
  correct := by
    intro t
    let x (i : Fin 3) := entry (component t i)
    have hn : NotAllEqual (fun i => D.bit (x i)) ↔ BooleanTerms.NAE (D.bit (x 0)) (D.bit (x 1)) (D.bit (x 2)) := by
      rw [BooleanTerms.nae_iff_code]
      exact Iff.symm (congrArg NotAllEqual (BooleanTerms.triple_eta (fun i => D.bit (x i))) ▸ Iff.rfl)
    constructor
    · intro h
      obtain ⟨p,h0,h1,h2,hp⟩ := D.config_complete (x 0) (x 1) (x 2) (h.1 0) (h.1 1) (h.1 2) (hn.mp h.2)
      refine ⟨D.assemble p,fun _ _ => rfl,?_,(D.constraints_iff _ rfl).mpr hp⟩
      rintro r ⟨i,⟨⟨hr⟩⟩⟩
      subst r
      have hi := BooleanTerms.fin3_cases i
      rcases hi with rfl|rfl|rfl <;> assumption
    · rintro ⟨f,hf,ht,hc⟩
      have h := (D.constraints_iff f (hf s ⟨⟨rfl⟩⟩)).mp hc
      have he (i : Fin 3) : f s (slot s (terminalIndex i)) = x i := ht s (i,⟨⟨rfl⟩⟩)
      refine ⟨fun i => ?_,hn.mpr ?_⟩
      · change D.Domain (x i)
        rw [← he i]; exact h.1 _
      · rw [← he 0,← he 1,← he 2]
        exact D.config_sound h

theorem obstruction (D : TwoClasses A s) : HasNAEObstruction A :=
  ⟨_,_,unaryAssignment D.anchor,refSlot_finite s,refSlot_finite s,D.code,⟨D.ppDefinition⟩⟩

end TwoClasses

section Cuts
variable (E F : Setoid (X s)) (o : X s)

def Left (x : X s) : Prop := E.r o x ∧ ¬ F.r o x

def Right (x : X s) : Prop := F.r o x ∧ ¬ E.r o x

def diffList (c : A.Colour s s) : Prop :=
  (BinarySections.cutList (A := A) E c ∧ ¬ BinarySections.cutList (A := A) F c) ∨
  (BinarySections.cutList (A := A) F c ∧ ¬ BinarySections.cutList (A := A) E c)

def sameList (c : A.Colour s s) : Prop := BinarySections.cutList (A := A) E c ∨ BinarySections.cutList (A := A) F c

theorem diffList_iff (hE : ColourInvariant (A.colour s s) E) (hF : ColourInvariant (A.colour s s) F) (x : X s) :
    diffList (A := A) E F (A.colour s s o x) ↔ Left E F o x ∨ Right E F o x := by
  simp only [diffList,Left,Right,BinarySections.cutList_iff E hE,BinarySections.cutList_iff F hF]

theorem left_right_ne {x y : X s} (hx : Left E F o x) (hy : Right E F o y) : x ≠ y := by
  intro h; exact hy.2 (h ▸ hx.1)

theorem cross {x y : X s} (hx : Left E F o x) (hy : Right E F o y) : ¬ E.r x y ∧ ¬ F.r x y := by
  exact ⟨fun h => hy.2 (E.iseqv.trans hx.1 h),fun h => hx.2 (F.iseqv.trans hy.1 (F.iseqv.symm h))⟩

/-- The union of the two cuts, restricted to their symmetric difference
    at the anchor, reads precisely the two class bits. -/
noncomputable def ofDifferences (hE : ColourInvariant (A.colour s s) E) (hF : ColourInvariant (A.colour s s) F)
    (l : X s) (hl : Left E F o l) (r₁ r₂ : X s) (hr₁ : Right E F o r₁) (hr₂ : Right E F o r₂) (hne : r₁ ≠ r₂) :
    TwoClasses A s := by
  classical
  let bit (x : X s) : Bool := decide (F.r o x)
  have bitL {x : X s} (hx : Left E F o x) : bit x = false := decide_eq_false hx.2
  have bitR {x : X s} (hx : Right E F o x) : bit x = true := decide_eq_true hx.1
  refine ⟨o,diffList E F,sameList E F,bit,?_,?_,?_⟩
  · intro b; cases b
    · exact ⟨l,(diffList_iff E F o hE hF _).mpr (Or.inl hl),bitL hl⟩
    · exact ⟨r₁,(diffList_iff E F o hE hF _).mpr (Or.inr hr₁),bitR hr₁⟩
  · intro x y hx hy
    rw [sameList,BinarySections.cutList_iff E hE,BinarySections.cutList_iff F hF]
    rcases (diffList_iff E F o hE hF _).mp hx with hx | hx <;>
      rcases (diffList_iff E F o hE hF _).mp hy with hy | hy
    · rw [bitL hx,bitL hy]
      simp [E.iseqv.trans (E.iseqv.symm hx.1) hy.1]
    · rw [bitL hx,bitR hy]
      obtain ⟨h₁,h₂⟩ := cross E F o hx hy
      simp [h₁,h₂]
    · rw [bitR hx,bitL hy]
      obtain ⟨h₁,h₂⟩ := cross E F o hy hx
      simp only [Bool.true_eq_false, iff_false,not_or]
      exact ⟨fun h => h₁ (E.iseqv.symm h),fun h => h₂ (F.iseqv.symm h)⟩
    · rw [bitR hx,bitR hy]
      simp [F.iseqv.trans (F.iseqv.symm hx.1) hy.1]
  · intro x hx _
    by_cases h : x = r₁
    · exact ⟨r₂,(diffList_iff E F o hE hF _).mpr (Or.inr hr₂),bitR hr₂,h ▸ hne⟩
    · exact ⟨r₁,(diffList_iff E F o hE hF _).mpr (Or.inr hr₁),bitR hr₁,h⟩

/-- If each difference is a singleton, adjoining just the anchor to their
    union gives an exact three-point list domain. -/
theorem singleton_obstruction (hE : ColourInvariant (A.colour s s) E) (hF : ColourInvariant (A.colour s s) F)
    (l r : X s) (hl : Left E F o l) (hr : Right E F o r)
    (hL : ∀ x, Left E F o x → x = l) (hR : ∀ x, Right E F o x → x = r) :
    HasColouringObstruction A := by
  classical
  let L (c : A.Colour s s) : Prop := c = A.identity s ∨ diffList E F c
  let D := {x : X s // L (A.colour s s o x)}
  let a : D := ⟨o,Or.inl ((A.identity_iff _ _ _).mpr rfl)⟩
  let b : D := ⟨l,Or.inr ((diffList_iff E F o hE hF _).mpr (Or.inl hl))⟩
  let c : D := ⟨r,Or.inr ((diffList_iff E F o hE hF _).mpr (Or.inr hr))⟩
  have hab : a ≠ b := by
    intro h; have h' : o = l := congrArg Subtype.val h
    exact hl.2 (h' ▸ F.iseqv.refl o)
  have hac : a ≠ c := by
    intro h; have h' : o = r := congrArg Subtype.val h
    exact hr.2 (h' ▸ E.iseqv.refl o)
  have hbc : b ≠ c := fun h => left_right_ne E F o hl hr (congrArg Subtype.val h)
  let f : Fin 3 → D := BooleanHardness.triple a b c
  have hf : Function.Surjective f := by
    intro x
    rcases x.property with h | h
    · exact ⟨0,Subtype.ext ((A.identity_iff _ _ _).mp h)⟩
    · rcases (diffList_iff E F o hE hF _).mp h with h | h
      · exact ⟨1,Subtype.ext (hL _ h).symm⟩
      · exact ⟨2,Subtype.ext (hR _ h).symm⟩
  let : Finite D := Finite.of_surjective f hf
  exact LargeSections.obstruction_of_three_points o L a b c hab hbc hac

theorem obstruction_of_differences (hE : ColourInvariant (A.colour s s) E) (hF : ColourInvariant (A.colour s s) F)
    (l r : X s) (hl : Left E F o l) (hr : Right E F o r) :
    HasNAEObstruction A ∨ HasColouringObstruction A := by
  classical
  by_cases hR : ∃ x y, Right E F o x ∧ Right E F o y ∧ x ≠ y
  · obtain ⟨x,y,hx,hy,hne⟩ := hR
    exact Or.inl (ofDifferences E F o hE hF l hl x y hx hy hne).obstruction
  · by_cases hL : ∃ x y, Left E F o x ∧ Left E F o y ∧ x ≠ y
    · obtain ⟨x,y,hx,hy,hne⟩ := hL
      exact Or.inl (ofDifferences F E o hF hE r hr x y hx hy hne).obstruction
    · exact Or.inr (singleton_obstruction E F o hE hF l r hl hr
        (fun x hx => by by_contra h; exact hL ⟨x,l,hx,hl,h⟩)
        (fun x hx => by by_contra h; exact hR ⟨x,r,hx,hr,h⟩))

end Cuts

/-- Incomparability yields a common real anchor with both differences
    nonempty, by transitivity of the actual colour-preserving action. -/
theorem common_anchor (E F : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (hF : ColourInvariant (A.colour s s) F) (ha : PointAlign (A.colour s s))
    (hEF : ¬ Refines E F) (hFE : ¬ Refines F E) :
    ∃ o l r, Left E F o l ∧ Right E F o r := by
  classical
  have hl : ∃ a b, E.r a b ∧ ¬ F.r a b := by
    by_contra h; apply hEF; intro a b hab; by_contra hn; exact h ⟨a,b,hab,hn⟩
  have hr : ∃ a b, F.r a b ∧ ¬ E.r a b := by
    by_contra h; apply hFE; intro a b hab; by_contra hn; exact h ⟨a,b,hab,hn⟩
  obtain ⟨o,l,hl,hln⟩ := hl
  obtain ⟨a,b,hr,hrn⟩ := hr
  obtain ⟨e,he,hcol⟩ := ha a o
  refine ⟨o,l,e b,⟨hl,hln⟩,?_⟩
  rw [← he]
  exact ⟨(hF _ _ _ _ (hcol a b)).mpr hr,fun h => hrn ((hE _ _ _ _ (hcol a b)).mp h)⟩

theorem incomparable_obstruction (E F : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (hF : ColourInvariant (A.colour s s) F) (ha : PointAlign (A.colour s s))
    (hEF : ¬ Refines E F) (hFE : ¬ Refines F E) : HasNAEObstruction A ∨ HasColouringObstruction A := by
  obtain ⟨o,l,r,hl,hr⟩ := common_anchor E F hE hF ha hEF hFE
  exact obstruction_of_differences E F o hE hF l r hl hr

theorem comparable (E F : Setoid (X s)) (hE : ColourInvariant (A.colour s s) E)
    (hF : ColourInvariant (A.colour s s) F) (ha : PointAlign (A.colour s s))
    (hn : ¬ HasNAEObstruction A) (hc : ¬ HasColouringObstruction A) : Refines E F ∨ Refines F E := by
  classical
  by_contra h
  exact (incomparable_obstruction E F hE hF ha (fun h' => h (Or.inl h')) (fun h' => h (Or.inr h'))).elim hn hc

end NspFormalization.IncomparableCuts
