import NspFormalization.ProjectedVisibleMinorityPromotion
import NspFormalization.HierarchicalIndexTable

set_option maxHeartbeats 1600000

namespace NspFormalization.ProjectedVisibleCopyLaws
noncomputable section
open BinaryExtraction FinitaryImplications TernaryObstructionTransport BooleanTerms FinitarySiteTransport
open FineTableRowAggregation FineTableMinors AgeExtensionSchedule HierarchicalCopiedAge HierarchicalRankCoverage
open ProjectedVisibleMinorityPromotion Cslib.Complexity PairTerms
open SafeBandProjectedAge (Scheme Copy copyLanguage copy_finite projected_finite)
open FineTableWNUBridge (tuple3 tuple3_zero tuple3_one tuple3_two tuple3_eta)
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
section Generic
variable {K : Type v} {n : K → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A))

/-- The subdomain of actual visible colours in each copied palette. -/
abbrev Colour (p : Copy P × Copy P) :=
  {a : A.Colour p.1.1 p.2.1 // ∃ x : M.Point p.1, ∃ y : M.Point p.2,
    M.colour p.1 p.2 x y = Sum.inl a}

abbrev embed (p : Copy P × Copy P) (a : Colour P M p) : FineTableWNUBridge.Colour M.palette p :=
  ⟨Sum.inl a.val, by obtain ⟨x,y,h⟩ := a.property; exact ⟨(x,y),h⟩⟩

theorem embed_injective (p : Copy P × Copy P) : Function.Injective (embed P M p) := by
  intro a b h
  exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))

/-- Restrict the existing fine table to actual visible colours. Retain the
    ambient converse and joint triangle relations (and all restricted lists). -/
abbrev table : Table (Copy P × Copy P) (Colour P M) where
  Relation := FineTableWNUBridge.Rel M.palette
  Position := FineTableWNUBridge.pos
  sort := FineTableWNUBridge.sort
  holds := fun r xs => (FineTableWNUBridge.table M.palette).holds r (fun i => embed P M _ (xs i))

variable {f : Operation M.Point 3} (hf : ListPreserving M.palette f)

/-- Conservativity supplies an input index of the actual ambient readout,
    so the output is again visible without a separate closure hypothesis. -/
def induced (p : Copy P × Copy P) (cs : Fin 3 → Colour P M p) : Colour P M p :=
  cs (Classical.choose (FineTableWNUBridge.induced_choice hf p (fun i => embed P M p (cs i))))

theorem embed_induced (p : Copy P × Copy P) (cs : Fin 3 → Colour P M p) :
    embed P M p (induced P M hf p cs) = FineTableWNUBridge.induced f p (fun i => embed P M p (cs i)) :=
  (Classical.choose_spec (FineTableWNUBridge.induced_choice hf p (fun i => embed P M p (cs i)))).symm

def op3 : Op3 (Colour P M) := fun p a b c => induced P M hf p (tuple3 a b c)

theorem conservative : Conservative (op3 P M hf) := by
  intro p a b c
  unfold op3 induced
  rcases fin3_cases (Classical.choose (FineTableWNUBridge.induced_choice hf p
    (fun i => embed P M p (tuple3 a b c i)))) with h | h | h
  · exact Or.inl (congrArg (tuple3 a b c) h)
  · exact Or.inr (Or.inl (congrArg (tuple3 a b c) h))
  · exact Or.inr (Or.inr (congrArg (tuple3 a b c) h))

theorem embed_op (p : Copy P × Copy P) (a b c : Colour P M p) :
    embed P M p (op3 P M hf p a b c) = FineTableWNUBridge.op3 f p (embed P M p a) (embed P M p b) (embed P M p c) := by
  unfold op3 FineTableWNUBridge.op3
  rw [embed_induced]
  congr 1
  funext i; rcases fin3_cases i with rfl | rfl | rfl <;> rfl

variable (hc : ∀ W : FineWord M.palette 3, (∀ i, ∃ a : A.Colour W.s.1 W.t.1, W.letters i = Sum.inl a) → Uniform W f)
include hc in
/-- Canonicality is only invoked on the visible word being read. -/
theorem induced_eq (p : Copy P × Copy P) (cs : Fin 3 → Colour P M p)
    (es : Fin 3 → Edge M.Point p.1 p.2)
    (he : ∀ i, colour M.palette (es i) = Sum.inl (cs i).val) :
    Sum.inl (induced P M hf p cs).val = colour M.palette (edgeOp f es) := by
  change (embed P M p (induced P M hf p cs)).val = _
  rw [embed_induced]
  let W : FineWord M.palette 3 := ⟨p.1,p.2,fun i => Sum.inl (cs i).val⟩
  exact hc W (fun i => ⟨(cs i).val,rfl⟩)
    ⟨fun i => FineTableWNUBridge.rep (embed P M p (cs i)),fun i => FineTableWNUBridge.rep_colour _⟩ ⟨es,he⟩

include hc in
/-- The actual operation on joint triangle witnesses and reversed edges
    preserves the restricted table. No hidden-word canonicality is used. -/
theorem preserves : Preserves (table P M) (op3 P M hf) := by
  intro r a b c ha hb hd
  let xs : Fin 3 → (i : FineTableWNUBridge.pos r) → Colour P M (FineTableWNUBridge.sort r i) := tuple3 a b c
  have hxs (j : Fin 3) : (table P M).holds r (xs j) := by
    rcases fin3_cases j with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hd
  cases r with
  | list p L =>
    change embed P M p (op3 P M hf p (a 0) (b 0) (c 0)) ∈ L
    rcases conservative P M hf p (a 0) (b 0) (c 0) with h | h | h
    · rw [h]; exact ha
    · rw [h]; exact hb
    · rw [h]; exact hd
  | conv s t =>
    let es (j : Fin 3) : Edge M.Point s t := FineTableWNUBridge.rep (embed P M (s,t) (xs j 0))
    have he (j : Fin 3) : colour M.palette (es j) = Sum.inl (xs j 0).val := FineTableWNUBridge.rep_colour _
    have hr (j : Fin 3) : colour M.palette ((es j).2,(es j).1) = Sum.inl (xs j 1).val := by
      change M.colour t s (es j).2 (es j).1 = _
      rw [M.converse]
      exact (congrArg (M.palette.converse s t) (he j)).trans (hxs j).symm
    change Sum.inl (induced P M hf (t,s) (tuple3 (a 1) (b 1) (c 1))).val =
      M.palette.converse s t (Sum.inl (induced P M hf (s,t) (tuple3 (a 0) (b 0) (c 0))).val)
    have e₀ := induced_eq P M hf hc (s,t) (tuple3 (a 0) (b 0) (c 0)) es (fun j => by
      rcases fin3_cases j with rfl | rfl | rfl <;> apply he)
    have e₁ := induced_eq P M hf hc (t,s) (tuple3 (a 1) (b 1) (c 1)) (fun j => ((es j).2,(es j).1)) (fun j => by
      rcases fin3_cases j with rfl | rfl | rfl <;> apply hr)
    exact e₁.trans ((M.palette.colour_converse _ _ _ _).trans (congrArg (M.palette.converse s t) e₀.symm))
  | tri s t r =>
    have hw (j : Fin 3) : Triangle M.palette s t r (Sum.inl (xs j 0).val) (Sum.inl (xs j 1).val) (Sum.inl (xs j 2).val) := hxs j
    choose x y z hxy hyz hxz using hw
    change Triangle M.palette s t r (Sum.inl (induced P M hf (s,t) (tuple3 (a 0) (b 0) (c 0))).val)
      (Sum.inl (induced P M hf (t,r) (tuple3 (a 1) (b 1) (c 1))).val)
      (Sum.inl (induced P M hf (s,r) (tuple3 (a 2) (b 2) (c 2))).val)
    have e₀ := induced_eq P M hf hc (s,t) (tuple3 (a 0) (b 0) (c 0)) (fun j => (x j,y j)) (fun j => by
      rcases fin3_cases j with rfl | rfl | rfl <;> apply hxy)
    have e₁ := induced_eq P M hf hc (t,r) (tuple3 (a 1) (b 1) (c 1)) (fun j => (y j,z j)) (fun j => by
      rcases fin3_cases j with rfl | rfl | rfl <;> apply hyz)
    have e₂ := induced_eq P M hf hc (s,r) (tuple3 (a 2) (b 2) (c 2)) (fun j => (x j,z j)) (fun j => by
      rcases fin3_cases j with rfl | rfl | rfl <;> apply hxz)
    exact ⟨f s x,f t y,f r z,e₀.symm,e₁.symm,e₂.symm⟩

def poly : Poly (table P M) := ⟨op3 P M hf,conservative P M hf,preserves P M hf hc⟩

variable {s t : Copy P} (a b : Colour P M (s,t)) (h : a ≠ b)

abbrev wordOf : Word M.palette := FineTableWNUBridge.wordOf (embed P M (s,t) a) (embed P M (s,t) b)
  (fun e => h (embed_injective P M (s,t) e))

theorem wordOf_realized : Nonempty (Test (wordOf P M a b h)) := FineTableWNUBridge.wordOf_realized _ _ _

theorem cyclic_on {g : BooleanTerms.Op (Fin 3)} (hg : Cyclic g) (hr : Reads (wordOf P M a b h) f g) :
    CyclicOn (op3 P M hf) (s,t) a b := by
  intro x y z hx hy hz
  apply embed_injective P M (s,t)
  rw [embed_op,embed_op]
  exact FineTableWNUBridge.cyclic_of_reads (embed P M (s,t) a) (embed P M (s,t) b)
    (fun e => h (embed_injective P M (s,t) e)) hr hg _ _ _
    (hx.elim (fun e => Or.inl (congrArg (embed P M (s,t)) e)) (fun e => Or.inr (congrArg (embed P M (s,t)) e)))
    (hy.elim (fun e => Or.inl (congrArg (embed P M (s,t)) e)) (fun e => Or.inr (congrArg (embed P M (s,t)) e)))
    (hz.elim (fun e => Or.inl (congrArg (embed P M (s,t)) e)) (fun e => Or.inr (congrArg (embed P M (s,t)) e)))

/-- Extend a table operation arbitrarily to unrealized letters, by a
    projection there; the actual domain is unchanged. -/
def raw (p : Poly (table P M)) (c d : Copy P) (xs : Fin 3 → A.Colour c.1 d.1) : A.Colour c.1 d.1 := by
  classical
  exact if h : ∀ i, ∃ x : M.Point c, ∃ y : M.Point d, M.colour c d x y = Sum.inl (xs i) then
    (p.op (c,d) ⟨xs 0,h 0⟩ ⟨xs 1,h 1⟩ ⟨xs 2,h 2⟩).val
  else xs 0

theorem raw_eq (p : Poly (table P M)) (c d : Copy P) (xs : Fin 3 → Colour P M (c,d)) :
    raw P M p c d (fun i => (xs i).val) = (p.op (c,d) (xs 0) (xs 1) (xs 2)).val := by
  classical
  unfold raw
  rw [dite_eq_left (fun i => (xs i).property)]

end Generic

section Full
open HierarchicalProjectionReadout
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J}
variable {normal : ∀ J : S → Type v, TriangleNormal A J}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable {n' : (allHierarchy hom normal nonhard).Rank → Nat} (P' : Scheme S n')
variable (M' : Model.{0,v,0} (copyLanguage P' A))

/-- Read the restricted table WNU as the actual CopyLaws of the index proof. -/
theorem copy_laws (p : Poly (table P' M')) (hp : WNU p.op) :
    HierarchicalIndexTable.CopyLaws (allHierarchy hom normal nonhard) M' (raw P' M' p) := by
  constructor
  · intro c d xs h
    let cs (i : Fin 3) : Colour P' M' (c,d) := ⟨xs i,h i⟩
    have he := raw_eq P' M' p c d cs
    change raw P' M' p c d xs = _ at he
    rw [he]
    rcases p.conservative (c,d) (cs 0) (cs 1) (cs 2) with h' | h' | h'
    · exact ⟨0,congrArg Subtype.val h'⟩
    · exact ⟨1,congrArg Subtype.val h'⟩
    · exact ⟨2,congrArg Subtype.val h'⟩
  · intro c d x y hx hy
    let a : Colour P' M' (c,d) := ⟨x,hx⟩
    let b : Colour P' M' (c,d) := ⟨y,hy⟩
    have h₀ := raw_eq P' M' p c d (tuple3 a a b)
    have h₁ := raw_eq P' M' p c d (tuple3 a b a)
    have h₂ := raw_eq P' M' p c d (tuple3 b a a)
    have hv (l m n : Colour P' M' (c,d)) :
        (fun i => (tuple3 l m n i).val) = tuple3 l.val m.val n.val := by
      funext i; rcases fin3_cases i with rfl | rfl | rfl <;> rfl
    rw [hv] at h₀ h₁ h₂
    change raw P' M' p c d (tuple3 x x y) = _ ∧
      raw P' M' p c d (tuple3 x y x) = _
    rw [h₀,h₁,h₂]
    exact ⟨congrArg Subtype.val (hp (c,d) a b).2.1,congrArg Subtype.val (hp (c,d) a b).2.2⟩
  · intro c d xs ys h
    let cs (i : Fin 3) : Colour P' M' (c,d) := ⟨xs i,(h i).1⟩
    let ds (i : Fin 3) : Colour P' M' (d,c) := ⟨ys i,(h i).2.1⟩
    let r : FineTableWNUBridge.Rel M'.palette := .conv c d
    let row (j : Fin 3) : (i : FineTableWNUBridge.pos r) → Colour P' M' (FineTableWNUBridge.sort r i) :=
      Fin.cases (cs j) (fun _ => ds j)
    have hrow (j : Fin 3) : (table P' M').holds r (row j) := by
      change Sum.inl (ys j) = Sum.inl (A.converse c.1 d.1 (xs j))
      exact congrArg Sum.inl (h j).2.2
    have he := p.preserves r (row 0) (row 1) (row 2) (hrow 0) (hrow 1) (hrow 2)
    change Sum.inl (p.op (d,c) (ds 0) (ds 1) (ds 2)).val =
      Sum.inl (A.converse c.1 d.1 (p.op (c,d) (cs 0) (cs 1) (cs 2)).val) at he
    have h₀ := raw_eq P' M' p c d cs
    have h₁ := raw_eq P' M' p d c ds
    change raw P' M' p c d xs = _ at h₀
    change raw P' M' p d c ys = _ at h₁
    rw [h₀,h₁]
    exact Sum.inl.inj he
  · intro c d e xs ys zs h
    choose x y z hxy hyz hxz using h
    let cs (i : Fin 3) : Colour P' M' (c,d) := ⟨xs i,⟨x i,y i,hxy i⟩⟩
    let ds (i : Fin 3) : Colour P' M' (d,e) := ⟨ys i,⟨y i,z i,hyz i⟩⟩
    let es (i : Fin 3) : Colour P' M' (c,e) := ⟨zs i,⟨x i,z i,hxz i⟩⟩
    let r : FineTableWNUBridge.Rel M'.palette := .tri c d e
    let row (j : Fin 3) : (i : FineTableWNUBridge.pos r) → Colour P' M' (FineTableWNUBridge.sort r i) :=
      Fin.cases (cs j) (Fin.cases (ds j) (fun _ => es j))
    have hrow (j : Fin 3) : (table P' M').holds r (row j) := ⟨x j,y j,z j,hxy j,hyz j,hxz j⟩
    have he := p.preserves r (row 0) (row 1) (row 2) (hrow 0) (hrow 1) (hrow 2)
    change Triangle M'.palette c d e
      (Sum.inl (p.op (c,d) (cs 0) (cs 1) (cs 2)).val)
      (Sum.inl (p.op (d,e) (ds 0) (ds 1) (ds 2)).val)
      (Sum.inl (p.op (c,e) (es 0) (es 1) (es 2)).val) at he
    have h₀ := raw_eq P' M' p c d cs
    have h₁ := raw_eq P' M' p d e ds
    have h₂ := raw_eq P' M' p c e es
    change raw P' M' p c d xs = _ at h₀
    change raw P' M' p d e ys = _ at h₁
    change raw P' M' p c e zs = _ at h₂
    rw [h₀,h₁,h₂]
    exact he

variable [∀ c, Countable (M'.Point c)]
variable (ha : ExactAge (allHierarchy hom normal nonhard) P' M')
variable (homM : ∀ J : Copy P' → Type v, ExtendsFiniteIsomorphisms M'.palette J)

include ha homM in
/-- On the full hierarchy, actual ambient cyclic tables on the realized
    visible pairs suffice for the exact CopyLaws used by index extraction. -/
theorem of_cyclic_seeds
    (seeds : ∀ (s t : Copy P') (a b : Colour P' M' (s,t)) (h : a ≠ b),
      RelativeNativeTransport.CyclicTable (RelativeOperations.unrestrictedClone M'.palette)
        (wordOf P' M' a b h)) :
    ∃ f : HierarchicalIndexTable.RawCopyOp (A := A) (allHierarchy hom normal nonhard) P',
      HierarchicalIndexTable.CopyLaws (allHierarchy hom normal nonhard) M' f := by
  classical
  let : Finite (Copy P') := copy_finite P'
  let : Fintype (Copy P' × Copy P') := Fintype.ofFinite _
  let (p : Copy P' × Copy P') : Fintype (Colour P' M' p) := Fintype.ofFinite _
  obtain ⟨p,hp⟩ := PairTerms.common_wnu (T := table P' M') (by
    rintro ⟨s,t⟩ a b h
    obtain ⟨g,hg,hc,w,hw,hr⟩ := visible_ternary_of_cyclic P' M' ha homM
      (wordOf P' M' a b h) (wordOf_realized P' M' a b h) (seeds s t a b h)
    exact ⟨poly P' M' hg hc,cyclic_on P' M' hg a b h hw hr⟩)
  exact ⟨raw P' M' p,copy_laws P' M' p hp⟩

end Full
end
end NspFormalization.ProjectedVisibleCopyLaws
