import NspFormalization.RootedInduced
import NspFormalization.SelfOwnerFreshness

namespace NspFormalization.PrimitiveForks
open CutGeometry RootedSquares RootedCuts BinaryExtraction DirectedWalks
open CoordinateForest OrbitAvoidance BipartiteComponents Cslib.Complexity
universe v
variable {α : Type v} {A : Palette.{0,v,0} Unit (fun _ => α)}

abbrev col (A : Palette Unit (fun _ => α)) := A.colour () ()

def Primitive (A : Palette Unit (fun _ => α)) : Prop :=
  ∀ E : Setoid α, ColourInvariant (col A) E → (∃ x y, E.r x y ∧ x ≠ y) → ∀ x y, E.r x y

abbrev Orb (A : Palette Unit (fun _ => α)) (p : A.Colour () ()) :=
  {e : α × α // col A e.1 e.2 = p}

def moveOrb (p : A.Colour () ()) (g : Relabelling A) (e : Orb A p) : Orb A p :=
  ⟨(g.forward () e.val.1,g.forward () e.val.2),(g.preserves () () _ _).trans e.property⟩

def OrbInvariant {p : A.Colour () ()} (K : Setoid (Orb A p)) : Prop :=
  ∀ g e d, K.r e d → K.r (moveOrb p g e) (moveOrb p g d)

/-- The selected fixed endpoint is the first coordinate for true, and
    the second coordinate for false. -/
def oriented (side : Bool) (a b : α) : α × α := if side then (a,b) else (b,a)

variable {p : A.Colour () ()}

def sideOrb (side : Bool) (a b : α) (h : col A (oriented side a b).1 (oriented side a b).2 = p) : Orb A p :=
  ⟨oriented side a b,h⟩


private theorem sideColour_iff (side : Bool) (a b c : α) :
    col A (oriented side a b).1 (oriented side a b).2 =
      col A (oriented side a c).1 (oriented side a c).2 ↔ col A a b = col A a c := by
  cases side
  · change col A b a = col A c a ↔ col A a b = col A a c
    constructor <;> intro h
    · exact (A.colour_converse () () b a).trans ((congrArg (A.converse () ()) h).trans (A.colour_converse () () c a).symm)
    · exact (A.colour_converse () () a b).trans ((congrArg (A.converse () ()) h).trans (A.colour_converse () () a c).symm)
  · rfl

private theorem side_move (side : Bool) (a b : α) (g : Relabelling A)
    (h : col A (oriented side a b).1 (oriented side a b).2 = p) :
    col A (oriented side (g.forward () a) (g.forward () b)).1
      (oriented side (g.forward () a) (g.forward () b)).2 = p := by
  cases side <;> simpa only [oriented,Bool.false_eq_true,ite_false,ite_true,g.preserves] using h

private theorem move_sideOrb (side : Bool) (a b : α) (g : Relabelling A)
    (h : col A (oriented side a b).1 (oriented side a b).2 = p) :
    moveOrb p g (sideOrb side a b h) = sideOrb side (g.forward () a) (g.forward () b) (side_move side a b g h) := by
  apply Subtype.ext
  cases side <;> rfl

section Native
variable [Countable α] [∀ s t, Finite (A.Colour s t)]
variable (hn : ∀ I : Unit → Type v, TriangleNormal A I)
variable (hh : ∀ I : Unit → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hp : Primitive A)
include hn hh hno hp

/-- A nontrivial equivalence slice over one fixed endpoint is full,
    by the actual rooted cut theorem. -/
theorem slice_full (K : Setoid (Orb A p)) (hK : OrbInvariant K) (side : Bool)
    (a b c : α) (hb : col A (oriented side a b).1 (oriented side a b).2 = p)
    (hc : col A (oriented side a c).1 (oriented side a c).2 = p)
    (hne : b ≠ c) (he : K.r (sideOrb side a b hb) (sideOrb side a c hc)) :
    ∀ x y (hx : col A (oriented side a x).1 (oriented side a x).2 = p)
      (hy : col A (oriented side a y).1 (oriented side a y).2 = p),
      K.r (sideOrb side a x hx) (sideOrb side a y hy) := by
  let J : Unit → Type v := fun _ => ULift.{v} Unit
  let g : Assignment J (fun _ : Unit => α) := fun _ _ => a
  have hJ : FiniteFamily J := ⟨[⟨(),⟨()⟩⟩],by rintro ⟨⟨⟩,⟨⟨⟩⟩⟩; simp⟩
  let C := Root (A := A) g (s := ()) b
  let r (x : C) : Orb A p := sideOrb side a x.val
    (((sideColour_iff side a x.val b).mpr (x.property () ⟨()⟩)).trans hb)
  let L : Setoid C := ⟨fun x y => K.r (r x) (r y),⟨fun x => K.iseqv.refl _,fun h => K.iseqv.symm h,fun h h' => K.iseqv.trans h h'⟩⟩
  have hL : RootInvariant g L := by
    intro x y e hf x' y' hx hy he'
    have ha : e.forward () a = a := hf () ⟨()⟩
    have move (t t' : C) (ht : e.forward () t.val = t'.val) : moveOrb p e (r t) = r t' := by
      apply Subtype.ext
      change (e.forward () (oriented side a t.val).1,e.forward () (oriented side a t.val).2) = oriented side a t'.val
      cases side <;> simp only [oriented,Bool.false_eq_true,ite_false,ite_true,ha,ht]
    have h := hK e (r x) (r y) he'
    rw [move x x' hx,move y y' hy] at h
    exact h
  let lift (x : α) (hx : col A (oriented side a x).1 (oriented side a x).2 = p) : C :=
    ⟨x,by intro t j; cases t; exact (sideColour_iff side a x b).mp (hx.trans hb.symm)⟩
  obtain ⟨E,hE,hrest⟩ := StandardRootedCuts.rooted_cut g hJ hn hh hno L hL
  have hbc : E.r b c := (hrest (lift b hb) (lift c hc)).mp he
  have hall := hp E hE ⟨b,c,hbc,hne⟩
  intro x y hx hy
  exact (hrest (lift x hx) (lift y hy)).mpr (hall _ _)

/-- Transport the nontrivial slice to any other fixed endpoint. -/
theorem all_slices (K : Setoid (Orb A p)) (hK : OrbInvariant K) (side : Bool)
    (a b c : α) (hb : col A (oriented side a b).1 (oriented side a b).2 = p)
    (hc : col A (oriented side a c).1 (oriented side a c).2 = p)
    (hne : b ≠ c) (he : K.r (sideOrb side a b hb) (sideOrb side a c hc)) :
    ∀ a' x y (hx : col A (oriented side a' x).1 (oriented side a' x).2 = p)
      (hy : col A (oriented side a' y).1 (oriented side a' y).2 = p),
      K.r (sideOrb side a' x hx) (sideOrb side a' y hy) := by
  intro a' x y hx hy
  obtain ⟨g,hg⟩ := sort_transitive (full_edge_transitive hh) () a a'
  change g.forward () a = a' at hg
  have hm := hK g _ _ he
  rw [move_sideOrb,move_sideOrb] at hm
  have hne' : g.forward () b ≠ g.forward () c := fun h => hne (by simpa only [g.backward_forward] using congrArg (g.backward ()) h)
  have hf := slice_full hn hh hno hp K hK side _ _ _ _ _ hne' hm
  subst a'
  exact hf x y hx hy

/-- An equivalence on one orbital having a nontrivial slice at each
    endpoint is universal. The path is in the actual bipartite square. -/
theorem orbital_equivalence_full (K : Setoid (Orb A p)) (hK : OrbInvariant K)
    (hl : ∃ (a b c : α) (hb : col A b a = p) (hc : col A c a = p), b ≠ c ∧
      K.r (⟨(b,a),hb⟩ : Orb A p) ⟨(c,a),hc⟩)
    (hr : ∃ (a b c : α) (hb : col A a b = p) (hc : col A a c = p), b ≠ c ∧
      K.r (⟨(a,b),hb⟩ : Orb A p) ⟨(a,c),hc⟩) : ∀ e d, K.r e d := by
  obtain ⟨a,b,c,hb,hc,hne,he⟩ := hl
  obtain ⟨a',b',c',hb',hc',hne',he'⟩ := hr
  have L := all_slices hn hh hno hp K hK false a b c hb hc hne he
  have R := all_slices hn hh hno hp K hK true a' b' c' hb' hc' hne' he'
  let P : α → α → Prop := fun x y => col A x y = p
  let E := BipartiteComponents.components P
  have hE : ColourInvariant (col A) E := BipartiteComponents.left_colourInvariant p (full_edge_transitive hh)
  have hconn := hp E hE ⟨b,c,BipartiteComponents.Connected.step (p := P) hb hc,hne⟩
  have path (x z : α) (n : Nat) (w : AlternatingWalks.Walk P P x n z) :
      ∀ y t (hy : P x y) (ht : P z t), K.r (⟨(x,y),hy⟩ : Orb A p) ⟨(z,t),ht⟩ := by
    induction w with
    | nil x => intro y t hy ht; exact R x y t hy ht
    | @cons x u z n v hx hu _ ih =>
      intro y t hy ht
      exact K.iseqv.trans (R x y v hy hx) (K.iseqv.trans (L v x u hx hu) (ih v t hu ht))
  rintro ⟨⟨x,y⟩,hy⟩ ⟨⟨z,t⟩,ht⟩
  obtain ⟨n,w⟩ := hconn x z
  exact path x z n w y t hy ht

end Native

section PartialOrder
variable (P : α → α → Prop)

/-- A strict partial order expressed by its irreflexive, transitive
    relation, without choosing an unrelated order instance. -/
structure Strict : Prop where
  irrefl : ∀ a, ¬ P a a
  trans : ∀ {a b c}, P a b → P b c → P a c

def Invariant (A : Palette Unit (fun _ => α)) : Prop :=
  ∀ a b c d, col A a b = col A c d → (P a b ↔ P c d)

def Weak (a b : α) : Prop := a = b ∨ P a b

def Incomp (a b : α) : Prop := a ≠ b ∧ ¬ P a b ∧ ¬ P b a

def LowerChain : Prop := ∀ z x y, Weak P x z → Weak P y z → Weak P x y ∨ Weak P y x

def DownFork : Prop := ∃ z x y, P x z ∧ P y z ∧ Incomp P x y

def UpFork : Prop := ∃ z x y, P z x ∧ P z y ∧ Incomp P x y

theorem weak_trans (hs : Strict P) {a b c : α} (h : Weak P a b) (h' : Weak P b c) : Weak P a c := by
  rcases h with rfl|h <;> rcases h' with rfl|h'
  · exact Or.inl rfl
  · exact Or.inr h'
  · exact Or.inr h
  · exact Or.inr (hs.trans h h')

theorem lower_chain_of_no_fork (h : ¬ DownFork P) : LowerChain P := by
  classical
  intro z x y hx hy
  by_contra hn
  have hi : Incomp P x y := ⟨fun he => hn (Or.inl (Or.inl he)),fun he => hn (Or.inl (Or.inr he)),fun he => hn (Or.inr (Or.inr he))⟩
  rcases hx with rfl|hx
  · exact hn (Or.inr hy)
  rcases hy with rfl|hy
  · exact hn (Or.inl (Or.inr hx))
  exact h ⟨z,x,y,hx,hy,hi⟩

def Common (x y : α) : Prop := ∃ z, Weak P z x ∧ Weak P z y

def commonCut (hs : Strict P) (hc : LowerChain P) : Setoid α where
  r := Common P
  iseqv := by
    refine ⟨fun x => ⟨x,Or.inl rfl,Or.inl rfl⟩,?_,?_⟩
    · rintro x y ⟨z,hx,hy⟩; exact ⟨z,hy,hx⟩
    · rintro x y z ⟨a,hax,hay⟩ ⟨b,hby,hbz⟩
      rcases hc y a b hay hby with h|h
      · exact ⟨a,hax,weak_trans P hs h hbz⟩
      · exact ⟨b,weak_trans P hs h hax,hbz⟩

variable {P}

private theorem weak_relabel (hi : Invariant P A) (g : Relabelling A) (a b : α) :
    Weak P (g.forward () a) (g.forward () b) ↔ Weak P a b := by
  change (g.forward () a = g.forward () b ∨ P (g.forward () a) (g.forward () b)) ↔ (a = b ∨ P a b)
  have he : g.forward () a = g.forward () b ↔ a = b :=
    ⟨fun h => by simpa only [g.backward_forward] using congrArg (g.backward ()) h,congrArg (g.forward ())⟩
  rw [he,hi _ _ _ _ (g.preserves () () a b)]

private theorem common_invariant (hs : Strict P) (hc : LowerChain P) (hi : Invariant P A)
    (hh : (full A).EdgeTransitive) : ColourInvariant (col A) (commonCut P hs hc) := by
  intro a b c d hab
  obtain ⟨g,_,hm⟩ := hh () () (a,b) (c,d) hab
  have h₁ : g.forward () a = c := congrArg Prod.fst hm
  have h₂ : g.forward () b = d := congrArg Prod.snd hm
  change Common P a b ↔ Common P c d
  rw [← h₁,← h₂]
  constructor
  · rintro ⟨z,hz,hz'⟩
    exact ⟨g.forward () z,(weak_relabel hi g z a).mpr hz,(weak_relabel hi g z b).mpr hz'⟩
  · rintro ⟨z,hz,hz'⟩
    refine ⟨g.backward () z,(weak_relabel hi g _ a).mp ?_,(weak_relabel hi g _ b).mp ?_⟩
    · rwa [g.forward_backward]
    · rwa [g.forward_backward]

/-- In a lower-semi-linear partial order the common weak predecessor set
    of incomparable elements does not change upon moving upwards. -/
theorem downset_same (hs : Strict P) (hc : LowerChain P) {a b a' b' : α}
    (hab : Incomp P a b) (ha : Weak P a a') (hb : Weak P b b') (z : α) :
    (Weak P z a' ∧ Weak P z b') ↔ (Weak P z a ∧ Weak P z b) := by
  constructor
  · rintro ⟨hz,hz'⟩
    have left : Weak P z a := by
      rcases hc a' z a hz ha with h|h
      · exact h
      · rcases hc b' a b (weak_trans P hs h hz') hb with h'|h'
        · exact (h'.elim hab.1 hab.2.1).elim
        · exact (h'.elim (fun h => hab.1 h.symm) hab.2.2).elim
    have right : Weak P z b := by
      rcases hc b' z b hz' hb with h|h
      · exact h
      · rcases hc a' b a (weak_trans P hs h hz) ha with h'|h'
        · exact (h'.elim (fun h => hab.1 h.symm) hab.2.2).elim
        · exact (h'.elim hab.1 hab.2.1).elim
    exact ⟨left,right⟩
  · rintro ⟨hz,hz'⟩
    exact ⟨weak_trans P hs hz ha,weak_trans P hs hz' hb⟩

private noncomputable def chain (next : α → α) (a : α) : Nat → α
  | 0 => a
  | n+1 => next (chain next a n)

private theorem chain_strict (hs : Strict P) (next : α → α) (hn : ∀ x, P x (next x)) (a : α)
    (i j : Nat) (h : i < j) : P (chain next a i) (chain next a j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i = j
    · subst i; exact hn _
    · exact hs.trans (ih (by omega)) (hn _)

private theorem chain_above (hs : Strict P) (next : α → α) (hn : ∀ x, P x (next x)) (a : α) (i : Nat) :
    Weak P a (chain next a i) := by
  cases i with
  | zero => exact Or.inl rfl
  | succ i => exact Or.inr (chain_strict hs next hn a 0 (i+1) (by omega))

private theorem chain_injective (hs : Strict P) (next : α → α) (hn : ∀ x, P x (next x)) (a : α) :
    Function.Injective (chain next a) := by
  intro i j h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact hs.irrefl _ (h ▸ chain_strict hs next hn a i j hlt)
  · exact hs.irrefl _ (h.symm ▸ chain_strict hs next hn a j i hlt)

/-- Finite-colour two-by-two rectangle on two injective infinite sequences.
    Only the finite pigeonhole principle is needed. -/
theorem rectangle [Finite (A.Colour () ())] (l r : Nat → α) (hl : Function.Injective l) (hr : Function.Injective r) :
    ∃ i j k m : Nat, l i ≠ l j ∧ r k ≠ r m ∧
      col A (l i) (r k) = col A (l i) (r m) ∧
      col A (l i) (r k) = col A (l j) (r k) ∧
      col A (l i) (r k) = col A (l j) (r m) := by
  classical
  let : Fintype (A.Colour () ()) := Fintype.ofFinite _
  let n := Fintype.card (A.Colour () ()) + 1
  let f (k : Nat) (i : Fin n) := col A (l i.val) (r k)
  obtain ⟨k,m,hkm,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hni : ¬ Function.Injective (f k) := by
    intro hi
    have h := Fintype.card_le_of_injective (f k) hi
    rw [Fintype.card_fin] at h
    exact (Nat.not_succ_le_self _ h)
  obtain ⟨i,j,hij,hn⟩ := Function.not_injective_iff.mp hni
  refine ⟨i.val,j.val,k,m,fun h => hn (Fin.ext (hl h)),fun h => hkm (hr h),?_,hij,?_⟩
  · exact congrFun he i
  · exact hij.trans (congrFun he j)

private def downset (e : Orb A p) : α → Prop := fun z => Weak P z e.val.1 ∧ Weak P z e.val.2

private theorem downset_invariant (hi : Invariant P A) :
    OrbInvariant (Setoid.ker (downset (P := P) (A := A) (p := p))) := by
  intro g e d h
  change downset (P := P) e = downset (P := P) d at h
  change downset (P := P) (moveOrb p g e) = downset (P := P) (moveOrb p g d)
  funext z; apply propext
  have he (e' : Orb A p) : downset (P := P) (moveOrb p g e') z ↔ downset (P := P) e' (g.backward () z) := by
    change (Weak P z (g.forward () e'.val.1) ∧ Weak P z (g.forward () e'.val.2)) ↔ _
    conv_lhs => rw [← g.forward_backward () z]
    exact and_congr (weak_relabel hi g _ _) (weak_relabel hi g _ _)
  rw [he e,he d,h]

section NativeOrder
variable [Countable α] [∀ s t, Finite (A.Colour s t)]
variable (hn : ∀ I : Unit → Type v, TriangleNormal A I)
variable (hh : ∀ I : Unit → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hp : Primitive A)
include hn hh hno hp

/-- A nonempty, nontotal invariant strict partial order has a genuine
    incomparable fork at the lower end. -/
theorem down_fork (hs : Strict P) (hi : Invariant P A) (he : ∃ a b, P a b) (hnt : ∃ a b, Incomp P a b) : DownFork P := by
  classical
  by_contra h
  have hc := lower_chain_of_no_fork P h
  let E := commonCut P hs hc
  obtain ⟨x,y,hxy⟩ := he
  have hne : x ≠ y := fun h => hs.irrefl _ (h ▸ hxy)
  have hE := common_invariant hs hc hi (full_edge_transitive hh)
  have hall := hp E hE ⟨x,y,⟨x,Or.inl rfl,Or.inr hxy⟩,hne⟩
  obtain ⟨a,b,hab⟩ := hnt
  obtain ⟨z,hza,hzb⟩ := hall a b
  have exists_next (a' : α) : ∃ b', P a' b' := by
    obtain ⟨g,hg⟩ := sort_transitive (full_edge_transitive hh) () x a'
    change g.forward () x = a' at hg
    exact ⟨g.forward () y,hg ▸ (hi _ _ _ _ (g.preserves () () x y)).mpr hxy⟩
  let next (x' : α) := Classical.choose (exists_next x')
  have hnext (x' : α) : P x' (next x') := Classical.choose_spec (exists_next x')
  let l := chain next a
  let r := chain next b
  obtain ⟨i,j,k,m,hij,hkm,h₁,h₂,h₃⟩ := rectangle (A := A) l r
    (chain_injective hs next hnext a) (chain_injective hs next hnext b)
  let q := col A (l i) (r k)
  let e : Orb A q := ⟨(l i,r k),rfl⟩
  let e₁ : Orb A q := ⟨(l i,r m),h₁.symm⟩
  let e₂ : Orb A q := ⟨(l j,r k),h₂.symm⟩
  let K := Setoid.ker (downset (P := P) (A := A) (p := q))
  have hsame (i' j' : Nat) (hcol : col A (l i') (r j') = q) :
      downset (P := P) (⟨(l i',r j'),hcol⟩ : Orb A q) = fun t => Weak P t a ∧ Weak P t b := by
    funext t; apply propext
    exact downset_same hs hc hab (chain_above hs next hnext a i') (chain_above hs next hnext b j') t
  have he₁ : K.r e e₁ := (hsame i k rfl).trans (hsame i m h₁.symm).symm
  have he₂ : K.r e e₂ := (hsame i k rfl).trans (hsame j k h₂.symm).symm
  have hfull := orbital_equivalence_full hn hh hno hp K (downset_invariant hi)
    ⟨r k,l i,l j,rfl,h₂.symm,hij,he₂⟩ ⟨l i,r k,r m,rfl,h₁.symm,hkm,he₁⟩
  obtain ⟨g,hg⟩ := sort_transitive (full_edge_transitive hh) () z a
  change g.forward () z = a at hg
  have hz : downset (P := P) e z := by
    rw [hsame i k rfl]
    exact ⟨hza,hzb⟩
  have hm : downset (P := P) (moveOrb q g e) (g.forward () z) :=
    ⟨(weak_relabel hi g _ _).mpr hz.1,(weak_relabel hi g _ _).mpr hz.2⟩
  have heq : downset (P := P) e = downset (P := P) (moveOrb q g e) := hfull e (moveOrb q g e)
  rw [← heq,hg,hsame i k rfl] at hm
  exact hm.2.elim hab.1 hab.2.1

/-- The dual fork follows by reversing the actual partial order. -/
theorem up_fork (hs : Strict P) (hi : Invariant P A) (he : ∃ a b, P a b) (hnt : ∃ a b, Incomp P a b) : UpFork P := by
  let Q : α → α → Prop := fun a b => P b a
  have hs' : Strict Q := ⟨hs.irrefl,fun h h' => hs.trans h' h⟩
  have hi' : Invariant Q A := by
    intro a b c d h
    apply hi
    exact (A.colour_converse () () a b).trans ((congrArg (A.converse () ()) h).trans (A.colour_converse () () c d).symm)
  obtain ⟨a,b,hab⟩ := he
  obtain ⟨x,y,hxy⟩ := hnt
  obtain ⟨z,u,w,hzu,hzw,hu,huw,hwu⟩ := down_fork hn hh hno hp hs' hi' ⟨b,a,hab⟩ ⟨x,y,hxy.1,hxy.2.2,hxy.2.1⟩
  exact ⟨z,u,w,hzu,hzw,hu,hwu,huw⟩

end NativeOrder
end PartialOrder


section EndpointMoves
variable {P : α → α → Prop}

private theorem incomp_symm {x y : α} (h : Incomp P x y) : Incomp P y x := ⟨h.1.symm,h.2.2,h.2.1⟩

private theorem strict_ne (hs : Strict P) {x y : α} (h : P x y) : x ≠ y := fun he => hs.irrefl _ (he ▸ h)

private theorem strict_asymm (hs : Strict P) {x y : α} (h : P x y) : ¬ P y x := fun he => hs.irrefl _ (hs.trans h he)

private theorem weak_of_walk {R : α → α → Prop} (hs : Strict P) (hR : ∀ a b, R a b → P a b)
    {x y : α} {n : Nat} (w : Directed R x n y) : Weak P x y := by
  induction w with
  | nil => exact Or.inl rfl
  | cons h _ ih => exact weak_trans P hs (Or.inr (hR _ _ h)) ih

private theorem reverse_walk {R : α → α → Prop} {x y : α} {n : Nat} (w : Directed R x n y) :
    Directed (fun a b => R b a) y n x := by
  induction w with
  | nil => exact .nil _
  | @cons x u y n h _ ih => exact ih.append (.edge h)

/-- Along a path of the generating relation, the absence of a possible
    incomparable head move would force the tip of an upward fork to lie
    below the other tip. -/
theorem head_move_exists {R : α → α → Prop} (hs : Strict P)
    (hR : ∀ a b, R a b → P a b)
    (gen : ∀ a b, P a b → ∃ n, Directed R a n b)
    (fork : UpFork P) : ∃ a b c, R a b ∧ P a c ∧ Incomp P b c := by
  classical
  by_contra h
  have noMove (a b c : α) (hab : R a b) (hac : P a c) : ¬ Incomp P b c := fun hi => h ⟨a,b,c,hab,hac,hi⟩
  obtain ⟨x,y,z,hxy,hxz,hyz⟩ := fork
  obtain ⟨n,w⟩ := gen x y hxy
  have follow {a b : α} {n : Nat} (w : Directed R a n b) (ha : P a z)
      (hn : ¬ Weak P z b) : P b z := by
    induction w with
    | nil => exact ha
    | @cons a u b n hab w ih =>
      refine ih ?_ hn
      by_contra hu
      have hw : Weak P z u := by
        by_cases he : z = u
        · exact Or.inl he
        · by_cases hr : P z u
          · exact Or.inr hr
          · exact (noMove a u z hab ha ⟨fun h => he h.symm,hu,hr⟩).elim
      exact hn (weak_trans P hs hw (weak_of_walk hs hR w))
  exact hyz.2.1 (follow w hxz (fun he => he.elim (fun h => hyz.1 h.symm) hyz.2.2))

theorem tail_move_exists {R : α → α → Prop} (hs : Strict P)
    (hR : ∀ a b, R a b → P a b)
    (gen : ∀ a b, P a b → ∃ n, Directed R a n b)
    (fork : DownFork P) : ∃ a b c, R a b ∧ P c b ∧ Incomp P a c := by
  let Q : α → α → Prop := fun a b => P b a
  let T : α → α → Prop := fun a b => R b a
  have hs' : Strict Q := ⟨hs.irrefl,fun h h' => hs.trans h' h⟩
  have gen' : ∀ a b, Q a b → ∃ n, Directed T a n b := by
    intro a b h
    obtain ⟨n,w⟩ := gen b a h
    exact ⟨n,reverse_walk w⟩
  obtain ⟨x,y,z,hxz,hyz,hi⟩ := fork
  have fork' : UpFork Q := ⟨x,y,z,hxz,hyz,hi.1,hi.2.2,hi.2.1⟩
  obtain ⟨b,a,c,hab,hcb,hi⟩ := head_move_exists hs' (fun a b h => hR b a h) gen' fork'
  exact ⟨a,b,c,hab,hcb,hi.1,hi.2.2,hi.2.1⟩

abbrev Positive (P : α → α → Prop) := {e : α × α // P e.1 e.2}

def Move (P : α → α → Prop) (e d : Positive P) : Prop :=
  (e.val.1 = d.val.1 ∧ Incomp P e.val.2 d.val.2) ∨
    (e.val.2 = d.val.2 ∧ Incomp P e.val.1 d.val.1)

theorem move_symm {e d : Positive P} (h : Move P e d) : Move P d e :=
  h.elim (fun h => Or.inl ⟨h.1.symm,incomp_symm h.2⟩) (fun h => Or.inr ⟨h.1.symm,incomp_symm h.2⟩)

def moveCut (P : α → α → Prop) : Setoid (Positive P) :=
  componentSetoid (Move P) (fun _ _ h => ⟨1,.edge (move_symm h)⟩)

private theorem incomp_relabel (hi : Invariant P A) (g : Relabelling A) {x y : α} (h : Incomp P x y) :
    Incomp P (g.forward () x) (g.forward () y) :=
  ⟨fun he => h.1 (by simpa only [g.backward_forward] using congrArg (g.backward ()) he),
    fun he => h.2.1 ((hi _ _ _ _ (g.preserves () () x y)).mp he),
    fun he => h.2.2 ((hi _ _ _ _ (g.preserves () () y x)).mp he)⟩

def positiveMove (hi : Invariant P A) (g : Relabelling A) (e : Positive P) : Positive P :=
  ⟨(g.forward () e.val.1,g.forward () e.val.2),(hi _ _ _ _ (g.preserves () () _ _)).mpr e.property⟩

private theorem move_invariant (hi : Invariant P A) (g : Relabelling A) {e d : Positive P} (h : Move P e d) :
    Move P (positiveMove hi g e) (positiveMove hi g d) :=
  h.elim (fun h => Or.inl ⟨congrArg (g.forward ()) h.1,incomp_relabel hi g h.2⟩)
    (fun h => Or.inr ⟨congrArg (g.forward ()) h.1,incomp_relabel hi g h.2⟩)

def toPositive (hle : ∀ a b, col A a b = p → P a b) (e : Orb A p) : Positive P := ⟨e.val,hle _ _ e.property⟩

private theorem moveCut_invariant (hi : Invariant P A) (hle : ∀ a b, col A a b = p → P a b) :
    OrbInvariant ((moveCut P).comap (toPositive hle)) := by
  intro g e d h
  change (moveCut P).r (toPositive hle e) (toPositive hle d) at h
  obtain ⟨n,w⟩ := h
  exact ⟨n,w.map (positiveMove hi g) (fun _ _ => move_invariant hi g)⟩

/-- Both kinds of incomparable endpoint moves, together with the ability
    to move a third point over the other two, yield nontrivial slices on
    both sides of the actual orbital. Hence all its positive edges are
    connected by positive endpoint moves. -/
theorem endpoint_connected [Countable α] [∀ s t, Finite (A.Colour s t)]
    (hn : ∀ I : Unit → Type v, TriangleNormal A I)
    (hh : ∀ I : Unit → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hp : Primitive A) (hs : Strict P) (hi : Invariant P A)
    (hle : ∀ a b, col A a b = p → P a b)
    (gen : ∀ a b, P a b → ∃ n, Directed (fun a b => col A a b = p) a n b)
    (he : ∃ a b, P a b) (hnt : ∃ a b, Incomp P a b)
    (fresh : ∀ a b c : α, b ≠ a → b ≠ c → ∃ g : Relabelling A,
      g.forward () a = a ∧ g.forward () c = c ∧ g.forward () b ≠ b) :
    ∀ e d : Orb A p, ∃ n, Directed (Move P) (toPositive hle e) n (toPositive hle d) := by
  let K := (moveCut P).comap (toPositive hle)
  obtain ⟨a,b,c,hab,hac,hbc⟩ := head_move_exists hs hle gen (up_fork hn hh hno hp hs hi he hnt)
  obtain ⟨g,ga,gc,gb⟩ := fresh a b c (strict_ne hs (hle a b hab)).symm hbc.1
  have hab' : col A a (g.forward () b) = p := by
    exact ((g.preserves () () a b).trans hab) |> fun h => by rwa [ga] at h
  let e : Orb A p := ⟨(a,b),hab⟩
  let e' : Orb A p := ⟨(a,g.forward () b),hab'⟩
  let m : Positive P := ⟨(a,c),hac⟩
  have h₁ : Move P (toPositive hle e) m := Or.inl ⟨rfl,hbc⟩
  have h₂ : Move P (toPositive hle e') m := by
    apply Or.inl; refine ⟨rfl,?_⟩
    have h := incomp_relabel hi g hbc
    rwa [gc] at h
  have hr : K.r e e' := ⟨2,.cons h₁ (.edge (move_symm h₂))⟩
  obtain ⟨x,y,z,hxy,hzy,hxz⟩ := tail_move_exists hs hle gen (down_fork hn hh hno hp hs hi he hnt)
  obtain ⟨g',gy,gz,gx⟩ := fresh y x z (strict_ne hs (hle x y hxy)) hxz.1
  have hxy' : col A (g'.forward () x) y = p := by
    exact ((g'.preserves () () x y).trans hxy) |> fun h => by rwa [gy] at h
  let d : Orb A p := ⟨(x,y),hxy⟩
  let d' : Orb A p := ⟨(g'.forward () x,y),hxy'⟩
  let m' : Positive P := ⟨(z,y),hzy⟩
  have h₃ : Move P (toPositive hle d) m' := Or.inr ⟨rfl,hxz⟩
  have h₄ : Move P (toPositive hle d') m' := by
    apply Or.inr; refine ⟨rfl,?_⟩
    have h := incomp_relabel hi g' hxz
    rwa [gz] at h
  have hl : K.r d d' := ⟨2,.cons h₃ (.edge (move_symm h₄))⟩
  exact orbital_equivalence_full hn hh hno hp K (moveCut_invariant hi hle)
    ⟨y,x,g'.forward () x,hxy,hxy',gx.symm,hl⟩ ⟨a,b,g.forward () b,hab,hab',gb.symm,hr⟩

end EndpointMoves


section NativeMoves
variable [Countable α] [Infinite α] [∀ s t, Finite (A.Colour s t)]

/-- In an infinite primitive sort the equality cut is top, so the actual
    fresh-owner theorem gives fresh real points over two real anchors. -/
theorem fresh_over_two (hn : ∀ I : Unit → Type v, TriangleNormal A I)
    (hh : ∀ I : Unit → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)) (hp : Primitive A)
    (a b c : α) (hba : b ≠ a) (hbc : b ≠ c) : ∃ g : Relabelling A,
      g.forward () a = a ∧ g.forward () c = c ∧ g.forward () b ≠ b := by
  let E : Setoid α := Setoid.ker id
  have hE : ColourInvariant (col A) E := by
    intro x y z t he
    change x = y ↔ z = t
    rw [← A.identity_iff () x y,← A.identity_iff () z t]
    exact Iff.of_eq (congrArg (fun q => q = A.identity ()) he)
  have hproper : TopCuts.Proper E := ⟨b,a,hba⟩
  have ht : TopCuts.IsTop A () E := by
    refine ⟨hE,hproper,?_⟩
    intro F hF hprop x y he
    change x = y
    by_contra hne
    obtain ⟨z,t,hzt⟩ := hprop
    exact hzt (hp F hF ⟨x,y,he,hne⟩ z t)
  let frame (i : Bool) : α := if i then c else a
  let bad : List (α × Quotient E) := [(b,Quotient.mk E b)]
  have outside : ∀ p ∈ bad, ∀ j, ¬ E.r (frame j) p.1 := by
    intro p hp j
    have he : p = (b,Quotient.mk E b) := by simpa [bad] using hp
    subst p
    change ¬ frame j = b
    cases j
    · exact hba.symm
    · exact hbc.symm
  obtain ⟨g,hg,havoid⟩ := SelfOwnerFreshness.avoid_owners (A := A) (s := ()) hn hh hno E hE
    (TopCuts.top_above_floor ht) hproper frame bad outside
  refine ⟨g,hg false,hg true,?_⟩
  intro he
  exact havoid (b,Quotient.mk E b) (by simp [bad]) (congrArg (Quotient.mk E) he)

/-- All positive generating-colour edges are connected by endpoint moves,
    now with no separate strong-amalgamation hypothesis. -/
theorem native_endpoint_connected {P : α → α → Prop}
    (hn : ∀ I : Unit → Type v, TriangleNormal A I)
    (hh : ∀ I : Unit → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hp : Primitive A) (hs : Strict P) (hi : Invariant P A)
    (hle : ∀ a b, col A a b = p → P a b)
    (gen : ∀ a b, P a b → ∃ n, Directed (fun a b => col A a b = p) a n b)
    (he : ∃ a b, P a b) (hnt : ∃ a b, Incomp P a b) :
    ∀ e d : Orb A p, ∃ n, Directed (Move P) (toPositive hle e) n (toPositive hle d) :=
  endpoint_connected hn hh hno hp hs hi hle gen he hnt (fresh_over_two hn hh hno hp)

end NativeMoves

/-- Positive transitive closure of a single actual colour. -/
def closure (p : A.Colour () ()) (x y : α) : Prop :=
  ∃ n, 0 < n ∧ Directed (fun a b => col A a b = p) x n y

theorem closure_edge {x y : α} (h : col A x y = p) : closure p x y := ⟨1,by omega,.edge h⟩

theorem closure_le {P : α → α → Prop} (hs : Strict P) (hle : ∀ a b, col A a b = p → P a b) :
    ∀ a b, closure p a b → P a b := by
  rintro a b ⟨n,hn,w⟩
  cases w with
  | nil => omega
  | @cons x u y n h w =>
    rcases weak_of_walk hs hle w with rfl|hw
    · exact hle _ _ h
    · exact hs.trans (hle _ _ h) hw

theorem closure_strict {P : α → α → Prop} (hs : Strict P) (hle : ∀ a b, col A a b = p → P a b) :
    Strict (closure p) := by
  refine ⟨fun a h => hs.irrefl a (closure_le hs hle a a h),?_⟩
  rintro a b c ⟨n,hn,w⟩ ⟨m,hm,w'⟩
  exact ⟨n+m,by omega,w.append w'⟩

theorem closure_invariant (hh : (full A).EdgeTransitive) : Invariant (closure p) A := by
  have move (a b c d : α) (he : col A a b = col A c d) (h : closure p a b) : closure p c d := by
    obtain ⟨g,_,hg⟩ := hh () () (a,b) (c,d) he
    obtain ⟨n,hn,w⟩ := h
    have hw := w.map (R' := fun a b => col A a b = p) (g.forward ()) (fun x y h => (g.preserves () () x y).trans h)
    have ha : g.forward () a = c := congrArg Prod.fst hg
    have hb : g.forward () b = d := congrArg Prod.snd hg
    exact ⟨n,hn,by rwa [ha,hb] at hw⟩
  intro a b c d he
  exact ⟨move a b c d he,move c d a b he.symm⟩

/-- From any nonempty nontotal invariant strict partial order one may
    choose a single realized generating colour, with positive transitive
    closure still strict, nontotal and invariant. -/
theorem closure_choice {P : α → α → Prop} (hs : Strict P) (hi : Invariant P A)
    (hh : (full A).EdgeTransitive) (he : ∃ a b, P a b) (hnt : ∃ a b, Incomp P a b) :
    ∃ p : A.Colour () (), SelfSquares.Occurs (s := ()) p ∧ Strict (closure p) ∧
      Invariant (closure p) A ∧ (∃ a b, Incomp (closure p) a b) := by
  obtain ⟨x,y,hxy⟩ := he
  let q := col A x y
  have hle (a b : α) (h : col A a b = q) : P a b := (hi _ _ _ _ h).mpr hxy
  obtain ⟨a,b,hab⟩ := hnt
  exact ⟨q,⟨x,y,rfl⟩,closure_strict hs hle,closure_invariant hh,a,b,hab.1,
    fun h => hab.2.1 (closure_le hs hle a b h),fun h => hab.2.2 (closure_le hs hle b a h)⟩

end NspFormalization.PrimitiveForks
