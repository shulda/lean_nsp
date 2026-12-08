import NspFormalization.SafeBandRetainedTransfer
import NspFormalization.SafeBandComparisonAges
import NspFormalization.SiteCyclicDiagram

set_option maxHeartbeats 1500000

namespace NspFormalization.SafeBandTiedCycle
open SiteCyclicDiagram OrderPlacement OrderPlacement.LocalOrder
open TwoBlockRepair ComponentRepair SafeBandProfiles ExteriorProfiles
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {σ : Bool → S}

section Cycle
variable (u v' u' v'' : Site X σ)

/-- The two increasing pairs use one actual pair diagram; the long pair
    uses the other actual diagram, with the opposite orientation. -/
def cycleLabel (i j : Fin 3) (a b : Bool) : A.Colour (σ a) (σ b) :=
  if i = j then Read A u u a b
  else if i = 0 ∧ j = 2 then Read A v'' u' a b
  else if i = 2 ∧ j = 0 then Read A u' v'' a b
  else if i < j then Read A u v' a b else Read A v' u a b

private theorem cases3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

theorem cycleLabel_conv (i j : Fin 3) (a b : Bool) :
    cycleLabel (A := A) u v' u' v'' j i b a =
      A.converse (σ a) (σ b) (cycleLabel u v' u' v'' i j a b) := by
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
    exact A.colour_converse _ _ _ _

variable (hv : ∀ a b, Read A v' v' a b = Read A u u a b)
variable (hu' : ∀ a b, Read A u' u' a b = Read A u u a b)
variable (hv'' : ∀ a b, Read A v'' v'' a b = Read A u u a b)
variable (htri : ∀ a b c, Triangle A (σ a) (σ b) (σ c)
  (Read A u v' a b) (Read A u v' b c) (Read A v'' u' a c))

include hv hu' hv'' htri in
theorem cycleLabel_triangle (i j k : Fin 3) (a b c : Bool) :
    Triangle A (σ a) (σ b) (σ c) (cycleLabel (A := A) u v' u' v'' i j a b)
      (cycleLabel u v' u' v'' j k b c) (cycleLabel u v' u' v'' i k a c) := by
  let T (i j k : Fin 3) (a b c : Bool) :=
    Triangle A (σ a) (σ b) (σ c) (cycleLabel (A := A) u v' u' v'' i j a b)
      (cycleLabel u v' u' v'' j k b c) (cycleLabel u v' u' v'' i k a c)
  have swap₁ {i j k a b c} (h : T i j k a b c) : T j i k b a c := by
    dsimp only [T] at *
    rw [cycleLabel_conv u v' u' v'' i j a b]
    exact h.swap12
  have swap₂ {i j k a b c} (h : T i j k a b c) : T i k j a c b := by
    dsimp only [T] at *
    rw [cycleLabel_conv u v' u' v'' j k b c]
    exact h.swap23
  have sorted (i j k : Fin 3) (hij : i ≤ j) (hjk : j ≤ k) (a b c : Bool) : T i j k a b c := by
    have aaa : Triangle A (σ a) (σ b) (σ c) (Read A u u a b) (Read A u u b c) (Read A u u a c) :=
      ⟨u a,u b,u c,rfl,rfl,rfl⟩
    have aab : Triangle A (σ a) (σ b) (σ c) (Read A u u a b) (Read A u v' b c) (Read A u v' a c) :=
      ⟨u a,u b,v' c,rfl,rfl,rfl⟩
    have abb : Triangle A (σ a) (σ b) (σ c) (Read A u v' a b) (Read A u u b c) (Read A u v' a c) :=
      ⟨u a,v' b,v' c,rfl,hv b c,rfl⟩
    have ccd : Triangle A (σ a) (σ b) (σ c) (Read A u u a b) (Read A v'' u' b c) (Read A v'' u' a c) :=
      ⟨v'' a,v'' b,u' c,hv'' a b,rfl,rfl⟩
    have cdd : Triangle A (σ a) (σ b) (σ c) (Read A v'' u' a b) (Read A u u b c) (Read A v'' u' a c) :=
      ⟨v'' a,u' b,u' c,rfl,hu' b c,rfl⟩
    rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
      rcases cases3 k with rfl|rfl|rfl
    all_goals first | exact aaa | exact aab | exact abb | exact ccd | exact cdd | exact htri a b c | omega
  change T i j k a b c
  rcases le_total i j with hij|hji
  · rcases le_total j k with hjk|hkj
    · exact sorted _ _ _ hij hjk _ _ _
    · rcases le_total i k with hik|hki
      · exact swap₂ (sorted _ _ _ hik hkj _ _ _)
      · exact swap₂ (swap₁ (sorted _ _ _ hki hij _ _ _))
  · rcases le_total i k with hik|hki
    · exact swap₁ (sorted _ _ _ hji hik _ _ _)
    · rcases le_total j k with hjk|hkj
      · exact swap₁ (swap₂ (sorted _ _ _ hjk hki _ _ _))
      · exact swap₁ (swap₂ (swap₁ (sorted _ _ _ hkj hji _ _ _)))

def cycleLabels : Labels A (Slots.{v} σ 3) := by
  intro s t x y
  rcases x with ⟨⟨⟨i,a⟩,ha⟩⟩; rcases y with ⟨⟨⟨j,b⟩,hb⟩⟩
  subst s; subst t
  exact cycleLabel u v' u' v'' i j a b

include hv hu' hv'' htri in
theorem cycle_admissible : Admissible A (cycleLabels u v' u' v'') := by
  constructor
  · rintro s ⟨⟨⟨i,a⟩,ha⟩⟩; subst s
    change cycleLabel (A := A) u v' u' v'' i i a a = A.identity (σ a)
    simpa [cycleLabel] using (A.identity_iff _ _ _).mpr (show u a = u a from rfl)
  · rintro s t ⟨⟨⟨i,a⟩,ha⟩⟩ ⟨⟨⟨j,b⟩,hb⟩⟩; subst s; subst t
    exact cycleLabel_conv u v' u' v'' i j a b
  · rintro s t r ⟨⟨⟨i,a⟩,ha⟩⟩ ⟨⟨⟨j,b⟩,hb⟩⟩ ⟨⟨⟨k,c⟩,hc⟩⟩; subst s; subst t; subst r
    exact cycleLabel_triangle u v' u' v'' hv hu' hv'' htri i j k a b c

include hv hu' hv'' htri in
theorem cycle_realize (hn : ∀ F : S → Type v, TriangleNormal A F) :
    ∃ z : Fin 3 → Site X σ, ∀ i j a b, Read A (z i) (z j) a b = cycleLabel u v' u' v'' i j a b := by
  obtain ⟨f,hf⟩ := (cycle_admissible u v' u' v'' hv hu' hv'' htri).realize (slots_finite σ 3) (hn _)
  exact ⟨fun i a => f (σ a) (slot σ i a),fun i j a b => hf _ _ (slot σ i a) (slot σ j b)⟩

end Cycle
end NspFormalization.SafeBandTiedCycle
namespace NspFormalization.SafeBandTiedCycle
open SiteCyclicDiagram OrderPlacement OrderPlacement.LocalOrder
open TwoBlockRepair ComponentRepair SafeBandProfiles ExteriorProfiles SafeComponentIndependence SafeNativeRowCompiler
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {σ : Bool → S}
variable {J : S → Type v} {g : Assignment J X} {Q : Type v} [LinearOrder Q]
variable (L : LocalOrder A g Q) (D : DomainReader L)

/-- The two occurrences of a site are kept even when their sorts coincide. -/
abbrev Block (σ : Bool → S) (s : S) := ULift.{v} {a : Bool // σ a = s}

def blockAssign (u : Site X σ) : Assignment (Block σ) X := by
  intro s ⟨⟨a,ha⟩⟩
  subst s
  exact u a

def blockSlot (a : Bool) : Block σ (σ a) := ⟨⟨a,rfl⟩⟩

theorem blockFinite (σ : Bool → S) : FiniteFamily (Block.{v} σ) := by
  classical
  refine ⟨[⟨σ false,blockSlot false⟩,⟨σ true,blockSlot true⟩],?_⟩
  rintro ⟨s,⟨⟨a,ha⟩⟩⟩
  subst s
  cases a <;> simp [blockSlot]

/-- The real two-site diagram is a pair of finite tied blocks. -/
def blockPair (u v' : Site X σ)
    (hu : ∀ a, L.Domain (σ a) (u a)) (hv : ∀ a, L.Domain (σ a) (v' a))
    (hut : ∀ a, L.value (σ a) (u a) = L.value (σ false) (u false))
    (hvt : ∀ a, L.value (σ a) (v' a) = L.value (σ false) (v' false))
    (hne : L.value (σ false) (u false) ≠ L.value (σ false) (v' false)) :
    BlockPair L (exteriorRule L D) () (fun _ => PEmpty) (Block σ) (Block σ) where
  frame := fun _ x => PEmpty.elim x
  left := blockAssign u
  right := blockAssign v'
  frameFinite := ⟨[],by rintro ⟨_,x⟩; exact PEmpty.elim x⟩
  leftFinite := blockFinite σ
  rightFinite := blockFinite σ
  leftNonempty := ⟨⟨σ false,blockSlot false⟩⟩
  rightNonempty := ⟨⟨σ false,blockSlot false⟩⟩
  leftValue := L.value (σ false) (u false)
  rightValue := L.value (σ false) (v' false)
  distinct := hne
  leftDom := by rintro s ⟨⟨a,ha⟩⟩; subst s; exact hu a
  rightDom := by rintro s ⟨⟨a,ha⟩⟩; subst s; exact hv a
  leftSame := by rintro s ⟨⟨a,ha⟩⟩; subst s; exact hut a
  rightSame := by rintro s ⟨⟨a,ha⟩⟩; subst s; exact hvt a
  exterior := fun _ x => PEmpty.elim x
  outside_iff := by
    rintro s t r ⟨⟨a,ha⟩⟩ ⟨⟨b,hb⟩⟩ z
    subst s; subst t
    exact exactOutside L D _ _ _ (u a) (v' b) z (hu a) (hv b)
      (by rw [hut a,hvt b]; exact hne)

variable [Finite S] [∀ s t, Finite (A.Colour s t)]
variable [DenselyOrdered Q] [NoMinOrder Q] [NoMaxOrder Q]

/-- Move a whole tied site, simultaneously retaining every old maximal
    cross profile. The two roles are moved by the same real automorphism. -/
theorem signed_pair {ref : S} (G : Geometry L ref)
    (normal : ∀ F : S → Type v, TriangleNormal A F)
    (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (u v' : Site X σ)
    (hu : ∀ a, L.Domain (σ a) (u a)) (hv : ∀ a, L.Domain (σ a) (v' a))
    (hut : ∀ a, L.value (σ a) (u a) = L.value (σ false) (u false))
    (hvt : ∀ a, L.value (σ a) (v' a) = L.value (σ false) (v' false))
    (hne : L.value (σ false) (u false) ≠ L.value (σ false) (v' false))
    (hm : ∀ a b, BlockPair.Maximal (C := L) (R := exteriorRule L D) (level := ()) (Read A u v' a b))
    (forward : Bool) :
    ∃ w : Site X σ,
      (∀ a, L.Domain (σ a) (w a)) ∧
      (∀ a, L.value (σ a) (w a) = L.value (σ false) (w false)) ∧
      (∀ a b, Read A w w a b = Read A u u a b) ∧
      (∀ a b, Side forward (L.value (σ a) (w a)) (L.value (σ b) (v' b))) ∧
      ∀ a b, (exteriorRule L D).Includes () (Read A u v' a b) (Read A w v' a b) ∧
        (exteriorRule L D).Includes () (Read A w v' a b) (Read A u v' a b) ∧
        BlockPair.Maximal (C := L) (R := exteriorRule L D) (level := ()) (Read A w v' a b) := by
  let B := blockPair L D u v' hu hv hut hvt hne
  obtain ⟨m,hr⟩ := B.change_sign forward normal hom G.link G.triangles G.colour G.forward G.menu G.dense
  let w : Site X σ := fun a => m.forward (σ a) (u a)
  have hd (a : Bool) : L.Domain (σ a) (w a) := hr.2.1 (σ a) (blockSlot a)
  obtain ⟨val,hval,hside⟩ := hr.2.2.1
  have hw (a : Bool) : L.value (σ a) (w a) = val := hval (σ a) (blockSlot a)
  have hs (a b : Bool) : Side forward (L.value (σ a) (w a)) (L.value (σ b) (v' b)) := by
    rw [hw a,hvt b]
    exact hside
  refine ⟨w,hd,fun a => (hw a).trans (hw false).symm,fun a b => m.preserves _ _ _ _,hs,?_⟩
  intro a b
  have hi : (exteriorRule L D).Includes () (Read A u v' a b) (Read A w v' a b) :=
    hr.2.2.2.2 (σ a) (σ b) (blockSlot a) (blockSlot b)
  have hsign : SignRealized L forward (Read A w v' a b) := ⟨w a,v' b,hd a,hv b,hs a b,rfl⟩
  have hj := hm a b _ ⟨forward,hsign⟩ hi
  exact ⟨hi,hj,fun d hd' hd'' => (exteriorRule L D).includes_trans ()
    (hm a b d hd' ((exteriorRule L D).includes_trans () hi hd'')) hi⟩

end NspFormalization.SafeBandTiedCycle
namespace NspFormalization.SafeBandTiedCycle
open SiteCyclicDiagram OrderPlacement OrderPlacement.LocalOrder
open TwoBlockRepair ComponentRepair SafeBandProfiles ExteriorProfiles SafeComponentIndependence SafeNativeRowCompiler
open AgeExtensionSchedule TopSlice BinaryExtraction SafeBandCorrespondence SafeBandProjectedAP
open SafeBandProjectedAge SafeBandListReduction SafeBandComparisonAges SafeBandRecurrence Cslib.Complexity
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y T : Type v} {C : Chart A Y} {n : T → Nat}
variable (P : Scheme S n) (H : Atlas C T)
attribute [local instance] Atlas.order

/-- A tied pair in a chart has no hidden colour at any chart. -/
theorem tied_visible {k : T × Y} {s t : S} {x : X s} {y : X t} {l m : T → Nat}
    (hx : (H.chart k.1 k.2).Domain s x)
    (he : (H.chart k.1 k.2).value s x = (H.chart k.1 k.2).value t y) :
    ¬ ∃ j, H.HiddenAt j l m x y := by
  rintro ⟨j,hj⟩
  have hjk : j = k := let e := H.same_chart hj.1 hx; Prod.ext e.1 e.2
  subst j
  exact hj.2.2.1 he

/-- Maximality and the projected label depend only on the actual fine
    colour, with the two copied tags fixed. -/
theorem transfer_label (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    {c d : Copy P} {x x' : X c.1} {y y' : X d.1}
    (hm : PairMaximal H (copyLabels P c) (copyLabels P d) x y)
    (he : A.colour c.1 d.1 x' y' = A.colour c.1 d.1 x y) :
    PairMaximal H (copyLabels P c) (copyLabels P d) x' y' ∧
      H.project (copyLabels P c) (copyLabels P d) x' y' =
        H.project (copyLabels P c) (copyLabels P d) x y := by
  obtain ⟨a,_,ha⟩ := full_edge_transitive hom c.1 d.1 (x,y) (x',y') he.symm
  have hx : a.forward c.1 x = x' := congrArg Prod.fst ha
  have hy : a.forward d.1 y = y' := congrArg Prod.snd ha
  rw [← hx,← hy]
  exact ⟨pair_maximal_move H hom a hm,project_move H a hom _ _ _ _⟩

variable [Finite S] [∀ s t, Finite (A.Colour s t)] [DecidableEq S] [∀ s, Countable (X s)]
variable (G : AtlasGeometry H)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (M : Model.{0,v,0} (copyLanguage P A))
variable (B : OneBand P H) {σ : Bool → Copy P}

include G normal hom nonhard in
/-- Close the projected two-site diagram of two distinct tied blocks in
    one band. Both signs are obtained by whole-block repair; the long
    fine triangle uses the opposite sign, not an impossible fine cycle. -/
theorem tied_cycle (ha : ExactAge P H M) (hs : ∀ a, B.active (σ a)) (q : Y)
    (u v' : Site X (fun a => (σ a).1))
    (hu : ∀ a, (H.chart B.typ q).Domain (σ a).1 (u a))
    (hv : ∀ a, (H.chart B.typ q).Domain (σ a).1 (v' a))
    (hut : ∀ a, (H.chart B.typ q).value (σ a).1 (u a) = (H.chart B.typ q).value (σ false).1 (u false))
    (hvt : ∀ a, (H.chart B.typ q).value (σ a).1 (v' a) = (H.chart B.typ q).value (σ false).1 (v' false))
    (hne : (H.chart B.typ q).value (σ false).1 (u false) ≠ (H.chart B.typ q).value (σ false).1 (v' false))
    (hwithin : ∀ a b, Read A v' v' a b = Read A u u a b)
    (hm : ∀ a b, PairMaximal H (copyLabels P (σ a)) (copyLabels P (σ b)) (u a) (v' b)) :
    ∃ z : Fin 3 → Site M.Point σ,
      (∀ i a b, Read M.palette (z i) (z i) a b =
        H.project (copyLabels P (σ a)) (copyLabels P (σ b)) (u a) (u b)) ∧
      (∀ a b, Read M.palette (z 0) (z 1) a b =
        H.project (copyLabels P (σ a)) (copyLabels P (σ b)) (u a) (v' b)) ∧
      (∀ a b, Read M.palette (z 1) (z 2) a b =
        H.project (copyLabels P (σ a)) (copyLabels P (σ b)) (u a) (v' b)) ∧
      (∀ a b, Read M.palette (z 2) (z 0) a b =
        H.project (copyLabels P (σ a)) (copyLabels P (σ b)) (u a) (v' b)) := by
  let L := H.chart B.typ q
  let D := H.reader B.typ q
  let R := exteriorRule L D
  let g := G.geo B.typ q
  let : DenselyOrdered (H.Value B.typ q) := G.dense B.typ q
  let : NoMinOrder (H.Value B.typ q) := G.noMin B.typ q
  let : NoMaxOrder (H.Value B.typ q) := G.noMax B.typ q
  let : Nonempty (H.Value B.typ q) := G.nonempty B.typ q
  have hidden (a b : Bool) {x : X (σ a).1} {y : X (σ b).1}
      (hx : L.Domain _ x) (hy : L.Domain _ y) (hd : L.value _ x ≠ L.value _ y) :
      H.HiddenAt (B.typ,q) (copyLabels P (σ a)) (copyLabels P (σ b)) x y :=
    ⟨hx,hy,hd,(B.label_eq _ (hs a)).trans (B.label_eq _ (hs b)).symm⟩
  have ho (a b : Bool) : H.HiddenAt (B.typ,q) (copyLabels P (σ a)) (copyLabels P (σ b)) (u a) (v' b) :=
    hidden a b (hu a) (hv b) (by rw [hut a,hvt b]; exact hne)
  have hmax (a b : Bool) : BlockPair.Maximal (C := L) (R := R) (level := ()) (Read A u v' a b) :=
    hm a b _ (ho a b)
  obtain ⟨up,hup,hutp,hiup,hsp,hpp⟩ := signed_pair L D g normal hom u v' hu hv hut hvt hne hmax true
  obtain ⟨dn,hdn,hdnt,hidn,hsn,hpn⟩ := signed_pair L D g normal hom u v' hu hv hut hvt hne hmax false
  have hp (a b : Bool) : H.HiddenAt (B.typ,q) (copyLabels P (σ a)) (copyLabels P (σ b)) (up a) (v' b) :=
    hidden a b (hup a) (hv b) (ne_of_lt (hsp a b))
  have hn (a b : Bool) : H.HiddenAt (B.typ,q) (copyLabels P (σ a)) (copyLabels P (σ b)) (dn a) (v' b) :=
    hidden a b (hdn a) (hv b) (ne_of_gt (hsn a b))
  have max_at (a b : Bool) {x : X (σ a).1} {y : X (σ b).1}
      (hh : H.HiddenAt (B.typ,q) (copyLabels P (σ a)) (copyLabels P (σ b)) x y)
      (h : BlockPair.Maximal (C := L) (R := R) (level := ()) (A.colour _ _ x y)) :
      PairMaximal H (copyLabels P (σ a)) (copyLabels P (σ b)) x y := by
    intro j hj
    have he := H.hidden_unique hj hh
    subst j
    exact h
  have hmp (a b : Bool) := max_at a b (hp a b) (hpp a b).2.2
  have hmn (a b : Bool) := max_at a b (hn a b) (hpn a b).2.2
  have hmu (a b : Bool) : PairMaximal H (copyLabels P (σ a)) (copyLabels P (σ b)) (u a) (u b) := by
    intro k hk
    exact (tied_visible H (k := (B.typ,q)) (hu a) ((hut a).trans (hut b).symm) ⟨k,hk⟩).elim
  have hmpu (a b : Bool) := (transfer_label P H hom (hmu a b) (hiup a b)).1
  have proj_sign (a b : Bool) {x : X (σ a).1}
      (hh : H.HiddenAt (B.typ,q) (copyLabels P (σ a)) (copyLabels P (σ b)) x (v' b))
      (hi : R.Includes () (Read A u v' a b) (A.colour _ _ x (v' b)))
      (hj : R.Includes () (A.colour _ _ x (v' b)) (Read A u v' a b)) :
      H.project (copyLabels P (σ a)) (copyLabels P (σ b)) x (v' b) =
        H.project (copyLabels P (σ a)) (copyLabels P (σ b)) (u a) (v' b) := by
    rw [H.project_hidden hh,H.project_hidden (ho a b)]
    congr 1
    ext e
    exact ⟨hj e,hi e⟩
  have hprp (a b : Bool) := proj_sign a b (hp a b) (hpp a b).1 (hpp a b).2.1
  have hprn (a b : Bool) := proj_sign a b (hn a b) (hpn a b).1 (hpn a b).2.1
  have hf := freedom_of_nonhard L D g normal hom nonhard (G.frameFinite B.typ q)
  have htri (a b c : Bool) : Triangle A (σ a).1 (σ b).1 (σ c).1
      (Read A up v' a b) (Read A up v' b c) (Read A v' dn a c) :=
    hf _ _ _ _ _ _ ⟨_,_,hup a,hv b,hsp a b,rfl⟩ ⟨_,_,hup b,hv c,hsp b c,rfl⟩
      ⟨_,_,hv a,hdn c,hsn c a,rfl⟩
  obtain ⟨w,hw⟩ := cycle_realize up v' dn v' (fun a b => (hwithin a b).trans (hiup a b).symm)
    (fun a b => (hidn a b).trans (hiup a b).symm) (fun a b => (hwithin a b).trans (hiup a b).symm)
    htri normal
  have hmw (i j : Fin 3) (a b : Bool) : PairMaximal H (copyLabels P (σ a)) (copyLabels P (σ b)) (w i a) (w j b) := by
    have he := hw i j a b
    rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl
    all_goals first
      | exact (transfer_label P H hom (hmpu a b) he).1
      | exact (transfer_label P H hom (hmp a b) he).1
      | exact (transfer_label P H hom (hmn a b) he).1
      | exact (transfer_label P H hom (pairMaximal_symm H (hmp b a)) he).1
      | exact (transfer_label P H hom (pairMaximal_symm H (hmn b a)) he).1
  let f : Lift (X := X) P (Slots.{v} σ 3) := by
    intro c ⟨⟨⟨i,a⟩,he⟩⟩; subst c
    exact w i a
  have hg : Valid P H f ∧ Maximal P H f := (good_iff P H f).mpr (by
    rintro c d ⟨⟨⟨i,a⟩,he⟩⟩ ⟨⟨⟨j,b⟩,he'⟩⟩
    subst c; subst d
    exact ⟨supported_pair_valid P H B hom (hs a) (hs b) _ _,hmw i j a b⟩)
  obtain ⟨r,hr⟩ := realize_assignment P H M ha (slots_finite σ 3) f hg.1 hg.2
  let z (i : Fin 3) (a : Bool) := r (σ a) (slot σ i a)
  have hread (i j : Fin 3) (a b : Bool) : Read M.palette (z i) (z j) a b =
      H.project (copyLabels P (σ a)) (copyLabels P (σ b)) (w i a) (w j b) :=
    hr _ _ (slot σ i a) (slot σ j b)
  refine ⟨z,?_,?_,?_,?_⟩
  · intro i a b
    rw [hread]
    have he : Read A (w i) (w i) a b = Read A u u a b := by
      rw [hw]; simpa [cycleLabel] using hiup a b
    exact (transfer_label P H hom (hmu a b) he).2
  · intro a b
    rw [hread]
    exact ((transfer_label P H hom (hmp a b) (hw 0 1 a b)).2).trans (hprp a b)
  · intro a b
    rw [hread]
    exact ((transfer_label P H hom (hmp a b) (hw 1 2 a b)).2).trans (hprp a b)
  · intro a b
    rw [hread]
    exact ((transfer_label P H hom (hmn a b) (hw 2 0 a b)).2).trans (hprn a b)

end NspFormalization.SafeBandTiedCycle
namespace NspFormalization.SafeBandTiedCycle
open SiteCyclicDiagram NativeSiteRecurrence SiteReturnRamsey AlternatingWalks DirectedWalks
open AgeExtensionSchedule TopSlice BinaryExtraction SafeBandCorrespondence SafeBandProjectedAP
open SafeBandProjectedAge SafeBandListReduction SafeBandComparisonAges SafeBandComparisonLists
open SafeBandRetainedTransfer SafeBandComparisonReturns Cslib.Complexity
open OrderPlacement OrderPlacement.LocalOrder
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y T : Type v} {C : Chart A Y} {n : T → Nat}
variable (P : Scheme S n) (H : Atlas C T)
variable (M N : Model.{0,v,0} (copyLanguage P A))
attribute [local instance] Atlas.order
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (G : AtlasGeometry H)
variable (normal : ∀ F : S → Type v, TriangleNormal A F)
variable (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (haM : ExactAge P H M)
local instance sortFinite : Finite (Copy P) := copy_finite P
local instance paletteFinite (Q : Model.{0,v,0} (copyLanguage P A)) (c d : Copy P) : Finite (Q.palette.Colour c d) := projected_finite c.1 d.1
variable (hM : ¬ NPHard (StandardNetwork.encoding M.palette) (StandardNetwork.problem M.palette))
variable (hret : RetainedRecurrent P H)
variable (hc : OrderCoherent H)
variable (B : OneBand P H) {σ : Bool → Copy P} {u : Site M.Point σ}

include G normal hom nonhard haM hM hret hc in
/-- The tied site case needs only one pair of sites. The exact lift either
    has no hidden pair or supplies two tied blocks at one actual parent. -/
theorem tied_pair_return (haN : ExactVisibleAge P H B N)
    (count : Countable (Sigma N.Point)) (hh : ∀ F : Copy P → Type v, ExtendsFiniteIsomorphisms N.palette F)
    (hs : ∀ a, B.active (σ a))
    (htie : ∀ a b, ParentRead P H (σ a) (σ b) (Read M.palette u u a b))
    (hvis : ∀ a b, ∃ p : A.Colour (σ a).1 (σ b).1, Read M.palette u u a b = Sum.inl p)
    (x y : FixedSite M.palette u) :
    SiteReturnRamsey.Returns (Orbital (record (A := M.palette) (u := u)) (record x y)) := by
  let z (i : Fin 2) : Site M.Point σ := if i = 0 then x.val else y.val
  have hwithin (i : Fin 2) (a b : Bool) : Read M.palette (z i) (z i) a b = Read M.palette u u a b := by
    unfold z; split <;> first | exact x.property a b | exact y.property a b
  obtain ⟨f,hv,hm,hf⟩ := lift_assignment P H M haM (slots_finite σ 2) (siteDisplay z)
  let w (i : Fin 2) (a : Bool) := f (σ a) (slot σ i a)
  have he (i j : Fin 2) (a b : Bool) : H.project (copyLabels P (σ a)) (copyLabels P (σ b)) (w i a) (w j b) =
      Read M.palette (z i) (z j) a b := hf _ _ (slot σ i a) (slot σ j b)
  have hmax (i j : Fin 2) (a b : Bool) : PairMaximal H (copyLabels P (σ a)) (copyLabels P (σ b)) (w i a) (w j b) :=
    ((good_iff P H f).mp ⟨hv,hm⟩ _ _ (slot σ i a) (slot σ j b)).2
  have hparent (i : Fin 2) (a b : Bool) : SameParent C (w i a) (w i b) :=
    (parent_read P H hom ((he i i a b).trans (hwithin i a b))).mp (htie a b)
  have hself (i : Fin 2) (a b : Bool) : ¬ ∃ k, H.HiddenAt k (copyLabels P (σ a)) (copyLabels P (σ b)) (w i a) (w i b) := by
    obtain ⟨p,hp⟩ := hvis a b
    exact (SafeBandRecurrence.visible_read H ((he i i a b).trans ((hwithin i a b).trans hp))).1
  have hsame (a b : Bool) : Read A (w 1) (w 1) a b = Read A (w 0) (w 0) a b := by
    obtain ⟨p,hp⟩ := hvis a b
    exact ((SafeBandRecurrence.visible_read H ((he 1 1 a b).trans ((hwithin 1 a b).trans hp))).2).trans
      ((SafeBandRecurrence.visible_read H ((he 0 0 a b).trans ((hwithin 0 a b).trans hp))).2.symm)
  by_cases hhidden : ∃ a b k, H.HiddenAt k (copyLabels P (σ a)) (copyLabels P (σ b)) (w 0 a) (w 1 b)
  · obtain ⟨a,b,⟨t,q⟩,hk⟩ := hhidden
    have ht := chart_type P H B hom (hs a) hk.1
    change t = B.typ at ht
    subst t
    have hpa : C.value (σ a).1 (w 0 a) = some q := H.parent _ _ _ _ hk.1
    have hpb : C.value (σ b).1 (w 1 b) = some q := H.parent _ _ _ _ hk.2.1
    have hp0 (r : Bool) : C.value (σ r).1 (w 0 r) = some q := by
      obtain ⟨p,hp,hpr⟩ := hparent 0 a r
      have e := Option.some.inj (hp.symm.trans hpa)
      exact hpr.trans (congrArg some e)
    have hp1 (r : Bool) : C.value (σ r).1 (w 1 r) = some q := by
      obtain ⟨p,hp,hpr⟩ := hparent 1 b r
      have e := Option.some.inj (hp.symm.trans hpb)
      exact hpr.trans (congrArg some e)
    have hd0 (r : Bool) := domain_at P H B hom (hs r) (w 0 r) q (hp0 r)
    have hd1 (r : Bool) := domain_at P H B hom (hs r) (w 1 r) q (hp1 r)
    have ht0 (r : Bool) := (visible_iff_tied P H B hom (hs r) (hs false) (w 0 r) (w 0 false)).mp
      (hself 0 r false) q (hp0 r) (hp0 false)
    have ht1 (r : Bool) := (visible_iff_tied P H B hom (hs r) (hs false) (w 1 r) (w 1 false)).mp
      (hself 1 r false) q (hp1 r) (hp1 false)
    have hne : (H.chart B.typ q).value (σ false).1 (w 0 false) ≠ (H.chart B.typ q).value (σ false).1 (w 1 false) := by
      intro h; exact hk.2.2.1 ((ht0 a).trans (h.trans (ht1 b).symm))
    obtain ⟨r,hr,h01,h12,h20⟩ := tied_cycle P H G normal hom nonhard M B haM hs q (w 0) (w 1)
      hd0 hd1 ht0 ht1 hne hsame (hmax 0 1)
    let t (i : Fin 3) : FixedSite M.palette u := ⟨r i,fun a b => (hr i a b).trans ((he 0 0 a b).trans (hwithin 0 a b))⟩
    have read_p (a b : Bool) : H.project (copyLabels P (σ a)) (copyLabels P (σ b)) (w 0 a) (w 1 b) = record x y a b := he 0 1 a b
    have h₁ : Orbital (record (A := M.palette) (u := u)) (record x y) (t 0) (t 1) :=
      funext fun a => funext fun b => (h01 a b).trans (read_p a b)
    have h₂ : Orbital (record (A := M.palette) (u := u)) (record x y) (t 1) (t 2) :=
      funext fun a => funext fun b => (h12 a b).trans (read_p a b)
    have h₃ : Orbital (record (A := M.palette) (u := u)) (record x y) (t 2) (t 0) :=
      funext fun a => funext fun b => (h20 a b).trans (read_p a b)
    exact ⟨t 0,3,by decide,Directed.cons h₁ (Directed.cons h₂ (Directed.cons h₃ (.nil (t 0))))⟩
  · have hn (i j : Fin 2) (a b : Bool) : ¬ ∃ k, H.HiddenAt k (copyLabels P (σ a)) (copyLabels P (σ b)) (w i a) (w j b) := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
      · exact hself 0 a b
      · intro ⟨k,hk⟩; exact hhidden ⟨a,b,k,hk⟩
      · intro ⟨k,hk⟩; exact hhidden ⟨b,a,k,(hidden_swap H).mp hk⟩
      · exact hself 1 a b
    apply visible_pair_return P H M N normal hom nonhard haM hM hret hc B haN count hh x y
    intro i j a b
    exact ⟨hs a,hs b,_,(he i j a b).symm.trans (H.project_visible (hn i j a b))⟩

include G normal hom nonhard haM hM hret hc in
theorem tied_site_recurrence (haN : ExactVisibleAge P H B N)
    (count : Countable (Sigma N.Point)) (hh : ∀ F : Copy P → Type v, ExtendsFiniteIsomorphisms N.palette F)
    (hhM : ∀ F : Copy P → Type v, ExtendsFiniteIsomorphisms M.palette F)
    (hs : ∀ a, B.active (σ a))
    (htie : ∀ a b, ParentRead P H (σ a) (σ b) (Read M.palette u u a b))
    (hvis : ∀ a b, ∃ p : A.Colour (σ a).1 (σ b).1, Read M.palette u u a b = Sum.inl p) :
    PointRecurrence (NativeSiteRecurrence.act (A := M.palette) (u := u)) := by
  intro x y
  have h := pair_data hhM u
  obtain ⟨m,hw⟩ := back_of_return h (tied_pair_return P H M N G normal hom nonhard haM hM hret hc B haN count hh hs htie hvis x y)
    (show Orbital record (record x y) x y from rfl)
  exact ⟨m,hw.map id (fun a b hab => (orbital_iff h x y a b).mp hab)⟩

end NspFormalization.SafeBandTiedCycle
