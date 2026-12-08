import NspFormalization.FineTableMinorityGlobal
import NspFormalization.OrbitAvoidance
import Mathlib.GroupTheory.Index

namespace NspFormalization.FineOrbitIndex
noncomputable section
open OrbitAvoidance
universe u v w z
variable {G : Type u} {J : Type v} [Group G] [Group J]

/-- Factor a relative index by a homomorphism, without requiring normality
    of the smaller subgroup. Zero indices retain Mathlib's convention. -/
theorem relIndex_factor (f : G →* J) (K H : Subgroup G) (hKH : K ≤ H) :
    K.relIndex H = (K.map f).relIndex (H.map f) * K.relIndex (H ⊓ f.ker) := by
  let P := (K.map f).comap f ⊓ H
  let N := H ⊓ f.ker
  have hKP : K ≤ P := fun g hg => ⟨Subgroup.mem_map.mpr ⟨g,hg,rfl⟩,hKH hg⟩
  have hPH : P ≤ H := inf_le_right
  have hNP : N ≤ P := by
    intro g hg
    refine ⟨?_,hg.1⟩
    change f g ∈ K.map f
    rw [MonoidHom.mem_ker.mp hg.2]
    exact (K.map f).one_mem
  have hproj : P.relIndex H = (K.map f).relIndex (H.map f) := by
    rw [Subgroup.inf_relIndex_right,Subgroup.relIndex_comap]
  let e := Subgroup.quotientSubgroupOfEmbeddingOfLE K hNP
  have hs : Function.Surjective e := by
    intro q
    obtain ⟨p,rfl⟩ := QuotientGroup.mk_surjective q
    have hp : f p.val ∈ K.map f := p.property.1
    obtain ⟨k,hk,hfk⟩ := Subgroup.mem_map.mp hp
    have hn : p.val * k⁻¹ ∈ N := by
      refine ⟨H.mul_mem p.property.2 (H.inv_mem (hKH hk)),?_⟩
      change p.val * k⁻¹ ∈ f.ker
      rw [MonoidHom.mem_ker,map_mul,map_inv,hfk,mul_inv_cancel]
    let n : N := ⟨p.val * k⁻¹,hn⟩
    refine ⟨QuotientGroup.mk n,?_⟩
    change QuotientGroup.mk (⟨n.val,hNP n.property⟩ : P) = QuotientGroup.mk p
    apply QuotientGroup.eq.mpr
    change (p.val * k⁻¹)⁻¹ * p.val ∈ K
    simpa [mul_assoc] using hk
  have hker : K.relIndex N = K.relIndex P :=
    Nat.card_congr (Equiv.ofBijective e ⟨e.injective,hs⟩)
  rw [← hproj,hker,mul_comm,Subgroup.relIndex_mul_relIndex K P H hKP hPH]

/-- The factor on the kernel of the first projection is the relative index
    of the actual subgroups in the second coordinate. -/
theorem relIndex_prod (K H : Subgroup (G × J)) (hKH : K ≤ H) :
    K.relIndex H = (K.map (MonoidHom.fst G J)).relIndex (H.map (MonoidHom.fst G J)) *
      (K.comap (MonoidHom.inr G J)).relIndex (H.comap (MonoidHom.inr G J)) := by
  rw [relIndex_factor (MonoidHom.fst G J) K H hKH,Subgroup.relIndex_comap]
  have hr : (MonoidHom.inr G J).range = (MonoidHom.fst G J).ker := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      rfl
    · intro hx
      have he : x.1 = 1 := MonoidHom.mem_ker.mp hx
      exact ⟨x.2,Prod.ext he.symm rfl⟩
  rw [Subgroup.map_comap_eq,hr,inf_comm H]

/-- All finite intermediate indices above a specified point stabilizer. -/
def TwoIndex (L : Subgroup G) : Prop :=
  ∀ K H : Subgroup G, L ≤ K → K ≤ H → K.relIndex H ≠ 0 → ∃ n : Nat, K.relIndex H = 2 ^ n

theorem twoIndex_prod {L : Subgroup G} {M : Subgroup J} (hL : TwoIndex L) (hM : TwoIndex M) :
    TwoIndex (L.prod M) := by
  intro K H hK hKH hfin
  have hp := relIndex_prod K H hKH
  have hn := Nat.mul_ne_zero_iff.mp (hp ▸ hfin)
  have hl : L ≤ K.map (MonoidHom.fst G J) := by
    intro g hg
    exact Subgroup.mem_map.mpr ⟨(g,1),hK ⟨hg,M.one_mem⟩,rfl⟩
  have hm : M ≤ K.comap (MonoidHom.inr G J) := by
    intro j hj
    exact hK ⟨L.one_mem,hj⟩
  obtain ⟨n,hn'⟩ := hL _ _ hl (Subgroup.map_mono hKH) hn.1
  obtain ⟨m,hm'⟩ := hM _ _ hm (Subgroup.comap_mono hKH) hn.2
  exact ⟨n+m,by rw [hp,hn',hm',Nat.pow_add]⟩


section ActionIndex
variable {Y : Type w} (T : Action G Y)
open FineTableAffineFibres

/-- The actual subgroup stabilizing one invariant equivalence class. -/
def classSubgroup (E : Setoid Y) (hE : Invariant T.act E) (x : Y) : Subgroup G where
  carrier := {g | E.r x (T.act g x)}
  one_mem' := by change E.r x (T.act 1 x); rw [T.one_act]
  mul_mem' := by
    intro a b ha hb
    change E.r x (T.act (a*b) x)
    rw [T.mul_act]
    exact E.trans ha (hE a x (T.act b x) hb)
  inv_mem' := by
    intro a ha
    have he := hE a⁻¹ x (T.act a x) ha
    rw [T.inv_act] at he
    exact E.symm he

def pointSubgroup (x : Y) : Subgroup G := classSubgroup T (Setoid.ker id) (fun g _ _ h => congrArg (T.act g) h) x

theorem pointSubgroup_mem (x : Y) (g : G) : g ∈ pointSubgroup T x ↔ T.act g x = x := by
  change x = T.act g x ↔ _
  exact eq_comm

theorem classSubgroup_mono {E D : Setoid Y} {hE : Invariant T.act E} {hD : Invariant T.act D}
    (h : ∀ a b, E.r a b → D.r a b) (x : Y) : classSubgroup T E hE x ≤ classSubgroup T D hD x :=
  fun _ hg => h _ _ hg

theorem pointSubgroup_le (E : Setoid Y) (hE : Invariant T.act E) (x : Y) :
    pointSubgroup T x ≤ classSubgroup T E hE x := by
  intro g hg
  change E.r x (T.act g x)
  rw [(pointSubgroup_mem T x g).mp hg]

theorem related_iff (E : Setoid Y) (hE : Invariant T.act E) (x : Y) (g h : G) :
    E.r (T.act g x) (T.act h x) ↔ g⁻¹*h ∈ classSubgroup T E hE x := by
  change _ ↔ E.r x (T.act (g⁻¹*h) x)
  rw [T.mul_act]
  constructor
  · intro he
    have hh := hE g⁻¹ _ _ he
    rw [T.inv_act] at hh
    exact hh
  · intro he
    have hh := hE g _ _ he
    rw [T.act_inv] at hh
    exact hh

abbrev Class (D : Setoid Y) (x : Y) := {y : Y // D.r x y}

def refinement (E D : Setoid Y) (x : Y) : Setoid (Class D x) where
  r a b := E.r a.val b.val
  iseqv := ⟨fun a => E.refl a.val,fun h => E.symm h,fun h k => E.trans h k⟩

/-- Relative index of the actual class stabilizers is exactly the number
    of finer classes in the coarser class, even before finiteness. -/
def classQuotientEquiv (ht : ∀ a b : Y, ∃ g, T.act g a = b)
    (E D : Setoid Y) (hE : Invariant T.act E) (hD : Invariant T.act D) (x : Y) :
    let H := classSubgroup T D hD x
    let K := classSubgroup T E hE x
    H ⧸ K.subgroupOf H ≃ Quotient (refinement E D x) := by
  let H := classSubgroup T D hD x
  let K := classSubgroup T E hE x
  let read (g : H) : Class D x := ⟨T.act g.val x,g.property⟩
  let f : H ⧸ K.subgroupOf H → Quotient (refinement E D x) :=
    Quotient.lift (fun g => Quotient.mk _ (read g)) (by
      intro g h he
      apply Quotient.sound
      have he' : g⁻¹ * h ∈ K.subgroupOf H := QuotientGroup.leftRel_apply.mp he
      exact (related_iff T E hE x g.val h.val).mpr he')
  have hinj : Function.Injective f := by
    intro q r he
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective r
    apply QuotientGroup.eq.mpr
    apply (related_iff T E hE x g.val h.val).mp
    change Quotient.mk (refinement E D x) (read g) = Quotient.mk (refinement E D x) (read h) at he
    exact Quotient.exact (s := refinement E D x) he
  have hsurj : Function.Surjective f := by
    intro q
    induction q using Quotient.inductionOn with
    | _ y =>
      obtain ⟨g,hg⟩ := ht x y.val
      have hgH : g ∈ H := by change D.r x (T.act g x); rw [hg]; exact y.property
      refine ⟨QuotientGroup.mk ⟨g,hgH⟩,?_⟩
      change Quotient.mk _ (read ⟨g,hgH⟩) = Quotient.mk _ y
      exact congrArg (Quotient.mk _) (Subtype.ext hg)
  exact Equiv.ofBijective f ⟨hinj,hsurj⟩

theorem refinement_index (ht : ∀ a b : Y, ∃ g, T.act g a = b)
    (E D : Setoid Y) (hE : Invariant T.act E) (hD : Invariant T.act D) (x : Y) :
    (classSubgroup T E hE x).relIndex (classSubgroup T D hD x) = Nat.card (Quotient (refinement E D x)) :=
  Nat.card_congr (classQuotientEquiv T ht E D hE hD x)

theorem power_of_twoIndex (ht : ∀ a b : Y, ∃ g, T.act g a = b) (x : Y)
    (h : TwoIndex (pointSubgroup T x)) (E D : Setoid Y)
    (hE : Invariant T.act E) (hD : Invariant T.act D) (href : ∀ a b, E.r a b → D.r a b)
    (hfin : Finite (Quotient (refinement E D x))) :
    ∃ n : Nat, Nat.card (Quotient (refinement E D x)) = 2 ^ n := by
  let : Finite (Quotient (refinement E D x)) := hfin
  let : Nonempty (Quotient (refinement E D x)) := ⟨Quotient.mk _ ⟨x,D.refl x⟩⟩
  have hc := refinement_index T ht E D hE hD x
  have hn : (classSubgroup T E hE x).relIndex (classSubgroup T D hD x) ≠ 0 := by
    rw [hc]
    exact Nat.ne_of_gt Nat.card_pos
  obtain ⟨n,hn⟩ := h _ _ (pointSubgroup_le T E hE x) (classSubgroup_mono T href x) hn
  exact ⟨n,hc.symm.trans hn⟩


variable (ht : ∀ a b : Y, ∃ g, T.act g a = b) (x : Y)

def representative (y : Y) : G := Classical.choose (ht x y)

theorem representative_act (y : Y) : T.act (representative T ht x y) x = y :=
  Classical.choose_spec (ht x y)

/-- Conversely each intermediate subgroup defines its actual invariant
    equivalence on the transitive point space. -/
def subgroupSetoid (K : Subgroup G) : Setoid Y :=
  Setoid.ker (fun y => (QuotientGroup.mk (representative T ht x y) : G ⧸ K))

theorem representative_coset (K : Subgroup G) (hK : pointSubgroup T x ≤ K) (g : G) :
    (QuotientGroup.mk (representative T ht x (T.act g x)) : G ⧸ K) = QuotientGroup.mk g := by
  apply QuotientGroup.eq.mpr
  apply hK
  rw [pointSubgroup_mem,T.mul_act]
  calc
    _ = T.act (representative T ht x (T.act g x))⁻¹ (T.act (representative T ht x (T.act g x)) x) :=
      congrArg (T.act (representative T ht x (T.act g x))⁻¹) (representative_act T ht x (T.act g x)).symm
    _ = x := T.inv_act _ _

theorem subgroupSetoid_iff (K : Subgroup G) (hK : pointSubgroup T x ≤ K) (g h : G) :
    (subgroupSetoid T ht x K).r (T.act g x) (T.act h x) ↔ g⁻¹*h ∈ K := by
  change (QuotientGroup.mk (representative T ht x (T.act g x)) : G ⧸ K) =
    QuotientGroup.mk (representative T ht x (T.act h x)) ↔ _
  rw [representative_coset T ht x K hK,representative_coset T ht x K hK,QuotientGroup.eq]

theorem subgroupSetoid_invariant (K : Subgroup G) (hK : pointSubgroup T x ≤ K) :
    Invariant T.act (subgroupSetoid T ht x K) := by
  intro a y z he
  obtain ⟨g,rfl⟩ := ht x y
  obtain ⟨h,rfl⟩ := ht x z
  have hm := (subgroupSetoid_iff T ht x K hK g h).mp he
  rw [← T.mul_act,← T.mul_act]
  apply (subgroupSetoid_iff T ht x K hK (a*g) (a*h)).mpr
  simpa [mul_assoc] using hm

theorem classSubgroup_of_subgroup (K : Subgroup G) (hK : pointSubgroup T x ≤ K) :
    classSubgroup T (subgroupSetoid T ht x K) (subgroupSetoid_invariant T ht x K hK) x = K := by
  ext g
  change (subgroupSetoid T ht x K).r x (T.act g x) ↔ g ∈ K
  simpa only [T.one_act,inv_one,one_mul] using subgroupSetoid_iff T ht x K hK 1 g

theorem subgroupSetoid_mono (K H : Subgroup G) (hK : pointSubgroup T x ≤ K) (hKH : K ≤ H) :
    ∀ a b, (subgroupSetoid T ht x K).r a b → (subgroupSetoid T ht x H).r a b := by
  intro a b hab
  obtain ⟨g,rfl⟩ := ht x a
  obtain ⟨h,rfl⟩ := ht x b
  exact (subgroupSetoid_iff T ht x H (hK.trans hKH) g h).mpr
    (hKH ((subgroupSetoid_iff T ht x K hK g h).mp hab))

/-- The subgroup condition is equivalent to the corresponding condition on
    invariant equivalence refinements, not an additional strengthening. -/
theorem twoIndex_of_power (ht : ∀ a b : Y, ∃ g, T.act g a = b)
    (h : ∀ E D : Setoid Y, Invariant T.act E → Invariant T.act D →
      (∀ a b, E.r a b → D.r a b) → Finite (Quotient (refinement E D x)) →
      ∃ n : Nat, Nat.card (Quotient (refinement E D x)) = 2 ^ n) :
    TwoIndex (pointSubgroup T x) := by
  intro K H hK hKH hfin
  let E := subgroupSetoid T ht x K
  let D := subgroupSetoid T ht x H
  have hE := subgroupSetoid_invariant T ht x K hK
  have hD := subgroupSetoid_invariant T ht x H (hK.trans hKH)
  have hc := refinement_index T ht E D hE hD x
  change (classSubgroup T (subgroupSetoid T ht x K) hE x).relIndex
    (classSubgroup T (subgroupSetoid T ht x H) hD x) = _ at hc
  rw [classSubgroup_of_subgroup T ht x K hK,classSubgroup_of_subgroup T ht x H (hK.trans hKH)] at hc
  have hf : Finite (Quotient (refinement E D x)) := (Nat.card_ne_zero.mp (hc ▸ hfin)).2
  obtain ⟨n,hn⟩ := h E D hE hD (subgroupSetoid_mono T ht x K H hK hKH) hf
  exact ⟨n,hc.trans hn⟩

end ActionIndex


section ProductAction
variable {Y : Type w} {Z : Type z}

def productAction (T : Action G Y) (U : Action J Z) : Action (G × J) (Y × Z) where
  act g x := (T.act g.1 x.1,U.act g.2 x.2)
  one_act x := Prod.ext (T.one_act x.1) (U.one_act x.2)
  mul_act g h x := Prod.ext (T.mul_act g.1 h.1 x.1) (U.mul_act g.2 h.2 x.2)

theorem product_transitive (T : Action G Y) (U : Action J Z)
    (hT : ∀ a b, ∃ g, T.act g a = b) (hU : ∀ a b, ∃ g, U.act g a = b) :
    ∀ a b, ∃ g, (productAction T U).act g a = b := by
  intro a b
  obtain ⟨g,hg⟩ := hT a.1 b.1
  obtain ⟨h,hh⟩ := hU a.2 b.2
  exact ⟨(g,h),Prod.ext hg hh⟩

theorem pointSubgroup_prod (T : Action G Y) (U : Action J Z) (x : Y × Z) :
    pointSubgroup (productAction T U) x = (pointSubgroup T x.1).prod (pointSubgroup U x.2) := by
  ext g
  rw [pointSubgroup_mem]
  change (T.act g.1 x.1,U.act g.2 x.2) = x ↔ g.1 ∈ pointSubgroup T x.1 ∧ g.2 ∈ pointSubgroup U x.2
  rw [pointSubgroup_mem,pointSubgroup_mem]
  exact ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,fun h => Prod.ext h.1 h.2⟩

def pullAction (U : Action G Z) (e : Y ≃ Z) : Action G Y where
  act g x := e.symm (U.act g (e x))
  one_act x := by rw [U.one_act,e.symm_apply_apply]
  mul_act g h x := by rw [U.mul_act,e.apply_symm_apply]

theorem pull_transitive (U : Action G Z) (e : Y ≃ Z)
    (hU : ∀ a b, ∃ g, U.act g a = b) : ∀ a b, ∃ g, (pullAction U e).act g a = b := by
  intro a b
  obtain ⟨g,hg⟩ := hU (e a) (e b)
  exact ⟨g,by change e.symm (U.act g (e a)) = b; rw [hg,e.symm_apply_apply]⟩

theorem pointSubgroup_pull (U : Action G Z) (e : Y ≃ Z) (x : Y) :
    pointSubgroup (pullAction U e) x = pointSubgroup U (e x) := by
  ext g
  rw [pointSubgroup_mem,pointSubgroup_mem]
  change e.symm (U.act g (e x)) = x ↔ U.act g (e x) = e x
  constructor
  · intro h; simpa only [e.apply_symm_apply] using congrArg e h
  · intro h; rw [h,e.symm_apply_apply]

end ProductAction

section Native
open BinaryExtraction FinitaryImplications FinitarySiteTransport FineTableRowAggregation
open FineTableMinorityGlobal FineTableAffineFibres MinorityTiePermutations
universe a b c
variable {S : Type a} {X : S → Type b} {A : Palette.{a,b,c} S X}

abbrev EdgeTest (W : FineWord A 3) (i : Fin 3) := FineEdge W.s W.t (W.letters i)

def edgeAction (W : FineWord A 3) (i : Fin 3) : Action (Relabelling A) (EdgeTest W i) where
  act := moveEdge
  one_act _ := Subtype.ext rfl
  mul_act _ _ _ := Subtype.ext rfl

theorem edge_transitive (ht : (full A).EdgeTransitive) (W : FineWord A 3) (i : Fin 3) :
    ∀ x y, ∃ g, (edgeAction W i).act g x = y := by
  intro x y
  obtain ⟨g,_,hg⟩ := ht W.s W.t x.val y.val (x.property.trans y.property.symm)
  exact ⟨g,Subtype.ext hg⟩

abbrev Triple (W : FineWord A 3) := EdgeTest W 0 × EdgeTest W 1 × EdgeTest W 2

def rowEquiv (W : FineWord A 3) : Row W ≃ Triple W where
  toFun r := (edgeAt W r 0,edgeAt W r 1,edgeAt W r 2)
  invFun p := ⟨fun i => if i = 0 then p.1.val else if i = 1 then p.2.1.val else p.2.2.val,by
    intro i
    rcases fin3_cases i with rfl | rfl | rfl
    · exact p.1.property
    · exact p.2.1.property
    · exact p.2.2.property⟩
  left_inv r := by
    apply Subtype.ext
    funext i
    rcases fin3_cases i with rfl | rfl | rfl <;> rfl
  right_inv p := Prod.ext (Subtype.ext rfl) (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))

abbrev TripleMoves (A : Palette S X) := Relabelling A × Relabelling A × Relabelling A

def tripleAction (W : FineWord A 3) : Action (TripleMoves A) (Triple W) :=
  productAction (edgeAction W 0) (productAction (edgeAction W 1) (edgeAction W 2))

def rowAction (W : FineWord A 3) : Action (TripleMoves A) (Row W) :=
  pullAction (tripleAction W) (rowEquiv W)

def moves (g : TripleMoves A) : Fin 3 → Relabelling A :=
  fun i => if i = 0 then g.1 else if i = 1 then g.2.1 else g.2.2

theorem rowAction_eq (W : FineWord A 3) (g : TripleMoves A) (x : Row W) :
    (rowAction W).act g x = move W (moves g) x := by
  apply Subtype.ext
  funext i
  rcases fin3_cases i with rfl | rfl | rfl <;> rfl

theorem row_transitive (ht : (full A).EdgeTransitive) (W : FineWord A 3) :
    ∀ x y, ∃ g, (rowAction W).act g x = y :=
  pull_transitive _ _ (product_transitive _ _ (edge_transitive ht W 0)
    (product_transitive _ _ (edge_transitive ht W 1) (edge_transitive ht W 2)))

/-- The remaining group-index hypothesis is on individual actual fine-edge
    stabilizers occurring in a realized injective word, not on abstract rows. -/
def PowerTwoEdges (A : Palette S X) : Prop :=
  ∀ W : FineWord A 3, Function.Injective W.letters → Nonempty (Row W) →
    ∀ (i : Fin 3) (e : EdgeTest W i), TwoIndex (pointSubgroup (edgeAction W i) e)

theorem row_twoIndex (W : FineWord A 3) (x : Row W)
    (h : ∀ i, TwoIndex (pointSubgroup (edgeAction W i) (edgeAt W x i))) :
    TwoIndex (pointSubgroup (rowAction W) x) := by
  change TwoIndex (pointSubgroup (pullAction (tripleAction W) (rowEquiv W)) x)
  rw [pointSubgroup_pull]
  change TwoIndex (pointSubgroup (productAction (edgeAction W 0)
    (productAction (edgeAction W 1) (edgeAction W 2))) (rowEquiv W x))
  rw [pointSubgroup_prod,pointSubgroup_prod]
  exact twoIndex_prod (h 0) (twoIndex_prod (h 1) (h 2))

theorem powerTwoWords_of_edges (ht : (full A).EdgeTransitive) (h : PowerTwoEdges A) : PowerTwoWords A := by
  intro W hd E D hE hD href x hf
  have inv (K : Setoid (Row W)) (hK : Invariant (move W) K) : Invariant (rowAction W).act K := by
    intro g a b hab
    rw [rowAction_eq,rowAction_eq]
    exact hK _ _ _ hab
  have hidx := row_twoIndex W x (fun i => h W hd ⟨x⟩ i (edgeAt W x i))
  exact power_of_twoIndex (rowAction W) (row_transitive ht W) x hidx D E (inv D hD) (inv E hE) href hf


/-- A formulation using only invariant setoids on a single actual edge
    orbit, exactly matching the word-level geometric premise. -/
def PowerTwoEdgeRelations (A : Palette S X) : Prop :=
  ∀ W : FineWord A 3, Function.Injective W.letters → Nonempty (Row W) →
    ∀ (i : Fin 3) (E D : Setoid (EdgeTest W i)),
      Invariant (moveEdge (A := A) (c := W.letters i)) E →
      Invariant (moveEdge (A := A) (c := W.letters i)) D →
      (∀ x y, D.r x y → E.r x y) → ∀ e : EdgeTest W i,
      Finite (Quotient (refinementClass E D e)) →
        ∃ n : Nat, Nat.card (Quotient (refinementClass E D e)) = 2 ^ n

theorem powerTwoEdges_of_relations (ht : (full A).EdgeTransitive) (h : PowerTwoEdgeRelations A) :
    PowerTwoEdges A := by
  intro W hd hr i e
  apply twoIndex_of_power (edgeAction W i) e (edge_transitive ht W i)
  intro E D hE hD href hfin
  exact h W hd hr i D E hD hE href e hfin

theorem powerTwoWords_of_edge_relations (ht : (full A).EdgeTransitive) (h : PowerTwoEdgeRelations A) :
    PowerTwoWords A := powerTwoWords_of_edges ht (powerTwoEdges_of_relations ht h)

end Native

end
end NspFormalization.FineOrbitIndex
