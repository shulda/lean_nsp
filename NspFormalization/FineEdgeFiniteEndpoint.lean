import NspFormalization.FineOrbitIndex
import NspFormalization.HierarchicalBottomAlgebraicity
import NspFormalization.FineRootedRefinementIndex

namespace NspFormalization.FineEdgeFiniteEndpoint
noncomputable section
open OrbitAvoidance FineOrbitIndex CoordinateForest CutGeometry RootedMaps TopCuts
open OwnerFrameAlgebraicity HierarchicalBottomAlgebraicity HierarchicalBracketAvoidance
open BinaryExtraction Cslib.Complexity
universe u v

section Group
variable {G : Type u} [Group G] {Y : Type v}

def asData (H : Subgroup G) : SubgroupData G :=
  ⟨fun g => g ∈ H,H.one_mem,fun ha hb => H.mul_mem ha hb,fun ha => H.inv_mem ha⟩

/-- Relative index of a point fixer in any subgroup is its actual orbit size. -/
def orbitEquiv (T : Action G Y) (H : Subgroup G) (x : Y) :
    H ⧸ (pointSubgroup T x).subgroupOf H ≃ T.Orbit (asData H) x := by
  let read (g : H) : T.Orbit (asData H) x := ⟨T.act g.val x, g.val,g.property,rfl⟩
  have eqiff (g h : H) : read g = read h ↔ g⁻¹ * h ∈ (pointSubgroup T x).subgroupOf H := by
    constructor
    · intro he
      have hh := congrArg (fun z : T.Orbit (asData H) x => z.val) he
      change T.act g.val x = T.act h.val x at hh
      change g.val⁻¹ * h.val ∈ pointSubgroup T x
      rw [pointSubgroup_mem,T.mul_act,← hh,T.inv_act]
    · intro he
      change g.val⁻¹ * h.val ∈ pointSubgroup T x at he
      rw [pointSubgroup_mem,T.mul_act] at he
      have hg := congrArg (T.act g.val) he
      rw [T.act_inv] at hg
      exact Subtype.ext hg.symm
  let f : H ⧸ (pointSubgroup T x).subgroupOf H → T.Orbit (asData H) x :=
    Quotient.lift read (fun a b he => (eqiff a b).mpr (QuotientGroup.leftRel_apply.mp he))
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b he
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective b
    exact QuotientGroup.eq.mpr ((eqiff a b).mp he)
  · intro y
    obtain ⟨g,hg,he⟩ := y.property
    exact ⟨QuotientGroup.mk (⟨g,hg⟩ : H),Subtype.ext he⟩

theorem orbit_index (T : Action G Y) (H : Subgroup G) (x : Y) :
    (pointSubgroup T x).relIndex H = Nat.card (T.Orbit (asData H) x) :=
  Nat.card_congr (orbitEquiv T H x)

theorem orbit_nonempty (T : Action G Y) (H : Subgroup G) (x : Y) :
    Nonempty (T.Orbit (asData H) x) := ⟨⟨x,1,H.one_mem,T.one_act x⟩⟩

theorem power_of_small {n : Nat} (h0 : n ≠ 0) (h2 : n ≤ 2) : ∃ k : Nat, n = 2 ^ k := by
  have h : n = 1 ∨ n = 2 := by omega
  rcases h with rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

/-- A union of two sets each containing at most one element has at most two elements. -/
theorem card_le_two_of_unique (P Q : Y → Prop) (h : ∀ y, P y ∨ Q y)
    (hp : ∀ a b, P a → P b → a = b) (hq : ∀ a b, Q a → Q b → a = b) : Nat.card Y ≤ 2 := by
  classical
  let f (y : Y) : Bool := decide (P y)
  have hinj : Function.Injective f := by
    intro a b he
    by_cases ha : P a
    · have hb : P b := by simpa [f,ha] using he.symm
      exact hp a b ha hb
    · have hb : ¬ P b := by simpa [f,ha] using he.symm
      exact hq a b ((h a).resolve_left ha) ((h b).resolve_left hb)
  simpa using Nat.card_le_card_of_injective f hinj

end Group

variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable {s t : S} (x : X s) (y : X t)

/-- Fixing the two real endpoints, also when the sorts or points coincide. -/
def pairFix : Subgroup (Relabelling A) :=
  pointSubgroup (sortAction A s) x ⊓ pointSubgroup (sortAction A t) y

def pairFrame : Bool → FramePoint A := fun i => if i then FramePoint.real t y else FramePoint.real s x

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
 theorem pairFrame_mem (g : Relabelling A) :
    (FramePoint.stabilizer (pairFrame (A := A) x y)).mem g ↔ g ∈ pairFix (A := A) x y := by
  rw [FramePoint.mem_stabilizer]
  constructor
  · intro h
    exact ⟨(pointSubgroup_mem _ _ _).mpr ((FramePoint.fixes_real s x g).mp (h false)),
      (pointSubgroup_mem _ _ _).mpr ((FramePoint.fixes_real t y g).mp (h true))⟩
  · rintro ⟨hx,hy⟩ b
    cases b
    · exact (FramePoint.fixes_real s x g).mpr ((pointSubgroup_mem _ _ _).mp hx)
    · exact (FramePoint.fixes_real t y g).mpr ((pointSubgroup_mem _ _ _).mp hy)

variable (H : Subgroup (Relabelling A)) (hH : pairFix (A := A) x y ≤ H)
variable {r : S} (B : NativeBottomFamily.Data A r) (hi : Infinite (X r))

include hn hh hno hH in
/-- Every finite H-orbit in a bottom sort is covered by the two unique
    possible equivariant readings from the original endpoints. -/
theorem bottom_orbit_le_two (z : Quotient B.cut)
    (hf : Finite ((B.index hi).action.Orbit (asData H) z)) :
    Nat.card ((B.index hi).action.Orbit (asData H) z) ≤ 2 := by
  classical
  let T := (B.index hi).action
  let O := T.Orbit (asData H) z
  let P (p : O) := ∃ f : Hom (sortAction A s) T, f x = p.val
  let Q (p : O) := ∃ f : Hom (sortAction A t) T, f y = p.val
  have cover (p : O) : P p ∨ Q p := by
    have horb : Finite (T.Orbit (asData H) p.val) := by
      let _ := hf
      obtain ⟨g,hg,hp⟩ := p.property
      let f (q : T.Orbit (asData H) p.val) : O := ⟨q.val,by
        obtain ⟨a,ha,hq⟩ := q.property
        exact ⟨a*g,H.mul_mem ha hg,by rw [T.mul_act,hp,hq]⟩⟩
      exact Finite.of_injective f (fun a b he => Subtype.ext (congrArg (fun q : O => q.val) he))
    have hfin := orbit_finite_mono T (fun g hg => hH ((pairFrame_mem x y g).mp hg)) p.val horb
    obtain ⟨i,f,hf'⟩ := (owner_frame_iff hh hn hno (pairFrame (A := A) x y)
      (B.index hi) (B.index_infinite hi) p.val).mp hfin
    cases i
    · exact Or.inl ⟨f.comp (toCut (FramePoint.equalityCut s) (FramePoint.equality_inv s)),hf'⟩
    · exact Or.inr ⟨f.comp (toCut (FramePoint.equalityCut t) (FramePoint.equality_inv t)),hf'⟩
  have unique {a : S} (b : X a) (f k : Hom (sortAction A a) T) : f = k :=
    real_map_unique (full_edge_transitive hh) (StandardNonhard.obstructionFree hno hh) B.cut B.invariant B.floor b f k
  apply card_le_two_of_unique P Q cover
  · rintro a b ⟨f,hf'⟩ ⟨k,hk⟩
    exact Subtype.ext (hf'.symm.trans ((congrArg (fun m => m x) (unique x f k)).trans hk))
  · rintro a b ⟨f,hf'⟩ ⟨k,hk⟩
    exact Subtype.ext (hf'.symm.trans ((congrArg (fun m => m y) (unique y f k)).trans hk))

omit [∀ s, Countable (X s)] in
include hh hno in
/-- Finite real sorts have at most two points, hence any orbit has at most two. -/
theorem finite_sort_orbit_le_two {r : S} [Finite (X r)] (H : Subgroup (Relabelling A)) (a : X r) :
    Nat.card ((sortAction A r).Orbit (asData H) a) ≤ 2 := by
  let O := (sortAction A r).Orbit (asData H) a
  refine card_le_two_of_unique (fun z : O => z.val = a) (fun z : O => z.val ≠ a) ?_ ?_ ?_
  · intro z; exact em _
  · intro b c hb hc; exact Subtype.ext (hb.trans hc.symm)
  · intro b c hb hc
    rcases StandardNonhard.finite_no_three hno hh r a b.val c.val with h | h | h
    · exact (hb h.symm).elim
    · exact (hc h.symm).elim
    · exact Subtype.ext h

include hn hh hno hH in
/-- The orbit of any algebraic real point under a group containing the two
    endpoint fixer has 2-power cardinality. The bottom orbit contributes at
    most two, and fixing its bottom value leaves at most a two-point phase. -/
theorem finite_real_orbit_power (a : X r)
    (hf : Finite ((sortAction A r).Orbit (asData H) a)) :
    ∃ n : Nat, (pointSubgroup (sortAction A r) a).relIndex H = 2 ^ n := by
  classical
  let R := sortAction A r
  let _ := hf
  let _ : Nonempty (R.Orbit (asData H) a) := orbit_nonempty R H a
  by_cases hsmall : Finite (X r)
  · let _ := hsmall
    rw [orbit_index]
    exact power_of_small (Nat.ne_of_gt Nat.card_pos) (finite_sort_orbit_le_two hh hno H a)
  · let hi : Infinite (X r) := not_finite_iff_infinite.mp hsmall
    let _ := hi
    let B := NativeBottomFamily.chooseData r hh hno
    let T := (B.index hi).action
    let b := Quotient.mk B.cut a
    let P := pointSubgroup R a
    let Q := pointSubgroup T b
    have hpq : P ≤ Q := by
      intro g hg
      have he := (pointSubgroup_mem R a g).mp hg
      apply (pointSubgroup_mem T b g).mpr
      change Quotient.mk B.cut (g.forward r a) = Quotient.mk B.cut a
      exact congrArg (Quotient.mk B.cut) he
    let Hq := Q ⊓ H
    have hfinq := (bottom_orbit_iff B hi (asData H) a).mp hf
    let _ := hfinq
    let _ : Nonempty (T.Orbit (asData H) b) := orbit_nonempty T H b
    have hq : ∃ n : Nat, Q.relIndex H = 2 ^ n := by
      change ∃ n : Nat, (pointSubgroup T b).relIndex H = 2 ^ n
      rw [orbit_index]
      exact power_of_small (Nat.ne_of_gt Nat.card_pos) (bottom_orbit_le_two hn hh hno x y H hH B hi b hfinq)
    have hfinp : Finite (R.Orbit (asData Hq) a) := orbit_finite_mono R (H := asData Hq) (K := asData H) (fun _ hg => hg.2) a hf
    let _ := hfinp
    let _ : Nonempty (R.Orbit (asData Hq) a) := orbit_nonempty R Hq a
    have same (z : R.Orbit (asData Hq) a) : B.cut.r a z.val := by
      obtain ⟨g,hg,hz⟩ := z.property
      have he := (pointSubgroup_mem T b g).mp hg.1
      change Quotient.mk B.cut (g.forward r a) = Quotient.mk B.cut a at he
      change g.forward r a = z.val at hz
      exact B.cut.symm (Quotient.exact (hz ▸ he))
    obtain ⟨d,hd⟩ : ∃ d : X r, ∀ z, B.cut.r a z → z = a ∨ z = d := by
      rcases B.bottom hi with hm | ⟨he,_⟩
      · obtain ⟨d,_,_,hd⟩ := hm a
        exact ⟨d,hd⟩
      · exact ⟨a,fun z hz => Or.inl ((he a z).mp hz).symm⟩
    have hle : Nat.card (R.Orbit (asData Hq) a) ≤ 2 := by
      let O := R.Orbit (asData Hq) a
      exact card_le_two_of_unique (fun z : O => z.val = a) (fun z : O => z.val = d)
        (fun z => hd z.val (same z))
        (fun _ _ h₁ h₂ => Subtype.ext (h₁.trans h₂.symm))
        (fun _ _ h₁ h₂ => Subtype.ext (h₁.trans h₂.symm))
    have hp : ∃ n : Nat, P.relIndex Hq = 2 ^ n := by
      change ∃ n : Nat, (pointSubgroup R a).relIndex Hq = 2 ^ n
      rw [orbit_index]
      exact power_of_small (Nat.ne_of_gt Nat.card_pos) hle
    obtain ⟨i,hi'⟩ := hp
    obtain ⟨j,hj⟩ := hq
    have he := Subgroup.relIndex_inf_mul_relIndex P Q H
    rw [inf_of_le_left hpq] at he
    change P.relIndex Hq * Q.relIndex H = P.relIndex H at he
    change ∃ n : Nat, P.relIndex H = 2 ^ n
    exact ⟨i+j,by rw [← he,hi',hj,Nat.pow_add]⟩

include hn hh hno hH in
/-- A finite class of ordered real edges has 2-power size, as do all its
    invariant finite refinements. No description of infinite classes assumed. -/
theorem finite_pair_index_power
    (hleft : Finite ((sortAction A s).Orbit (asData H) x))
    (hright : Finite ((sortAction A t).Orbit (asData H) y))
    (K : Subgroup (Relabelling A)) (hK : pairFix (A := A) x y ≤ K) :
    ∃ n : Nat, K.relIndex H = 2 ^ n := by
  let P := pointSubgroup (sortAction A s) x
  let Q := pointSubgroup (sortAction A t) y
  let L := pairFix (A := A) x y
  let Hx := P ⊓ H
  have hL : L ≤ Hx := le_inf inf_le_left hH
  have hf : Finite ((sortAction A t).Orbit (asData Hx) y) :=
    orbit_finite_mono _ (H := asData Hx) (K := asData H) (fun _ hg => hg.2) y hright
  obtain ⟨i,hi⟩ := finite_real_orbit_power hn hh hno x y H hH x hleft
  obtain ⟨j,hj⟩ := finite_real_orbit_power hn hh hno x y Hx hL y hf
  have he := Subgroup.relIndex_inf_mul_relIndex Q P H
  have hqp : Q ⊓ P = L := inf_comm _ _
  rw [hqp] at he
  change Q.relIndex Hx * P.relIndex H = L.relIndex H at he
  have hpow : L.relIndex H = 2 ^ (j+i) := by rw [← he,hj,hi,Nat.pow_add]
  have hd : K.relIndex H ∣ L.relIndex H := Subgroup.relIndex_dvd_of_le_left H hK
  rw [hpow] at hd
  obtain ⟨n,_,hn'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨n,hn'⟩

open FineTableMinorityGlobal FineTableAffineFibres FineTableMinors FineTableRowAggregation

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
/-- The actual edge point stabilizer is exactly the two-endpoint fixer. -/
theorem pairFix_edge (W : FineWord A 3) (i : Fin 3) (e : EdgeTest W i) :
    pointSubgroup (edgeAction W i) e = pairFix (A := A) e.val.1 e.val.2 := by
  ext a
  rw [pointSubgroup_mem]
  constructor
  · intro h
    have he := congrArg (fun z : EdgeTest W i => z.val) h
    exact ⟨(pointSubgroup_mem _ _ _).mpr (congrArg Prod.fst he),
      (pointSubgroup_mem _ _ _).mpr (congrArg Prod.snd he)⟩
  · rintro ⟨h₁,h₂⟩
    apply Subtype.ext
    exact Prod.ext ((pointSubgroup_mem _ _ _).mp h₁) ((pointSubgroup_mem _ _ _).mp h₂)

/-- Actual endpoint maps on a fine edge orbit. -/
def leftHom (W : FineWord A 3) (i : Fin 3) : Hom (edgeAction W i) (sortAction A W.s) where
  toFun e := e.val.1
  equivariant _ _ := rfl

def rightHom (W : FineWord A 3) (i : Fin 3) : Hom (edgeAction W i) (sortAction A W.t) where
  toFun e := e.val.2
  equivariant _ _ := rfl

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
/-- Class stabilizer orbits of either endpoint are finite when the class is finite. -/
theorem finite_edge_class (W : FineWord A 3) (i : Fin 3) (e : EdgeTest W i)
    (E : Setoid (EdgeTest W i)) (hE : Invariant (edgeAction W i).act E)
    (hf : Finite (Class E e)) :
    Finite ((sortAction A W.s).Orbit (asData (classSubgroup (edgeAction W i) E hE e)) e.val.1) ∧
    Finite ((sortAction A W.t).Orbit (asData (classSubgroup (edgeAction W i) E hE e)) e.val.2) := by
  let T := edgeAction W i
  let H := classSubgroup T E hE e
  let _ := hf
  let read (z : T.Orbit (asData H) e) : Class E e := ⟨z.val,by
    obtain ⟨a,ha,he⟩ := z.property
    rw [← he]
    exact ha⟩
  have ho : Finite (T.Orbit (asData H) e) := Finite.of_injective read
    (fun a b he => Subtype.ext (congrArg (fun z : Class E e => z.val) he))
  exact ⟨finite_image (leftHom W i) (asData H) e ho,finite_image (rightHom W i) (asData H) e ho⟩

include hn hh hno in
/-- All invariant refinements of finite classes of actual fine edges have
    index a power of two, even without the global index premise. -/
theorem finite_class_refinement_power (W : FineWord A 3) (i : Fin 3) (e : EdgeTest W i)
    (E D : Setoid (EdgeTest W i)) (hE : Invariant (edgeAction W i).act E)
    (hD : Invariant (edgeAction W i).act D) (hf : Finite (Class E e)) :
    ∃ n : Nat, Nat.card (Quotient (refinement D E e)) = 2 ^ n := by
  let T := edgeAction W i
  let H := classSubgroup T E hE e
  let K := classSubgroup T D hD e
  have hH : pairFix (A := A) e.val.1 e.val.2 ≤ H := by
    rw [← pairFix_edge W i e]
    exact pointSubgroup_le T E hE e
  have hK : pairFix (A := A) e.val.1 e.val.2 ≤ K := by
    rw [← pairFix_edge W i e]
    exact pointSubgroup_le T D hD e
  obtain ⟨hl,hr⟩ := finite_edge_class W i e E hE hf
  obtain ⟨n,hpow⟩ := finite_pair_index_power hn hh hno e.val.1 e.val.2 H hH hl hr K hK
  exact ⟨n,(refinement_index T (edge_transitive (full_edge_transitive hh) W i) D E hD hE e).symm.trans hpow⟩

open FineRootedRefinementIndex OrderPlacement RootedSquares

omit [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)] in
/-- The actual unary frame fixer is the original point stabilizer. -/
theorem unaryFrame_eq {r : S} (a : X r) :
    frameSubgroup (A := A) (unaryAssignment a) = pointSubgroup (sortAction A r) a := by
  ext k
  rw [pointSubgroup_mem]
  constructor
  · intro hk
    exact hk r ⟨⟨rfl⟩⟩
  · intro hk t i
    have he := i.down.down
    subst t
    exact hk

include hn hh hno hH in
/-- A finite refinement of a class with just one algebraic endpoint has
    index a power of two: restrict first to that endpoint fixer. -/
theorem one_finite_endpoint_power
    (hleft : Finite ((sortAction A s).Orbit (asData H) x))
    (K : Subgroup (Relabelling A)) (hK : pairFix (A := A) x y ≤ K)
    (hKH : K ≤ H) (hfin : K.relIndex H ≠ 0) :
    ∃ n : Nat, K.relIndex H = 2 ^ n := by
  let P := pointSubgroup (sortAction A s) x
  let g := unaryAssignment x
  let F := frameSubgroup (A := A) g
  let K' := K.subgroupOf F
  let H' := H.subgroupOf F
  let b : Root (A := A) g y := ⟨y,fun _ _ => rfl⟩
  have heq : F = P := unaryFrame_eq x
  have hL : pointSubgroup (rootAction g y) b ≤ K' := by
    intro a ha
    change a.val ∈ K
    apply hK
    refine ⟨?_,?_⟩
    · change a.val ∈ P
      rw [← heq]
      exact a.property
    · apply (pointSubgroup_mem _ _ _).mpr
      exact congrArg (fun z : Root (A := A) g y => z.val) ((pointSubgroup_mem _ _ _).mp ha)
  have hidx : K'.relIndex H' = K.relIndex (P ⊓ H) := by
    change (K.comap F.subtype).relIndex (H.comap F.subtype) = _
    rw [Subgroup.relIndex_comap,Subgroup.map_comap_eq,F.range_subtype,heq]
  have hf : K'.relIndex H' ≠ 0 := by
    rw [hidx]
    intro hz
    exact hfin (Subgroup.relIndex_eq_zero_of_le_right inf_le_right hz)
  obtain ⟨i,hi⟩ := rooted_twoIndex hn hh hno g (refSlot_finite s) b K' H' (hL) (Subgroup.comap_mono hKH) hf
  obtain ⟨j,hj⟩ := finite_real_orbit_power hn hh hno x y H hH x hleft
  rw [hidx] at hi
  have he := Subgroup.relIndex_inf_mul_relIndex K P H
  have hpow : (K ⊓ P).relIndex H = 2 ^ (i+j) := by rw [← he,hi,hj,Nat.pow_add]
  have hd : K.relIndex H ∣ (K ⊓ P).relIndex H := Subgroup.relIndex_dvd_of_le_left H inf_le_left
  rw [hpow] at hd
  obtain ⟨n,_,h⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact ⟨n,h⟩

include hn hh hno in
/-- Actual fine-edge refinements with a finite orbit in at least one endpoint
    under the coarse class stabilizer. The coarse class itself may be infinite. -/
theorem finite_endpoint_refinement_power (W : FineWord A 3) (i : Fin 3) (e : EdgeTest W i)
    (E D : Setoid (EdgeTest W i)) (hE : Invariant (edgeAction W i).act E)
    (hD : Invariant (edgeAction W i).act D) (href : ∀ a b, D.r a b → E.r a b)
    (hf : Finite (Quotient (refinement D E e)))
    (halg : Finite ((sortAction A W.s).Orbit (asData (classSubgroup (edgeAction W i) E hE e)) e.val.1) ∨
      Finite ((sortAction A W.t).Orbit (asData (classSubgroup (edgeAction W i) E hE e)) e.val.2)) :
    ∃ n : Nat, Nat.card (Quotient (refinement D E e)) = 2 ^ n := by
  let T := edgeAction W i
  let H := classSubgroup T E hE e
  let K := classSubgroup T D hD e
  have hH : pairFix (A := A) e.val.1 e.val.2 ≤ H := by
    rw [← pairFix_edge W i e]
    exact pointSubgroup_le T E hE e
  have hK : pairFix (A := A) e.val.1 e.val.2 ≤ K := by
    rw [← pairFix_edge W i e]
    exact pointSubgroup_le T D hD e
  have hKH : K ≤ H := classSubgroup_mono T href e
  have he := refinement_index T (edge_transitive (full_edge_transitive hh) W i) D E hD hE e
  let _ := hf
  let _ : Nonempty (Quotient (refinement D E e)) := ⟨Quotient.mk _ ⟨e,E.refl e⟩⟩
  have hnz : K.relIndex H ≠ 0 := by
    change (classSubgroup T D hD e).relIndex (classSubgroup T E hE e) ≠ 0
    rw [he]
    exact Nat.ne_of_gt Nat.card_pos
  have swap : pairFix (A := A) e.val.2 e.val.1 = pairFix (A := A) e.val.1 e.val.2 := inf_comm _ _
  rcases halg with hl | hr
  · obtain ⟨n,h⟩ := one_finite_endpoint_power hn hh hno e.val.1 e.val.2 H hH hl K hK hKH hnz
    exact ⟨n,he.symm.trans h⟩
  · obtain ⟨n,h⟩ := one_finite_endpoint_power hn hh hno e.val.2 e.val.1 H (swap ▸ hH) hr K (swap ▸ hK) hKH hnz
    exact ⟨n,he.symm.trans h⟩

end
end NspFormalization.FineEdgeFiniteEndpoint
