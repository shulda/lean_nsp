import NspFormalization.NativeInactiveSites
import NspFormalization.FineTableMinorityGlobal

namespace NspFormalization.FinePacketCrossEdit
noncomputable section
open BinaryExtraction FineTableRowAggregation FineTableMinorityGlobal FineTableAffineFibres
open NativeBottomFamily NativeInactiveSites PacketSwaps Cslib.Complexity
open SiteCyclicDiagram NativeSiteRecurrence CoordinateCharts
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s t : S}

abbrev roles (s t : S) (b : Bool) : S := if b then t else s

def site (x : X s) (y : X t) : Site X (roles s t) := fun b =>
  match b with
  | false => x
  | true => y

section Edit
variable (x : Fin 3 → X s) (y : Fin 3 → X t) (a : X s) (b : X t)

def editLeft (i : Fin 3) : X s := if i = 0 then a else x i

def editRight (j : Fin 3) : X t := if j = 2 then b else y j

def cross (i j : Fin 3) : A.Colour s t :=
  if j = 2 then A.colour s t (editLeft x a i) (y j) else A.colour s t (x i) (y j)

theorem cross_alt (he : A.colour s t a (y 2) = A.colour s t (x 0) b) (i j : Fin 3) :
    cross (A := A) x y a i j = if i = 0 then A.colour s t (x i) (editRight y b j) else A.colour s t (x i) (y j) := by
  by_cases hi : i = 0 <;> by_cases hj : j = 2
  · subst i; subst j; simpa [cross,editLeft,editRight] using he
  · simp [cross,editRight,hi,hj]
  · simp [cross,editLeft,hi,hj]
  · simp [cross,hi,hj]

/-- The two ways of witnessing the edited spoke need agree only at the
    selected cross edge. Self-colour preservation then suffices for triangles. -/
def label (i j : Fin 3) (r q : Bool) : A.Colour (roles s t r) (roles s t q) :=
  match r,q with
  | false,false => A.colour s s (x i) (x j)
  | true,true => A.colour t t (y i) (y j)
  | false,true => cross x y a i j
  | true,false => A.converse s t (cross x y a j i)

theorem label_conv (i j : Fin 3) (r q : Bool) :
    label (A := A) x y a j i q r = A.converse (roles s t r) (roles s t q) (label x y a i j r q) := by
  cases r <;> cases q
  · exact A.colour_converse _ _ _ _
  · rfl
  · change cross (A := A) x y a j i = A.converse t s (A.converse s t (cross x y a j i))
    by_cases h : i = 2
    · simp only [cross,h,ite_true]
      rw [← A.colour_converse,A.colour_converse t s]
    · simp only [cross,h,ite_false]
      rw [← A.colour_converse,A.colour_converse t s]
  · exact A.colour_converse _ _ _ _

variable (he : A.colour s t a (y 2) = A.colour s t (x 0) b)
variable (hx : ∀ i j, A.colour s s (editLeft x a i) (editLeft x a j) = A.colour s s (x i) (x j))
variable (hy : ∀ i j, A.colour t t (editRight y b i) (editRight y b j) = A.colour t t (y i) (y j))

def leftFor (j i : Fin 3) : X s := if j = 2 then editLeft x a i else x i

def rightFor (i j : Fin 3) : X t := if i = 0 then editRight y b j else y j

include hx in
theorem leftFor_self (j i k : Fin 3) : A.colour s s (leftFor x a j i) (leftFor x a j k) = A.colour s s (x i) (x k) := by
  by_cases h : j = 2 <;> simp [leftFor,h,hx]

theorem leftFor_cross (i j : Fin 3) : A.colour s t (leftFor x a j i) (y j) = cross x y a i j := by
  by_cases h : j = 2 <;> simp [leftFor,cross,h]

include hy in
theorem rightFor_self (i j k : Fin 3) : A.colour t t (rightFor y b i j) (rightFor y b i k) = A.colour t t (y j) (y k) := by
  by_cases h : i = 0 <;> simp [rightFor,h,hy]

include he in
theorem rightFor_cross (i j : Fin 3) : A.colour s t (x i) (rightFor y b i j) = cross x y a i j := by
  rw [cross_alt x y a b he]
  by_cases h : i = 0 <;> simp [rightFor,h]

include he hx hy in
theorem label_triangle (i j k : Fin 3) (r q p : Bool) :
    Triangle A (roles s t r) (roles s t q) (roles s t p)
      (label x y a i j r q) (label x y a j k q p) (label x y a i k r p) := by
  have lc := leftFor_cross (A := A) x y a
  have rc := rightFor_cross x y a b he
  have ls := leftFor_self x a hx
  have rs := rightFor_self y b hy
  cases r <;> cases q <;> cases p
  · exact ⟨x i,x j,x k,rfl,rfl,rfl⟩
  · exact ⟨leftFor x a k i,leftFor x a k j,y k,ls k i j,lc j k,lc i k⟩
  · exact ⟨leftFor x a j i,y j,leftFor x a j k,lc i j,
      (A.colour_converse _ _ _ _).trans (congrArg _ (lc k j)),ls j i k⟩
  · exact ⟨x i,rightFor y b i j,rightFor y b i k,rc i j,rs i j k,rc i k⟩
  · exact ⟨y i,leftFor x a i j,leftFor x a i k,
      (A.colour_converse _ _ _ _).trans (congrArg _ (lc j i)),ls i j k,
      (A.colour_converse _ _ _ _).trans (congrArg _ (lc k i))⟩
  · exact ⟨rightFor y b j i,x j,rightFor y b j k,
      (A.colour_converse _ _ _ _).trans (congrArg _ (rc j i)),rc j k,rs j i k⟩
  · exact ⟨rightFor y b k i,rightFor y b k j,x k,rs k i j,
      (A.colour_converse _ _ _ _).trans (congrArg _ (rc k j)),
      (A.colour_converse _ _ _ _).trans (congrArg _ (rc k i))⟩
  · exact ⟨y i,y j,y k,rfl,rfl,rfl⟩

def labels : Labels A (Slots.{v} (roles s t) 3) := by
  intro u w z z'
  rcases z with ⟨⟨⟨i,r⟩,hr⟩⟩; rcases z' with ⟨⟨⟨j,q⟩,hq⟩⟩
  subst u; subst w
  exact label x y a i j r q

include he hx hy in
theorem admissible : Admissible A (labels (A := A) x y a) := by
  constructor
  · rintro u ⟨⟨⟨i,r⟩,hr⟩⟩; subst u
    cases r <;> exact (A.identity_iff _ _ _).mpr rfl
  · rintro u w ⟨⟨⟨i,r⟩,hr⟩⟩ ⟨⟨⟨j,q⟩,hq⟩⟩; subst u; subst w
    exact label_conv x y a i j r q
  · rintro u w z ⟨⟨⟨i,r⟩,hr⟩⟩ ⟨⟨⟨j,q⟩,hq⟩⟩ ⟨⟨⟨k,p⟩,hp⟩⟩
    subst u; subst w; subst z
    exact label_triangle x y a b he hx hy i j k r q p

include he hx hy in
theorem realize_edit (hn : ∀ I : S → Type v, TriangleNormal A I) :
    ∃ z : Fin 3 → Site X (roles s t), ∀ i j r q,
      Read A (z i) (z j) r q = label x y a i j r q := by
  obtain ⟨f,hf⟩ := (admissible x y a b he hx hy).realize (slots_finite (roles s t) 3) (hn _)
  exact ⟨fun i r => f (roles s t r) (slot (roles s t) i r),
    fun i j r q => hf (roles s t r) (roles s t q) (slot (roles s t) i r) (slot (roles s t) j q)⟩

end Edit
section Sites
variable {c : A.Colour s t}

def fixed (o e : FineEdge s t c) : FixedSite A (site o.val.1 o.val.2) :=
  ⟨site e.val.1 e.val.2,by
    intro r q
    cases r <;> cases q
    · exact ((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm)
    · exact e.property.trans o.property.symm
    · exact (A.colour_converse _ _ _ _).trans ((congrArg _ (e.property.trans o.property.symm)).trans (A.colour_converse _ _ _ _).symm)
    · exact ((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm)⟩

/-- The four genuine cross-site colours determine the equivalence
    comparison of two fine edges for every invariant relation. -/
theorem pair_relation (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (E : Setoid (FineEdge s t c)) (hE : Invariant moveEdge E)
    (e f e' f' : FineEdge s t c)
    (he : ∀ r q, Read A (site e.val.1 e.val.2) (site f.val.1 f.val.2) r q =
      Read A (site e'.val.1 e'.val.2) (site f'.val.1 f'.val.2) r q)
    (hr : E.r e f) : E.r e' f' := by
  obtain ⟨g,hg,hg'⟩ := pair_align hh (fixed e e) (fixed e f) (fixed e e') (fixed e f')
    (funext fun r => funext fun q => he r q)
  have heq : moveEdge g e = e' := Subtype.ext (Prod.ext
    (congrArg (fun z : FixedSite A (site e.val.1 e.val.2) => z.val false) hg)
    (congrArg (fun z : FixedSite A (site e.val.1 e.val.2) => z.val true) hg))
  have hfeq : moveEdge g f = f' := Subtype.ext (Prod.ext
    (congrArg (fun z : FixedSite A (site e.val.1 e.val.2) => z.val false) hg')
    (congrArg (fun z : FixedSite A (site e.val.1 e.val.2) => z.val true) hg'))
  have h := hE g _ _ hr
  rwa [heq,hfeq] at h

variable (D : ∀ u, Data A u)
variable (hs : TwoPointClasses (D s).cut) (ht : TwoPointClasses (D t).cut)
variable (root : ∀ d : FineEdge s t c,
    (∀ a : X s, A.colour s t a d.val.2 = c ↔ (D s).cut.r d.val.1 a) ∧
    (∀ b : X t, A.colour s t d.val.1 b = c ↔ (D t).cut.r d.val.2 b))

def flipLeft (e : FineEdge s t c) : FineEdge s t c :=
  ⟨(cutMate hs e.val.1,e.val.2),((root e).1 _).mpr (cutMate_spec hs _).1⟩

def flipRight (e : FineEdge s t c) : FineEdge s t c :=
  ⟨(e.val.1,cutMate ht e.val.2),((root e).2 _).mpr (cutMate_spec ht _).1⟩

variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (E : Setoid (FineEdge s t c)) (hE : Invariant moveEdge E)

include hh hE in
/-- A left flip separating the E-class must change the left-to-right
    cross colour to any E-equivalent site in a different packet. -/
theorem left_changes (e f : FineEdge s t c)
    (hsep : ¬ (D s).cut.r e.val.1 f.val.1)
    (hr : E.r e f) (hflip : ¬ E.r (flipLeft D hs root e) f) :
    A.colour s t (cutMate hs e.val.1) f.val.2 ≠ A.colour s t e.val.1 f.val.2 := by
  intro h
  apply hflip
  apply pair_relation hh E hE e f (flipLeft D hs root e) f _ hr
  intro r q
  cases r <;> cases q
  · exact ((self_inactive D e.val.1 f.val.1 hsep).1 _ _ _ (cutMate_spec hs _).1 rfl).symm
  · exact h.symm
  · rfl
  · rfl

include hh hE in
/-- The symmetric argument uses right endpoint inactivity on a self edge. -/
theorem right_changes (e f : FineEdge s t c)
    (hsep : ¬ (D t).cut.r e.val.2 f.val.2)
    (hr : E.r e f) (hflip : ¬ E.r e (flipRight D ht root f)) :
    A.colour s t e.val.1 (cutMate ht f.val.2) ≠ A.colour s t e.val.1 f.val.2 := by
  intro h
  apply hflip
  apply pair_relation hh E hE e f e (flipRight D ht root f) _ hr
  intro r q
  cases r <;> cases q
  · rfl
  · exact h.symm
  · rfl
  · exact (right_inactive D (self_inactive D e.val.2 f.val.2 hsep).2 _ _ _ (cutMate_spec ht _).1 rfl).symm

include hh in
/-- The two changed cross colours must agree: each lies in the unique
    nontrivial left packet transposition. The fourth corner is also
    left-active, by the equivariance of the right mate map. -/
theorem cross_flips_agree (hi : Infinite (X s)) (hno : ¬ Coordinate.HasNAEObstruction A)
    (x : X s) (y : X t)
    (hl : A.colour s t (cutMate hs x) y ≠ A.colour s t x y)
    (hr : A.colour s t x (cutMate ht y) ≠ A.colour s t x y) :
    A.colour s t (cutMate hs x) y = A.colour s t x (cutMate ht y) := by
  have trans := full_edge_transitive hh
  let p := A.colour s t x y
  let l := A.colour s t (cutMate hs x) y
  let r := A.colour s t x (cutMate ht y)
  have hp : ¬ LeftInactive D p := fun h => hl (h x (cutMate hs x) y (cutMate_spec hs _).1 rfl)
  have hla : ¬ LeftInactive D l := fun h => hl (h (cutMate hs x) x y ((D s).cut.iseqv.symm (cutMate_spec hs _).1) rfl).symm
  have hra : ¬ LeftInactive D r := by
    intro h
    have he := h x (cutMate hs x) (cutMate ht y) (cutMate_spec hs _).1 rfl
    obtain ⟨g,_,hg⟩ := trans s t (x,cutMate ht y) (cutMate hs x,cutMate ht y) he.symm
    have gx : g.forward s x = cutMate hs x := congrArg Prod.fst hg
    have gy : g.forward t (cutMate ht y) = cutMate ht y := congrArg Prod.snd hg
    have gy' : g.forward t y = y := by
      calc
        g.forward t y = g.forward t (cutMate ht (cutMate ht y)) := by rw [cutMate_involutive ht y]
        _ = cutMate ht (g.forward t (cutMate ht y)) := cutMate_relabel ht (D t).invariant g _
        _ = y := by rw [gy,cutMate_involutive ht y]
    have he' := g.preserves s t x y
    rw [gx,gy'] at he'
    exact hl he'
  obtain ⟨d,_,hd⟩ := left_active_pair D hi trans hno p hp
  have el : l = d := ((hd l).mp hla).resolve_left hl
  have er : r = d := ((hd r).mp hra).resolve_left hr
  exact el.trans er.symm

end Sites

section Contradiction
variable {c : A.Colour s t}
variable (D : ∀ u, Data A u)

/-- Replacing one real representative by a point in the same bottom class
    preserves the complete self diagram of pairwise separated packets. -/
theorem self_replace {u : S} (x : Fin 3 → X u) (k : Fin 3) (a : X u)
    (ha : (D u).cut.r (x k) a)
    (sep : ∀ i j, i ≠ j → ¬ (D u).cut.r (x i) (x j)) (i j : Fin 3) :
    A.colour u u (if i = k then a else x i) (if j = k then a else x j) = A.colour u u (x i) (x j) := by
  by_cases hi : i = k <;> by_cases hj : j = k
  · subst i; subst j
    simpa using ((A.identity_iff u a a).mpr rfl).trans (((A.identity_iff u (x k) (x k)).mpr rfl).symm)
  · subst i
    simpa [hj] using (self_inactive D (x k) (x j) (sep k j (Ne.symm hj))).1 _ _ _ ha rfl
  · subst j
    simpa [hi] using right_inactive D (self_inactive D (x i) (x k) (sep i k hi)).2 _ _ _ ha rfl
  · simp [hi,hj]

variable (hs : TwoPointClasses (D s).cut) (ht : TwoPointClasses (D t).cut)
variable (root : ∀ d : FineEdge s t c,
    (∀ a : X s, A.colour s t a d.val.2 = c ↔ (D s).cut.r d.val.1 a) ∧
    (∀ b : X t, A.colour s t d.val.1 b = c ↔ (D t).cut.r d.val.2 b))
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ Coordinate.HasNAEObstruction A)
variable (E : Setoid (FineEdge s t c)) (hE : Invariant moveEdge E)

include hn hh hno hE in
/-- Three phase-compatible sites in distinct packets cannot have their
    phase separated by a two-point flip at each end. The contradiction is
    an actual six-slot triangle-normal realization. -/
theorem three_site_contradiction (hi : Infinite (X s)) (e : Fin 3 → FineEdge s t c)
    (sepS : ∀ i j, i ≠ j → ¬ (D s).cut.r (e i).val.1 (e j).val.1)
    (sepT : ∀ i j, i ≠ j → ¬ (D t).cut.r (e i).val.2 (e j).val.2)
    (h01 : E.r (e 0) (e 1)) (h12 : E.r (e 1) (e 2))
    (hL : ¬ E.r (flipLeft D hs root (e 0)) (e 0))
    (hR : ¬ E.r (e 2) (flipRight D ht root (e 2))) : False := by
  let x (i : Fin 3) := (e i).val.1
  let y (i : Fin 3) := (e i).val.2
  let a := cutMate hs (x 0)
  let b := cutMate ht (y 2)
  have h02 := E.iseqv.trans h01 h12
  have hlf : ¬ E.r (flipLeft D hs root (e 0)) (e 2) := fun h => hL (E.iseqv.trans h (E.iseqv.symm h02))
  have hrf : ¬ E.r (e 0) (flipRight D ht root (e 2)) := fun h => hR (E.iseqv.trans (E.iseqv.symm h02) h)
  have hl := left_changes D hs root hh E hE (e 0) (e 2) (sepS 0 2 (by decide)) h02 hlf
  have hr := right_changes D ht root hh E hE (e 0) (e 2) (sepT 0 2 (by decide)) h02 hrf
  have he : A.colour s t a (y 2) = A.colour s t (x 0) b :=
    cross_flips_agree D hs ht hh hi hno (x 0) (y 2) hl hr
  have hx (i j : Fin 3) : A.colour s s (editLeft x a i) (editLeft x a j) = A.colour s s (x i) (x j) :=
    self_replace D x 0 a (cutMate_spec hs _).1 sepS i j
  have hy (i j : Fin 3) : A.colour t t (editRight y b i) (editRight y b j) = A.colour t t (y i) (y j) :=
    self_replace D y 2 b (cutMate_spec ht _).1 sepT i j
  obtain ⟨z,hz⟩ := realize_edit x y a b he hx hy hn
  have within (i : Fin 3) : A.colour s t (z i false) (z i true) = c := by
    change Read A (z i) (z i) false true = c
    rw [hz i i false true]
    change cross x y a i i = c
    by_cases hj : i = 2
    · subst i; simpa [cross,editLeft,x,y] using (show A.colour s t (e 2).val.1 (e 2).val.2 = c from (e 2).property)
    · simpa [cross,hj,x,y] using (show A.colour s t (e i).val.1 (e i).val.2 = c from (e i).property)
  let d (i : Fin 3) : FineEdge s t c := ⟨(z i false,z i true),within i⟩
  have reads (i j : Fin 3) (r q : Bool) :
      Read A (site (d i).val.1 (d i).val.2) (site (d j).val.1 (d j).val.2) r q = label x y a i j r q := by
    cases r <;> cases q <;> exact hz i j _ _
  have orig01 : ∀ r q, Read A (site (e 0).val.1 (e 0).val.2) (site (e 1).val.1 (e 1).val.2) r q =
      Read A (site (d 0).val.1 (d 0).val.2) (site (d 1).val.1 (d 1).val.2) r q := by
    intro r q
    rw [reads]
    cases r <;> cases q
    · rfl
    · rfl
    · change A.colour t s (y 0) (x 1) = A.converse s t (cross x y a 1 0)
      exact A.colour_converse _ _ _ _
    · rfl
  have orig12 : ∀ r q, Read A (site (e 1).val.1 (e 1).val.2) (site (e 2).val.1 (e 2).val.2) r q =
      Read A (site (d 1).val.1 (d 1).val.2) (site (d 2).val.1 (d 2).val.2) r q := by
    intro r q
    rw [reads]
    cases r <;> cases q
    · rfl
    · rfl
    · change A.colour t s (y 1) (x 2) = A.converse s t (cross x y a 2 1)
      exact A.colour_converse _ _ _ _
    · rfl
  have hd02 := E.iseqv.trans (pair_relation hh E hE (e 0) (e 1) (d 0) (d 1) orig01 h01)
    (pair_relation hh E hE (e 1) (e 2) (d 1) (d 2) orig12 h12)
  apply hrf
  apply pair_relation hh E hE (d 0) (d 2) (e 0) (flipRight D ht root (e 2)) _ hd02
  intro r q
  rw [reads]
  cases r <;> cases q
  · rfl
  · exact he
  · change A.converse s t (cross x y a 2 0) = A.colour t s (y 0) (x 2)
    exact (A.colour_converse _ _ _ _).symm
  · exact (right_inactive D (self_inactive D (y 0) (y 2) (sepT 0 2 (by decide))).2 _ _ _ (cutMate_spec ht _).1 rfl).symm

end Contradiction

section FibreAssembly
universe u w
variable {T : Type u} {U : Type w}

/-- If every quotient class occurs in a fibre of at most two points,
    any nontrivial quotient separates the two points in that fibre. -/
theorem fibre_separates (E : Setoid T) (p : T → U) (d f : T)
    (surj : ∀ q : Quotient E, ∃ z, p z = p d ∧ Quotient.mk E z = q)
    (cover : ∀ z, p z = p d → z = d ∨ z = f)
    (nontr : ∃ z w, ¬ E.r z w) : ¬ E.r d f := by
  intro h
  have all (q : Quotient E) : q = Quotient.mk E d := by
    obtain ⟨z,hz,hq⟩ := surj q
    rcases cover z hz with rfl | rfl
    · exact hq.symm
    · exact hq.symm.trans (Quotient.sound (E.iseqv.symm h))
  obtain ⟨z,w,hzw⟩ := nontr
  exact hzw (Quotient.exact ((all (Quotient.mk E z)).trans (all (Quotient.mk E w)).symm))

variable {c : A.Colour s t}
variable (D : ∀ u, Data A u)
variable (hs : TwoPointClasses (D s).cut) (ht : TwoPointClasses (D t).cut)
variable (root : ∀ d : FineEdge s t c,
    (∀ a : X s, A.colour s t a d.val.2 = c ↔ (D s).cut.r d.val.1 a) ∧
    (∀ b : X t, A.colour s t d.val.1 b = c ↔ (D t).cut.r d.val.2 b))

theorem left_fibre_cover (d z : FineEdge s t c) (h : z.val.2 = d.val.2) :
    z = d ∨ z = flipLeft D hs root d := by
  have he : A.colour s t z.val.1 d.val.2 = c := by rw [← h]; exact z.property
  rcases (cutMate_spec hs d.val.1).2.2 z.val.1 ((root d).1 _ |>.mp he) with h' | h'
  · exact Or.inl (Subtype.ext (Prod.ext h' h))
  · exact Or.inr (Subtype.ext (Prod.ext h' h))

theorem right_fibre_cover (d z : FineEdge s t c) (h : z.val.1 = d.val.1) :
    z = d ∨ z = flipRight D ht root d := by
  have he : A.colour s t d.val.1 z.val.2 = c := by rw [← h]; exact z.property
  rcases (cutMate_spec ht d.val.2).2.2 z.val.2 ((root d).2 _ |>.mp he) with h' | h'
  · exact Or.inl (Subtype.ext (Prod.ext h h'))
  · exact Or.inr (Subtype.ext (Prod.ext h h'))

include root in
/-- Distinct first owner values force distinct second owner values in
    a matched orbital. The argument uses the full rooted fibres. -/
theorem separated_right (d z : FineEdge s t c) (h : ¬ (D s).cut.r d.val.1 z.val.1) :
    ¬ (D t).cut.r d.val.2 z.val.2 := by
  intro he
  have hc := ((root d).2 z.val.2).mpr he
  exact h ((D s).cut.iseqv.symm (((root z).1 d.val.1).mp hc))

include D hs ht root in
/-- Only the already-established fibre-surjectivity input is needed.
    No finite-index or orbit-support hypothesis is used in the packet
    contradiction. The actual three-site witnesses are selected here. -/
theorem paired_trivial_of_fibres
    (hn : ∀ I : S → Type v, TriangleNormal A I)
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ Coordinate.HasNAEObstruction A)
    (hi : Infinite (X s))
    (E : Setoid (FineEdge s t c)) (hE : Invariant moveEdge E)
    (surjS : ∀ x : X s, ∀ q : Quotient E, ∃ d : FineEdge s t c, d.val.1 = x ∧ Quotient.mk E d = q)
    (surjT : ∀ y : X t, ∀ q : Quotient E, ∃ d : FineEdge s t c, d.val.2 = y ∧ Quotient.mk E d = q) :
    ∀ a b, E.r a b := by
  classical
  intro a b
  by_contra hb
  have nontr : ∃ z w, ¬ E.r z w := ⟨a,b,hb⟩
  let _ : Infinite (D s).carrier := (D s).large hi
  let vals (i : Fin 3) : (D s).carrier := Infinite.natEmbedding (D s).carrier i.val
  have iv : Function.Injective vals := fun _ _ h => Fin.ext ((Infinite.natEmbedding (D s).carrier).injective h)
  have real (i : Fin 3) : ∃ x : X s, (D s).coord.value x = vals i := (D s).coord.onto (vals i)
  choose x hx using real
  have chooseE (i : Fin 3) : ∃ d : FineEdge s t c, d.val.1 = x i ∧ Quotient.mk E d = Quotient.mk E a :=
    surjS (x i) (Quotient.mk E a)
  choose e he using chooseE
  have sepS (i j : Fin 3) (hne : i ≠ j) : ¬ (D s).cut.r (e i).val.1 (e j).val.1 := by
    intro h
    have hh' := ((D s).kernel _ _).mp h
    rw [(he i).1,(he j).1,hx i,hx j] at hh'
    exact hne (iv hh')
  have sepT (i j : Fin 3) (hne : i ≠ j) : ¬ (D t).cut.r (e i).val.2 (e j).val.2 :=
    separated_right D root (e i) (e j) (sepS i j hne)
  have eq (i j : Fin 3) : E.r (e i) (e j) := Quotient.exact ((he i).2.trans (he j).2.symm)
  have hL : ¬ E.r (flipLeft D hs root (e 0)) (e 0) := fun h =>
    fibre_separates E (fun d => d.val.2) (e 0) (flipLeft D hs root (e 0))
      (surjT _) (fun z hz => left_fibre_cover D hs root (e 0) z hz) nontr (E.iseqv.symm h)
  have hR : ¬ E.r (e 2) (flipRight D ht root (e 2)) :=
    fibre_separates E (fun d => d.val.1) (e 2) (flipRight D ht root (e 2))
      (surjS _) (fun z hz => right_fibre_cover D ht root (e 2) z hz) nontr
  exact three_site_contradiction D hs ht root hn hh hno E hE hi e sepS sepT (eq 0 1) (eq 1 2) hL hR

end FibreAssembly

end
end NspFormalization.FinePacketCrossEdit
