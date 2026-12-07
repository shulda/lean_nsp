import NspFormalization.SafeBandProfiles

namespace NspFormalization.SafeBandUniform
open TopSlice CutRigidity CutSynchronization CutGeometry RankTransversal RankOrdered
open ReferenceRankPlacement TopCuts CutMapFactorization BinaryExtraction
open SafeComponentOrder SafeNativeRowCompiler SafeBandProfiles ExteriorProfiles
open OrderPlacement OrderPlacement.LocalOrder TwoBlockRepair
universe v y a
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {Y : Type y} (C : Chart A Y) {q r : Y}

def pointMove (g : Relabelling A) (hg : C.action.act g q = r) (t : S) : C.Point q t ≃ C.Point r t where
  toFun x := ⟨g.forward t x.val,by rw [C.forward_value g x.property,hg]⟩
  invFun x := ⟨g.backward t x.val,by rw [C.backward_value g x.property,← hg,C.action.inv_act]⟩
  left_inv x := Subtype.ext (g.backward_forward t x.val)
  right_inv x := Subtype.ext (g.forward_backward t x.val)

def conjugate (g : Relabelling A) (hg : C.action.act g q = r)
    (b : Relabelling (C.palette q)) : Relabelling (C.palette r) where
  forward t x := pointMove C g hg t (b.forward t ((pointMove C g hg t).symm x))
  backward t x := pointMove C g hg t (b.backward t ((pointMove C g hg t).symm x))
  backward_forward t x := by simp only [Equiv.symm_apply_apply,b.backward_forward,Equiv.apply_symm_apply]
  forward_backward t x := by simp only [Equiv.symm_apply_apply,b.forward_backward,Equiv.apply_symm_apply]
  preserves t u x z := by
    change A.colour t u (g.forward t (b.forward t ((pointMove C g hg t).symm x)).val)
      (g.forward u (b.forward u ((pointMove C g hg u).symm z)).val) = A.colour t u x.val z.val
    rw [g.preserves]
    change (C.palette q).colour t u (b.forward t ((pointMove C g hg t).symm x))
      (b.forward u ((pointMove C g hg u).symm z)) = _
    rw [b.preserves]
    change A.colour t u (g.backward t x.val) (g.backward u z.val) = _
    rw [← g.preserves t u (g.backward t x.val) (g.backward u z.val),g.forward_backward,g.forward_backward]

@[simp] theorem conjugate_forward (g : Relabelling A) (hg : C.action.act g q = r)
    (b : Relabelling (C.palette q)) (t : S) (x : C.Point q t) :
    (conjugate C g hg b).forward t (pointMove C g hg t x) = pointMove C g hg t (b.forward t x) := by
  change pointMove C g hg t (b.forward t ((pointMove C g hg t).symm (pointMove C g hg t x))) = _
  rw [Equiv.symm_apply_apply]

variable {ref : S} {K : Setoid (C.Point q ref)} {H : Setoid (C.Point r ref)}
variable (hK : IsTop (C.palette q) ref K) (hH : IsTop (C.palette r) ref H)
variable (p : C.Point q ref) (z : C.Point r ref)
variable (g : Relabelling A) (hg : C.action.act g q = r)
variable (hk : ∀ a b, H.r (pointMove C g hg ref a) (pointMove C g hg ref b) ↔ K.r a b)

def ownerMove : Owner (topAdjacent hK) p ≃ Owner (topAdjacent hH) z := by
  let f (x : Point (topAdjacent hK).upper p) : Point (topAdjacent hH).upper z :=
    ofClass (topAdjacent hH).upper z ⟨pointMove C g hg ref x.val,trivial⟩
  let b (x : Point (topAdjacent hH).upper z) : Point (topAdjacent hK).upper p :=
    ofClass (topAdjacent hK).upper p ⟨(pointMove C g hg ref).symm x.val,trivial⟩
  refine ⟨Quotient.map f (fun x y he => (hk x.val y.val).mpr he),Quotient.map b ?_,?_,?_⟩
  · intro x y he
    apply (hk ((pointMove C g hg ref).symm x.val) ((pointMove C g hg ref).symm y.val)).mp
    rwa [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  · intro x; refine Quotient.inductionOn x (fun a => ?_)
    exact congrArg (Quotient.mk _) (Subtype.ext ((pointMove C g hg ref).symm_apply_apply a.val))
  · intro x; refine Quotient.inductionOn x (fun a => ?_)
    exact congrArg (Quotient.mk _) (Subtype.ext ((pointMove C g hg ref).apply_symm_apply a.val))

@[simp] theorem ownerMove_top (x : C.Point q ref) :
    ownerMove C hK hH p z g hg hk (topValue hK p x) = topValue hH z (pointMove C g hg ref x) := rfl

theorem topValue_surjective : Function.Surjective (topValue hK p) := by
  intro x
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
  exact ⟨a.val,congrArg (Quotient.mk _) (Subtype.ext rfl)⟩


section Conjugation
open OrbitAvoidance

include hg in
theorem inverse_parent : C.action.act g⁻¹ r = q := by rw [← hg,C.action.inv_act]

@[simp] theorem inverse_point (t : S) (x : C.Point r t) :
    pointMove C g⁻¹ (inverse_parent C g hg) t x = (pointMove C g hg t).symm x := rfl

private theorem relabel_ext {Z : S → Type v} {P : Palette.{0,v,0} S Z}
    (a b : Relabelling P) (h : a.forward = b.forward) : a = b := by
  have hb : a.backward = b.backward := by
    funext s x
    calc
      a.backward s x = a.backward s (a.forward s (b.backward s x)) := by rw [h,b.forward_backward]
      _ = b.backward s x := a.backward_forward s _
  cases a; cases b; cases h; cases hb; rfl

theorem conjugate_surjective : Function.Surjective (conjugate C g hg) := by
  intro b
  refine ⟨conjugate C g⁻¹ (inverse_parent C g hg) b,relabel_ext _ _ ?_⟩
  funext t x
  let e := pointMove C g hg t
  obtain ⟨a,rfl⟩ := e.surjective x
  rw [conjugate_forward]
  change e (pointMove C g⁻¹ (inverse_parent C g hg) t (b.forward t
    ((pointMove C g⁻¹ (inverse_parent C g hg) t).symm a))) = b.forward t (e a)
  have hi : pointMove C g⁻¹ (inverse_parent C g hg) t = e.symm := by ext x; rfl
  rw [hi,Equiv.symm_symm,Equiv.apply_symm_apply]

end Conjugation

variable (D : Data (topAdjacent hK) p) (U : Data (topAdjacent hH) z)

/-- The actual order action on a real top readout. -/
theorem act_top (b : Relabelling (C.palette q)) (x : C.Point q ref) :
    let _ := D.ownerOrder;
    nativeAct C q hK p D b (topValue hK p x) = topValue hK p (b.forward ref x) := rfl

theorem ownerMove_equivariant :
    let _ := D.ownerOrder;
    let _ := U.ownerOrder;
    Equivariant (nativeAct C q hK p D) (fun b => nativeAct C r hH z U (conjugate C g hg b))
      (ownerMove C hK hH p z g hg hk) := by
  let _ := D.ownerOrder
  let _ := U.ownerOrder
  dsimp only
  intro b x
  obtain ⟨a,rfl⟩ := topValue_surjective C hK p x
  change ownerMove C hK hH p z g hg hk (nativeAct C q hK p D b (topValue hK p a)) =
    nativeAct C r hH z U (conjugate C g hg b) (ownerMove C hK hH p z g hg hk (topValue hK p a))
  rw [act_top,ownerMove_top,ownerMove_top,act_top,conjugate_forward]

variable [Finite (A.Colour ref ref)]
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
include hh hk in
/-- An actual parent motion extends to a signed transport of the two
    completions, without requiring the chosen local orientations to agree. -/
theorem completion_between :
    let _ := D.ownerOrder;
    let _ := U.ownerOrder;
    Nonempty (Transport (nativeAct C q hK p D) (fun b => nativeAct C r hH z U (conjugate C g hg b))) := by
  let _ := D.ownerOrder
  let _ := U.ownerOrder
  let _ := D.dense
  let _ := D.noMin
  let _ := D.noMax
  let _ := U.dense
  let _ := U.noMin
  let _ := U.noMax
  let a := nativeAct C q hK p D
  let b := fun u => nativeAct C r hH z U (conjugate C g hg u)
  let e := ownerMove C hK hH p z g hg hk
  let f := OpenCut.principal ∘ e
  have he : Equivariant a b e := ownerMove_equivariant C hK hH p z g hg hk D U
  have hf : Equivariant a (cutAction b) f := by
    intro u x
    change OpenCut.principal (e (a u x)) = OpenCut.map (b u) (OpenCut.principal (e x))
    rw [he u x,OpenCut.map_principal]
  have hd : DenseImage f := by
    intro L V h
    obtain ⟨x,hx,hy⟩ := OpenCut.principal_dense h
    obtain ⟨w,rfl⟩ := e.surjective x
    exact ⟨w,hx,hy⟩
  have hu : UniqueOrder a := (OrderedRankActions.global_inputs D (C.homogeneous hh q) (fun _ _ => trivial)).2.2.2
  obtain ⟨T,_⟩ := CutSynchronization.extend a b f hf hd
    (monotone_or_antitone a (cutAction b) hu f (OpenCut.principal_strictMono.injective.comp e.injective) hf)
  exact ⟨T⟩


section Readings
variable {Q R : Type v} [LinearOrder Q] [LinearOrder R]
variable {act : CutRigidity.Action (Relabelling (C.palette q)) Q}
variable {tar : CutRigidity.Action (Relabelling (C.palette r)) R}
variable (T : Transport act (fun b => tar (conjugate C g hg b)))

/-- Transport the whole equivariant reading, not only its values at the
    endpoints of a particular edge. -/
def movedReading {t : S} (f : C.Point q t → OpenCut Q) : C.Point r t → OpenCut R :=
  fun y => T.equiv (f ((pointMove C g hg t).symm y))

theorem movedReading_equivariant {t : S} (f : C.Point q t → OpenCut Q)
    (hf : ∀ b x, f (b.forward t x) = cutAction act b (f x)) :
    ∀ b y, movedReading C g hg T f (b.forward t y) = cutAction tar b (movedReading C g hg T f y) := by
  intro b y
  obtain ⟨a,rfl⟩ := (pointMove C g hg t).surjective y
  obtain ⟨c,rfl⟩ := conjugate_surjective C g hg b
  rw [conjugate_forward]
  unfold movedReading
  simp only [Equiv.symm_apply_apply]
  rw [hf]
  exact T.commutes c (f a)

include T in
theorem reading_exists_between (t : S) : HasReading C q act t ↔ HasReading C r tar t := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨movedReading C g hg T f,movedReading_equivariant C g hg T f hf⟩
  · rintro ⟨f,hf⟩
    refine ⟨fun x => T.equiv.symm (f (pointMove C g hg t x)),?_⟩
    intro b x
    change T.equiv.symm (f (pointMove C g hg t (b.forward t x))) =
      cutAction act b (T.equiv.symm (f (pointMove C g hg t x)))
    rw [← conjugate_forward C g hg b t x,hf]
    exact T.symm.commutes b (f (pointMove C g hg t x))

include hg in
theorem parent_move_iff (t : S) (x : X t) :
    C.value t (g.forward t x) = some r ↔ C.value t x = some q := by
  constructor
  · intro hx
    have hb := C.backward_value g hx
    rwa [g.backward_forward,inverse_parent C g hg] at hb
  · intro hx
    rw [C.forward_value g hx,hg]

variable (base : OpenCut Q) (base' : OpenCut R)
variable (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable {s : S} (p₁ : C.Point q s) (p₂ : C.Point r s)

include T in
theorem domain_move_iff (t : S) (x : X t) :
    (localOrder C r tar base' hh p₂).Domain t (g.forward t x) ↔
    (localOrder C q act base hh p₁).Domain t x := by
  rw [SafeComponentOrder.local_domain,SafeComponentOrder.local_domain]
  exact and_congr (parent_move_iff C g hg t x) (reading_exists_between C g hg T t).symm

/-- The selected readings agree after the signed transport whenever the
    actual target reading is unique. -/
theorem sliceValue_move {t : S} (x : C.Point q t) (hx : HasReading C q act t)
    (unique : ∀ f k : C.Point r t → OpenCut R,
      (∀ b y, f (b.forward t y) = cutAction tar b (f y)) →
      (∀ b y, k (b.forward t y) = cutAction tar b (k y)) → f = k) :
    sliceValue C r tar base' t (pointMove C g hg t x) = T.equiv (sliceValue C q act base t x) := by
  have hy := (reading_exists_between C g hg T t).mp hx
  have h := unique (sliceValue C r tar base' t) (movedReading C g hg T (sliceValue C q act base t))
    (sliceValue_equivariant C r tar base' hy)
    (movedReading_equivariant C g hg T _ (sliceValue_equivariant C q act base hx))
  rw [h]
  simp only [movedReading,Equiv.symm_apply_apply]

end Readings

section Profiles
variable {J J' : S → Type v} {f : Assignment J X} {f' : Assignment J' X}
variable {Q R : Type a} [LinearOrder Q] [LinearOrder R]
variable (L : LocalOrder A f Q) (M : LocalOrder A f' R)
variable (D₁ : DomainReader L) (D₂ : DomainReader M)

/-- The strict palette does not record an orientation. -/
def StrictPalette (s t : S) (c : A.Colour s t) : Prop :=
  ∃ x y, L.Domain s x ∧ L.Domain t y ∧ L.value s x ≠ L.value t y ∧ A.colour s t x y = c

theorem strict_iff_sign {s t : S} {c : A.Colour s t} :
    StrictPalette L s t c ↔ ∃ b : Bool, SignRealized L b c := by
  constructor
  · rintro ⟨x,y,hx,hy,hne,hc⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨true,x,y,hx,hy,h,hc⟩
    · exact ⟨false,x,y,hx,hy,h,hc⟩
  · rintro ⟨b,x,y,hx,hy,h,hc⟩
    cases b
    · exact ⟨x,y,hx,hy,ne_of_gt h,hc⟩
    · exact ⟨x,y,hx,hy,ne_of_lt h,hc⟩

variable (a₀ : Relabelling A)
/-- Only domain and distinctness transport is needed to compare profiles;
    equality of the arbitrary chosen orientations is not needed. -/
structure ComponentMotion : Prop where
  domain : ∀ t x, M.Domain t (a₀.forward t x) ↔ L.Domain t x
  distinct : ∀ s t x y, L.Domain s x → L.Domain t y →
    (M.value s (a₀.forward s x) ≠ M.value t (a₀.forward t y) ↔ L.value s x ≠ L.value t y)

variable (H₀ : ComponentMotion L M a₀)
include H₀ in
theorem strictPalette_between (s t : S) (c : A.Colour s t) :
    StrictPalette L s t c ↔ StrictPalette M s t c := by
  constructor
  · rintro ⟨x,y,hx,hy,hne,hc⟩
    exact ⟨a₀.forward s x,a₀.forward t y,(H₀.domain s x).mpr hx,(H₀.domain t y).mpr hy,
      (H₀.distinct s t x y hx hy).mpr hne,(a₀.preserves s t x y).trans hc⟩
  · rintro ⟨x,y,hx,hy,hne,hc⟩
    let x' := a₀.backward s x
    let y' := a₀.backward t y
    have ex : a₀.forward s x' = x := a₀.forward_backward s x
    have ey : a₀.forward t y' = y := a₀.forward_backward t y
    have hx' := (H₀.domain s x').mp (ex.symm ▸ hx)
    have hy' := (H₀.domain t y').mp (ey.symm ▸ hy)
    refine ⟨x',y',hx',hy',(H₀.distinct s t x' y' hx' hy').mp ?_,?_⟩
    · rwa [ex,ey]
    · rw [← a₀.preserves,ex,ey,hc]

variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
include H₀ hom in
/-- The same profile on every realized strict fine colour is obtained in
    either parent by moving actual exterior witnesses. -/
theorem profile_between {s t : S} {c : A.Colour s t} (hc : StrictPalette L s t c) (e : Entry A s t) :
    (exteriorRule L D₁).Profile () c e ↔ (exteriorRule M D₂).Profile () c e := by
  obtain ⟨x,y,hx,hy,hne,rfl⟩ := hc
  have hx' := (H₀.domain s x).mpr hx
  have hy' := (H₀.domain t y).mpr hy
  have hn' := (H₀.distinct s t x y hx hy).mpr hne
  rw [profile_iff_exterior L D₁ hom hx hy hne]
  rw [← a₀.preserves s t x y,profile_iff_exterior M D₂ hom hx' hy' hn']
  constructor
  · rintro ⟨w,hw,hxw,hyw⟩
    exact ⟨a₀.forward e.1 w,fun h => hw ((H₀.domain e.1 w).mp h),
      (a₀.preserves s e.1 x w).trans hxw,(a₀.preserves t e.1 y w).trans hyw⟩
  · rintro ⟨w,hw,hxw,hyw⟩
    let u := a₀.backward e.1 w
    have hu : a₀.forward e.1 u = w := a₀.forward_backward e.1 w
    refine ⟨u,fun h => hw (hu ▸ (H₀.domain e.1 u).mpr h),?_,?_⟩
    · rw [← a₀.preserves s e.1 x u,hu,hxw]
    · rw [← a₀.preserves t e.1 y u,hu,hyw]

include H₀ hom in
theorem includes_between {s t : S} {c d : A.Colour s t}
    (hc : StrictPalette L s t c) (hd : StrictPalette L s t d) :
    (exteriorRule L D₁).Includes () c d ↔ (exteriorRule M D₂).Includes () c d := by
  constructor
  · intro h e he
    exact (profile_between L M D₁ D₂ a₀ H₀ hom hd e).mp (h e ((profile_between L M D₁ D₂ a₀ H₀ hom hc e).mpr he))
  · intro h e he
    exact (profile_between L M D₁ D₂ a₀ H₀ hom hd e).mpr (h e ((profile_between L M D₁ D₂ a₀ H₀ hom hc e).mp he))

include H₀ hom in
/-- In particular, maximality of realized strict profiles is independent
    of the chosen actual parent and orientation. -/
theorem maximal_between {s t : S} {c : A.Colour s t} (hc : StrictPalette L s t c) :
    TwoBlockRepair.BlockPair.Maximal (C := L) (R := exteriorRule L D₁) (level := ()) c ↔
    TwoBlockRepair.BlockPair.Maximal (C := M) (R := exteriorRule M D₂) (level := ()) c := by
  constructor
  · intro h d hd hi
    have hd' := (strictPalette_between L M a₀ H₀ s t d).mpr ((strict_iff_sign M).mpr hd)
    exact (includes_between L M D₁ D₂ a₀ H₀ hom hd' hc).mp
      (h d ((strict_iff_sign L).mp hd') ((includes_between L M D₁ D₂ a₀ H₀ hom hc hd').mpr hi))
  · intro h d hd hi
    have hd' := (strict_iff_sign L).mpr hd
    exact (includes_between L M D₁ D₂ a₀ H₀ hom hd' hc).mpr
      (h d ((strict_iff_sign M).mp ((strictPalette_between L M a₀ H₀ s t d).mp hd'))
        ((includes_between L M D₁ D₂ a₀ H₀ hom hc hd').mp hi))

end Profiles

section NativeMotion
open Cslib.Complexity CoordinateForest
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)]
variable (hn : ∀ I : S → Type v, TriangleNormal A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (ht : Hom.Transitive C.action)
omit [Finite (A.Colour ref ref)] in
include hh hk hn hno ht in
/-- The actual native components are carried into one another. The
    uniqueness theorem for native real readings discharges the comparison
    of the chosen cut values; it is not an extra premise. -/
theorem native_motion :
    let _ := D.ownerOrder;
    let _ := U.ownerOrder;
    ComponentMotion (nativeOrder C q hK p D hh) (nativeOrder C r hH z U hh) g := by
  let _ := D.ownerOrder
  let _ := U.ownerOrder
  let _ := D.dense
  let _ := D.noMin
  let _ := D.noMax
  let _ := U.dense
  let _ := U.noMin
  let _ := U.noMax
  let a := nativeAct C q hK p D
  let b := nativeAct C r hH z U
  let base := nativeBase C q hK p D
  let base' := nativeBase C r hH z U
  let L := nativeOrder C q hK p D hh
  let M := nativeOrder C r hH z U hh
  change ComponentMotion L M g
  obtain ⟨T⟩ := completion_between C hK hH p z g hg hk D U hh
  have dom (t : S) (x : X t) : M.Domain t (g.forward t x) ↔ L.Domain t x :=
    domain_move_iff C g hg T base base' hh p z t x
  let : ∀ t, Countable (C.Point r t) := fun _ => Function.Injective.countable Subtype.val_injective
  let : ∀ t u, Finite ((C.palette r).Colour t u) := fun _ _ => inferInstanceAs (Finite (A.Colour _ _))
  have hnC : ∀ I : S → Type v, TriangleNormal (C.palette r) I := fun I => C.triangleNormal ht hn (full_edge_transitive hh) r I
  have hhC := C.homogeneous hh r
  have hnoC := StandardTopSlice.nonhard C r z (full_edge_transitive hh) hno
  have mv (t : S) (x : X t) (hx : L.Domain t x) : M.value t (g.forward t x) = T.equiv (L.value t x) := by
    obtain ⟨hparent,hr⟩ := (SafeComponentOrder.local_domain C q a base hh p t x).mp hx
    let x' : C.Point q t := ⟨x,hparent⟩
    let y' := pointMove C g hg t x'
    have unique (f k : C.Point r t → OpenCut (Owner (topAdjacent hH) z))
        (ef : ∀ b y, f (b.forward t y) = cutAction (nativeAct C r hH z U) b (f y))
        (ek : ∀ b y, k (b.forward t y) = cutAction (nativeAct C r hH z U) b (k y)) : f = k :=
      SafeTopAnchor.reading_unique U (fun _ _ => trivial) hnC hhC hnoC y' f k ef ek
    change SafeComponentOrder.value C r b base' t y'.val = T.equiv (SafeComponentOrder.value C q a base t x'.val)
    rw [value_of_slice C r b base' y',value_of_slice C q a base x']
    exact sliceValue_move C g hg T base base' x' hr unique
  refine ⟨dom,?_⟩
  intro t u x y hx hy
  rw [mv t x hx,mv u y hy]
  exact not_congr T.equiv.injective.eq_iff

end NativeMotion

section AdjacentRank
open Cslib.Complexity CoordinateForest
variable {s : S} {E F : Setoid (X s)} (h : Adjacent (A := A) E F)
variable (o o' : X s)
variable (hf : ∀ x : X s, C.value s x = some q ↔ F.r o x)
variable (hf' : ∀ x : X s, C.value s x = some r ↔ F.r o' x)
variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (U₁ : SafeSliceAnchorApplication.SliceData C q h o hf hom)
variable (U₂ : SafeSliceAnchorApplication.SliceData C r h o' hf' hom)
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)]
variable (normal : ∀ I : S → Type v, TriangleNormal A I)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (trans : Hom.Transitive C.action)
include normal nonhard trans in
/-- For the same actual adjacent rank, no extra compatibility of the
    two selected slice certificates is required. -/
theorem adjacent_motion :
    let _ := U₁.ownerOrder;
    let _ := U₂.ownerOrder;
    ∃ a : Relabelling A, ComponentMotion
      (SafeNativeMenu.component C q h o hf hom U₁) (SafeNativeMenu.component C r h o' hf' hom U₂) a := by
  let _ := U₁.ownerOrder
  let _ := U₂.ownerOrder
  let K := SafeSliceRank.top C q h o hf hom
  let H := SafeSliceRank.top C r h o' hf' hom
  let p := SafeSliceRank.base C q o hf
  let z := SafeSliceRank.base C r o' hf'
  change ∃ a : Relabelling A, ComponentMotion (nativeOrder C q K p U₁ hom) (nativeOrder C r H z U₂ hom) a
  obtain ⟨a,ha⟩ := trans q r
  have hk (x y : C.Point q s) : (SafeSliceRank.cut C r (E := E)).r (pointMove C a ha s x) (pointMove C a ha s y) ↔
      (SafeSliceRank.cut C q (E := E)).r x y := by
    exact h.lower _ _ _ _ (a.preserves s s x.val y.val)
  exact ⟨a,native_motion C K H p z a ha hk U₁ U₂ hom normal nonhard trans⟩

include normal nonhard trans in
/-- Uniform strict palette, profile membership and maximality on the
    actually realized hidden colours of the selected component type. -/
theorem adjacent_uniform :
    let _ := U₁.ownerOrder;
    let _ := U₂.ownerOrder;
    let L := SafeNativeMenu.component C q h o hf hom U₁;
    let M := SafeNativeMenu.component C r h o' hf' hom U₂;
    let D₁ := componentReader C q h o hf hom U₁;
    let D₂ := componentReader C r h o' hf' hom U₂;
    ∀ t u (c : A.Colour t u), (StrictPalette L t u c ↔ StrictPalette M t u c) ∧
      (StrictPalette L t u c →
        (∀ e : Entry A t u, (exteriorRule L D₁).Profile () c e ↔ (exteriorRule M D₂).Profile () c e) ∧
        (TwoBlockRepair.BlockPair.Maximal (C := L) (R := exteriorRule L D₁) (level := ()) c ↔
          TwoBlockRepair.BlockPair.Maximal (C := M) (R := exteriorRule M D₂) (level := ()) c)) := by
  let _ := U₁.ownerOrder
  let _ := U₂.ownerOrder
  let L := SafeNativeMenu.component C q h o hf hom U₁
  let M := SafeNativeMenu.component C r h o' hf' hom U₂
  let D₁ := componentReader C q h o hf hom U₁
  let D₂ := componentReader C r h o' hf' hom U₂
  change ∀ t u (c : A.Colour t u), (StrictPalette L t u c ↔ StrictPalette M t u c) ∧
    (StrictPalette L t u c →
      (∀ e : Entry A t u, (exteriorRule L D₁).Profile () c e ↔ (exteriorRule M D₂).Profile () c e) ∧
      (TwoBlockRepair.BlockPair.Maximal (C := L) (R := exteriorRule L D₁) (level := ()) c ↔
        TwoBlockRepair.BlockPair.Maximal (C := M) (R := exteriorRule M D₂) (level := ()) c))
  obtain ⟨a,ha⟩ := adjacent_motion C h o o' hf hf' hom U₁ U₂ normal nonhard trans
  intro t u c
  exact ⟨strictPalette_between L M a ha t u c,fun hc =>
    ⟨fun e => profile_between L M D₁ D₂ a ha hom hc e,maximal_between L M D₁ D₂ a ha hom hc⟩⟩

end AdjacentRank

section NativeParent
open Cslib.Complexity
variable {s : S} {E F : Setoid (X s)} (h : Adjacent (A := A) E F)
variable (o o' : X s)
variable [Finite S] [DecidableEq S] [∀ t u, Finite (A.Colour t u)] [∀ t, Countable (X t)]
variable (normal : ∀ I : S → Type v, TriangleNormal A I)
variable (hom : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
variable (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (floorF : AboveFloor A s F)
variable (U₁ : SafeSliceAnchorApplication.SliceData (SafeParentChart.chart h.upper) (Quotient.mk F o) h o
  (SafeSliceAnchorApplication.parentFibre h o hom nonhard floorF) hom)
variable (U₂ : SafeSliceAnchorApplication.SliceData (SafeParentChart.chart h.upper) (Quotient.mk F o') h o'
  (SafeSliceAnchorApplication.parentFibre h o' hom nonhard floorF) hom)
include normal in
/-- The uniform profile statement for the actual above-floor parent
    chart. Neither a uniform profile rule nor a common orientation is
    an extra hypothesis. -/
theorem parent_uniform :
    let _ := U₁.ownerOrder;
    let _ := U₂.ownerOrder;
    let C := SafeParentChart.chart h.upper;
    let q := Quotient.mk F o;
    let r := Quotient.mk F o';
    let hf := SafeSliceAnchorApplication.parentFibre h o hom nonhard floorF;
    let hf' := SafeSliceAnchorApplication.parentFibre h o' hom nonhard floorF;
    let L := SafeNativeMenu.component C q h o hf hom U₁;
    let M := SafeNativeMenu.component C r h o' hf' hom U₂;
    let D₁ := componentReader C q h o hf hom U₁;
    let D₂ := componentReader C r h o' hf' hom U₂;
    ∀ t u (c : A.Colour t u), (StrictPalette L t u c ↔ StrictPalette M t u c) ∧
      (StrictPalette L t u c →
        (∀ e : Entry A t u, (exteriorRule L D₁).Profile () c e ↔ (exteriorRule M D₂).Profile () c e) ∧
        (TwoBlockRepair.BlockPair.Maximal (C := L) (R := exteriorRule L D₁) (level := ()) c ↔
          TwoBlockRepair.BlockPair.Maximal (C := M) (R := exteriorRule M D₂) (level := ()) c)) := by
  let _ := U₁.ownerOrder
  let _ := U₂.ownerOrder
  exact adjacent_uniform (SafeParentChart.chart h.upper) h o o'
    (SafeSliceAnchorApplication.parentFibre h o hom nonhard floorF)
    (SafeSliceAnchorApplication.parentFibre h o' hom nonhard floorF) hom U₁ U₂ normal nonhard
    (SafeParentChart.chart_transitive h.upper (full_edge_transitive hom))

end NativeParent

end NspFormalization.SafeBandUniform
