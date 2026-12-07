import NspFormalization.FinitaryOwnerTransport
import NspFormalization.OrbitAvoidance
import NspFormalization.CoordinateEssentiality
import NspFormalization.CoordinateForest

namespace NspFormalization.RelativeKernelGlobalization
noncomputable section
open OrbitAvoidance CoordinateForest
universe u v w
variable {G : Type u} [Group G] {D : Type v} {U : Type w}
variable (T : Action G D) (V : Action G U) (p : Hom T V) (o : U)

abbrev Fibre := {x : D // p x = o}

def fibreMove (g : G) (hg : V.act g o = o) (x : Fibre T V p o) : Fibre T V p o :=
  ⟨T.act g x.val, by rw [p.equivariant,x.property,hg]⟩

variable (K : Setoid (Fibre T V p o))

def FibreInvariant : Prop := ∀ g (hg : V.act g o = o) x y,
  K.r x y → K.r (fibreMove T V p o g hg x) (fibreMove T V p o g hg y)

def Extended (x y : D) : Prop := ∃ (g : G) (a b : Fibre T V p o),
  K.r a b ∧ T.act g a.val = x ∧ T.act g b.val = y

theorem extended_parent {x y : D} (h : Extended T V p o K x y) : p x = p y := by
  obtain ⟨g,a,b,_,rfl,rfl⟩ := h
  rw [p.equivariant,p.equivariant,a.property,b.property]

theorem extended_move (g : G) {x y : D} (h : Extended T V p o K x y) :
    Extended T V p o K (T.act g x) (T.act g y) := by
  obtain ⟨a,b,c,h,hab,hac⟩ := h
  exact ⟨g*a,b,c,h,by rw [T.mul_act,hab],by rw [T.mul_act,hac]⟩

theorem extended_symm {x y : D} (h : Extended T V p o K x y) : Extended T V p o K y x := by
  obtain ⟨g,a,b,h,ha,hb⟩ := h
  exact ⟨g,b,a,K.iseqv.symm h,hb,ha⟩

theorem extended_fibre (hK : FibreInvariant T V p o K) (a b : Fibre T V p o) :
    Extended T V p o K a.val b.val ↔ K.r a b := by
  constructor
  · rintro ⟨g,x,y,h,hx,hy⟩
    have hg : V.act g o = o := by
      calc
        V.act g o = V.act g (p x.val) := congrArg (V.act g) x.property.symm
        _ = p (T.act g x.val) := (p.equivariant g x.val).symm
        _ = o := hx ▸ a.property
    have ha : fibreMove T V p o g hg x = a := Subtype.ext hx
    have hb : fibreMove T V p o g hg y = b := Subtype.ext hy
    simpa only [ha,hb] using hK g hg x y h
  · intro h
    exact ⟨1,a,b,h,T.one_act _,T.one_act _⟩

theorem extended_trans (hK : FibreInvariant T V p o K) {x y z : D}
    (hxy : Extended T V p o K x y) (hyz : Extended T V p o K y z) : Extended T V p o K x z := by
  obtain ⟨g,a,b,hab,ha,hb⟩ := hxy
  obtain ⟨k,c,d,hcd,hc,hd⟩ := hyz
  have hbc : T.act (g⁻¹*k) c.val = b.val := by rw [T.mul_act,hc,← hb,T.inv_act]
  have hfix : V.act (g⁻¹*k) o = o := by
    calc
      V.act (g⁻¹*k) o = V.act (g⁻¹*k) (p c.val) := congrArg (V.act (g⁻¹*k)) c.property.symm
      _ = p (T.act (g⁻¹*k) c.val) := (p.equivariant _ _).symm
      _ = o := hbc ▸ b.property
  let d' := fibreMove T V p o (g⁻¹*k) hfix d
  have he : fibreMove T V p o (g⁻¹*k) hfix c = b := Subtype.ext hbc
  have hbd : K.r b d' := by
    have h := hK (g⁻¹*k) hfix c d hcd
    rw [he] at h
    exact h
  refine ⟨g,a,d',K.iseqv.trans hab hbd,ha,?_⟩
  change T.act g (T.act (g⁻¹*k) d.val) = z
  rw [← T.mul_act,← mul_assoc,mul_inv_cancel,one_mul,hd]

theorem extended_refl (ht : Hom.Transitive V) (x : D) : Extended T V p o K x x := by
  obtain ⟨g,hg⟩ := ht o (p x)
  let a : Fibre T V p o := ⟨T.act g⁻¹ x,by rw [p.equivariant,← hg,V.inv_act]⟩
  exact ⟨g,a,a,K.iseqv.refl a,T.act_inv g x,T.act_inv g x⟩

def extend (ht : Hom.Transitive V) (hK : FibreInvariant T V p o K) : Setoid D where
  r := Extended T V p o K
  iseqv := ⟨extended_refl T V p o K ht,extended_symm T V p o K,extended_trans T V p o K hK⟩

end
end NspFormalization.RelativeKernelGlobalization

namespace NspFormalization.RelativeKernelGlobalization
noncomputable section
open OrbitAvoidance CoordinateForest CoordinateCharts CutGeometry
open RelativeOperations BinaryExtraction FinitaryImplications FinitarySiteTransport TransportQuotient
open RelativeSiteRecurrence FinitaryOwnerTransport
universe v y
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} {Y : Type y} {B : Palette Unit (fun _ => Y)}
variable (Q : Coordinate A s B) (E : Setoid Y) (hE : ColourInvariant (B.colour () ()) E) (o : Y)
variable (r t : B.Colour () ()) (hne : r ≠ t)

def word : Word B := ⟨(),(),r,t,hne⟩
def classWord : Word (classPalette B E o) := ⟨(),(),r,t,hne⟩
abbrev Global := Domain (word r t hne)
abbrev LocalSite := Domain (classWord E o r t hne)

/-- Actual action on the global owner two-colour domain. -/
def globalAction : OrbitAvoidance.Action (Relabelling A) (Global r t hne) where
  act g z := ⟨(Q.actionMap g z.val.1,Q.actionMap g z.val.2),by
    change B.colour () () (Q.actionMap g z.val.1) (Q.actionMap g z.val.2) = r ∨
      B.colour () () (Q.actionMap g z.val.1) (Q.actionMap g z.val.2) = t
    rw [Q.actionMap_preserves]
    exact z.property⟩
  one_act z := Subtype.ext (Prod.ext ((coordinateAction Q).one_act _) ((coordinateAction Q).one_act _))
  mul_act g k z := Subtype.ext (Prod.ext ((coordinateAction Q).mul_act g k _) ((coordinateAction Q).mul_act g k _))

def parentAction : OrbitAvoidance.Action (Relabelling A) (Quotient E) where
  act := cutAct Q E hE
  one_act q := by
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective q
    exact congrArg (Quotient.mk E) ((coordinateAction Q).one_act x)
  mul_act g k q := by
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective q
    exact congrArg (Quotient.mk E) ((coordinateAction Q).mul_act g k x)

def parentHom : Hom (globalAction Q r t hne) (parentAction Q E hE) where
  toFun z := Quotient.mk E z.val.1
  equivariant _ _ := rfl

abbrev SiteFibre := Fibre (globalAction Q r t hne) (parentAction Q E hE) (parentHom Q E hE r t hne) (Quotient.mk E o)

variable (inside : ∀ z : Global r t hne, E.r z.val.1 z.val.2)

def forget (z : LocalSite E o r t hne) : Global r t hne :=
  ⟨(z.val.1.val,z.val.2.val),z.property⟩

theorem forget_injective : Function.Injective (forget E o r t hne) := by
  intro x y he
  exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun z : Global r t hne => z.val.1) he))
    (Subtype.ext (congrArg (fun z : Global r t hne => z.val.2) he)))

def toFibre (z : LocalSite E o r t hne) : SiteFibre Q E hE o r t hne :=
  ⟨forget E o r t hne z,Quotient.sound (E.iseqv.symm z.val.1.property)⟩

def toLocal (z : SiteFibre Q E hE o r t hne) : LocalSite E o r t hne :=
  ⟨(⟨z.val.val.1,E.iseqv.symm (Quotient.exact z.property)⟩,
    ⟨z.val.val.2,E.iseqv.trans (E.iseqv.symm (Quotient.exact z.property)) (inside z.val)⟩),z.val.property⟩

@[simp] theorem toLocal_toFibre (z : LocalSite E o r t hne) :
    toLocal Q E hE o r t hne inside (toFibre Q E hE o r t hne z) = z := by
  exact Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))

@[simp] theorem toFibre_toLocal (z : SiteFibre Q E hE o r t hne) :
    toFibre Q E hE o r t hne (toLocal Q E hE o r t hne inside z) = z := by
  exact Subtype.ext (Subtype.ext (Prod.ext rfl rfl))

def fibreEquiv : SiteFibre Q E hE o r t hne ≃ LocalSite E o r t hne where
  toFun := toLocal Q E hE o r t hne inside
  invFun := toFibre Q E hE o r t hne
  left_inv := toFibre_toLocal Q E hE o r t hne inside
  right_inv := toLocal_toFibre Q E hE o r t hne inside

/-- The selected class stabilizer is exactly the allowed real lift used
    by the actual local clone. -/
theorem toLocal_move (g : Relabelling A) (hg : (parentAction Q E hE).act g (Quotient.mk E o) = Quotient.mk E o)
    (z : SiteFibre Q E hE o r t hne) :
    toLocal Q E hE o r t hne inside (fibreMove (globalAction Q r t hne) (parentAction Q E hE) (parentHom Q E hE r t hne) (Quotient.mk E o) g hg z) =
      FinitarySiteTransport.act (classClone Q E o) (classWord E o r t hne)
        (classAction Q E hE o ⟨g,hg⟩) (toLocal Q E hE o r t hne inside z) := by
  exact Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))

def localKernel : Setoid (LocalSite E o r t hne) := FinitarySiteTransport.kernel (classClone Q E o) (classWord E o r t hne)

def fibreKernel : Setoid (SiteFibre Q E hE o r t hne) where
  r x y := (localKernel Q E o r t hne).r (toLocal Q E hE o r t hne inside x) (toLocal Q E hE o r t hne inside y)
  iseqv := ⟨fun _ => (localKernel Q E o r t hne).iseqv.refl _,
    (localKernel Q E o r t hne).iseqv.symm,(localKernel Q E o r t hne).iseqv.trans⟩

theorem fibreKernel_invariant : FibreInvariant (globalAction Q r t hne) (parentAction Q E hE)
    (parentHom Q E hE r t hne) (Quotient.mk E o) (fibreKernel Q E hE o r t hne inside) := by
  intro g hg x y h
  change (localKernel Q E o r t hne).r (toLocal Q E hE o r t hne inside _) (toLocal Q E hE o r t hne inside _)
  rw [toLocal_move,toLocal_move]
  exact largest_invariant (classAction Q E hE o ⟨g,hg⟩) _ _ h

theorem parent_transitive (ht : (full A).EdgeTransitive) : Hom.Transitive (parentAction Q E hE) := by
  intro x y
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Quotient.mk_surjective y
  obtain ⟨g,hg,_⟩ := Q.action_align ht a a b b (((B.identity_iff () _ _).mpr rfl).trans ((B.identity_iff () _ _).mpr rfl).symm)
  exact ⟨g,congrArg (Quotient.mk E) hg⟩

def globalKernel (ht : (full A).EdgeTransitive) : Setoid (Global r t hne) :=
  extend (globalAction Q r t hne) (parentAction Q E hE) (parentHom Q E hE r t hne)
    (Quotient.mk E o) (fibreKernel Q E hE o r t hne inside) (parent_transitive Q E hE ht)
    (fibreKernel_invariant Q E hE o r t hne inside)

theorem globalKernel_restrict (ht : (full A).EdgeTransitive) (x y : LocalSite E o r t hne) :
    (globalKernel Q E hE o r t hne inside ht).r (forget E o r t hne x) (forget E o r t hne y) ↔
    (localKernel Q E o r t hne).r x y := by
  have h := extended_fibre (globalAction Q r t hne) (parentAction Q E hE) (parentHom Q E hE r t hne)
    (Quotient.mk E o) (fibreKernel Q E hE o r t hne inside) (fibreKernel_invariant Q E hE o r t hne inside)
    (toFibre Q E hE o r t hne x) (toFibre Q E hE o r t hne y)
  change _ ↔ (localKernel Q E o r t hne).r (toLocal Q E hE o r t hne inside (toFibre Q E hE o r t hne x))
    (toLocal Q E hE o r t hne inside (toFibre Q E hE o r t hne y)) at h
  change Extended (globalAction Q r t hne) (parentAction Q E hE) (parentHom Q E hE r t hne)
    (Quotient.mk E o) (fibreKernel Q E hE o r t hne inside)
    (toFibre Q E hE o r t hne x).val (toFibre Q E hE o r t hne y).val ↔ _
  rw [toLocal_toFibre,toLocal_toFibre] at h
  exact h

end
end NspFormalization.RelativeKernelGlobalization

namespace NspFormalization.RelativeKernelGlobalization
noncomputable section
open OrbitAvoidance CoordinateForest CoordinateCharts CutGeometry
open RelativeOperations BinaryExtraction FinitaryImplications FinitarySiteTransport TransportQuotient
open RelativeSiteRecurrence FinitaryOwnerTransport
universe v y
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} {Y : Type y} {B : Palette Unit (fun _ => Y)}
variable (Q : Coordinate A s B) (E : Setoid Y) (hE : ColourInvariant (B.colour () ()) E) (o : Y)
variable (r t : B.Colour () ()) (hne : r ≠ t)
variable (inside : ∀ z : Global r t hne, E.r z.val.1 z.val.2)
variable (ht : (full A).EdgeTransitive)

def globalOp {n : Nat} (f : Operation X n) (hf : ListPreserving A f) :
    (Fin n → Global r t hne) → Global r t hne :=
  FinitarySiteTransport.op (unrestrictedClone B) (word r t hne) (Q.induced f) (Q.induced_preserves hf)

def globalOps : TransportReturns.OpFamily (Global r t hne) := fun n op =>
  ∃ f : Operation X n, ∃ hf : ListPreserving A f, op = globalOp Q r t hne f hf

/-- Independent input translations and one output translation are still
    a single genuine ambient operation. -/
def translated {n : Nat} (f : Operation X n) (g : Fin n → Relabelling A) (k : Relabelling A) : Operation X n :=
  postcompose k (compose f (fun i => postcompose (g i) (projection i)))

theorem translated_preserves {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (g : Fin n → Relabelling A) (k : Relabelling A) : ListPreserving A (translated f g k) :=
  postcompose_preserves k (compose_preserves hf (fun i => postcompose_preserves (g i) (projection_preserves i)))

theorem translated_induced {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (g : Fin n → Relabelling A) (k : Relabelling A) (z : Fin n → Y) :
    Q.induced (translated f g k) () z = Q.actionMap k (Q.induced f () (fun i => Q.actionMap (g i) (z i))) := by
  let w (i : Fin n) : X s := (g i).forward s (Q.rep (z i))
  have he (i : Fin n) : Q.value (w i) = Q.actionMap (g i) (z i) := rfl
  have hw : (fun i => Q.value (w i)) = fun i => Q.actionMap (g i) (z i) := funext he
  rw [← hw,Q.induced_eq hf,Q.actionMap_eq]
  rfl

include ht in
/-- Normalize the translated operation at a real representative of the
    selected class, not merely at an abstract output site. -/
theorem translated_pins {n : Nat} (f : Operation X n) (g : Fin n → Relabelling A) (p : X s) :
    ∃ k : Relabelling A, Pins (pairAssignment.{0,v,v} (p,p)) (translated f g k) := by
  let w := f s (fun i => (g i).forward s p)
  obtain ⟨k,_,hk⟩ := ht s s (w,w) (p,p)
    (((A.identity_iff _ _ _).mpr rfl).trans ((A.identity_iff _ _ _).mpr rfl).symm)
  have he : k.forward s w = p := congrArg Prod.fst hk
  refine ⟨k,?_⟩
  intro t i
  rcases i with ⟨i⟩
  rcases i with h | h <;> rcases h with ⟨h⟩ <;> cases h <;> exact he

theorem class_output {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (g : Fin n → Relabelling A) (k : Relabelling A) (p : X s) (hp : Q.value p = o)
    (hpin : Pins (pairAssignment.{0,v,v} (p,p)) (translated f g k)) (z : Fin n → LocalSite E o r t hne)
    (u : Fin n → Global r t hne)
    (hu : ∀ i, (globalAction Q r t hne).act (g i) (forget E o r t hne (z i)) = u i) :
    forget E o r t hne
      (FinitarySiteTransport.op (classClone Q E o) (classWord E o r t hne)
        (Q.classInduced E o (translated_preserves hf g k) hE p hp hpin)
        (Q.class_local E o (translated_preserves hf g k) hE p hp hpin) z) =
      (globalAction Q r t hne).act k (globalOp Q r t hne f hf u) := by
  apply Subtype.ext
  apply Prod.ext
  · change Q.induced (translated f g k) () (fun i => (z i).val.1.val) =
      Q.actionMap k (Q.induced f () (fun i => (u i).val.1))
    rw [translated_induced Q hf]
    exact congrArg (fun xs => Q.actionMap k (Q.induced f () xs)) (funext fun i => congrArg (fun d : Global r t hne => d.val.1) (hu i))
  · change Q.induced (translated f g k) () (fun i => (z i).val.2.val) =
      Q.actionMap k (Q.induced f () (fun i => (u i).val.2))
    rw [translated_induced Q hf]
    exact congrArg (fun xs => Q.actionMap k (Q.induced f () xs)) (funext fun i => congrArg (fun d : Global r t hne => d.val.2) (hu i))

/-- The extension of the largest class kernel is compatible with every
    actual ambient operation, even when its arguments lie in different
    classes. -/
theorem globalKernel_preserved : TransportReturns.Preserved (globalOps Q r t hne)
    (globalKernel Q E hE o r t hne inside ht).r := by
  rintro n op ⟨f,hf,rfl⟩ x y hxy
  change ∀ i, Extended (globalAction Q r t hne) (parentAction Q E hE) (parentHom Q E hE r t hne)
    (Quotient.mk E o) (fibreKernel Q E hE o r t hne inside) (x i) (y i) at hxy
  choose g a b hab ha hb using hxy
  let la (i : Fin n) := toLocal Q E hE o r t hne inside (a i)
  let lb (i : Fin n) := toLocal Q E hE o r t hne inside (b i)
  let p := Q.rep o
  obtain ⟨k,hpin⟩ := translated_pins ht f g p
  let hff := translated_preserves hf g k
  let lc := Q.classInduced E o hff hE p (Q.value_rep o) hpin
  let hl := Q.class_local E o hff hE p (Q.value_rep o) hpin
  let lop := FinitarySiteTransport.op (classClone Q E o) (classWord E o r t hne) lc hl
  have hrel : (localKernel Q E o r t hne).r (lop la) (lop lb) :=
    largest_preserved n lop ⟨lc,hl,rfl⟩ la lb hab
  have h1 := class_output Q E hE o r t hne hf g k p (Q.value_rep o) hpin la x ha
  have h2 := class_output Q E hE o r t hne hf g k p (Q.value_rep o) hpin lb y hb
  change Extended (globalAction Q r t hne) (parentAction Q E hE) (parentHom Q E hE r t hne)
    (Quotient.mk E o) (fibreKernel Q E hE o r t hne inside) (globalOp Q r t hne f hf x) (globalOp Q r t hne f hf y)
  refine ⟨k⁻¹,toFibre Q E hE o r t hne (lop la),toFibre Q E hE o r t hne (lop lb),?_,?_,?_⟩
  · change (localKernel Q E o r t hne).r (toLocal Q E hE o r t hne inside (toFibre Q E hE o r t hne (lop la)))
      (toLocal Q E hE o r t hne inside (toFibre Q E hE o r t hne (lop lb)))
    simpa only [toLocal_toFibre] using hrel
  · change (globalAction Q r t hne).act k⁻¹ (forget E o r t hne (lop la)) = _
    rw [h1,(globalAction Q r t hne).inv_act]
  · change (globalAction Q r t hne).act k⁻¹ (forget E o r t hne (lop lb)) = _
    rw [h2,(globalAction Q r t hne).inv_act]

end
end NspFormalization.RelativeKernelGlobalization

namespace NspFormalization.RelativeKernelGlobalization
noncomputable section
open OrbitAvoidance CoordinateForest CoordinateCharts CutGeometry
open RelativeOperations BinaryExtraction FinitaryImplications FinitarySiteTransport TransportQuotient
open RelativeSiteRecurrence FinitaryOwnerTransport
universe v y
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} {Y : Type y} {B : Palette Unit (fun _ => Y)}
variable (Q : Coordinate A s B) (E : Setoid Y) (hE : ColourInvariant (B.colour () ()) E) (o : Y)
variable (r t : B.Colour () ()) (hne : r ≠ t)
variable (inside : ∀ z : Global r t hne, E.r z.val.1 z.val.2)
variable (ht : (full A).EdgeTransitive)

theorem globalKernel_parent {x y : Global r t hne}
    (h : (globalKernel Q E hE o r t hne inside ht).r x y) :
    parentHom Q E hE r t hne x = parentHom Q E hE r t hne y :=
  extended_parent (globalAction Q r t hne) (parentAction Q E hE) (parentHom Q E hE r t hne)
    (Quotient.mk E o) (fibreKernel Q E hE o r t hne inside) h

theorem globalKernel_invariant : TransportReturns.Invariant (globalAction Q r t hne).act
    (globalKernel Q E hE o r t hne inside ht).r :=
  fun g _ _ h => extended_move (globalAction Q r t hne) (parentAction Q E hE) (parentHom Q E hE r t hne)
    (Quotient.mk E o) (fibreKernel Q E hE o r t hne inside) g h

theorem globalKernel_state {x y : Global r t hne}
    (h : (globalKernel Q E hE o r t hne inside ht).r x y) : state x = state y := by
  change Extended (globalAction Q r t hne) (parentAction Q E hE) (parentHom Q E hE r t hne)
    (Quotient.mk E o) (fibreKernel Q E hE o r t hne inside) x y at h
  obtain ⟨g,a,b,hab,rfl,rfl⟩ := h
  have he := (state_eq _ _).mp (largest_same_state _ _ hab)
  change B.colour () () a.val.val.1 a.val.val.2 = B.colour () () b.val.val.1 b.val.val.2 at he
  apply (state_eq _ _).mpr
  change B.colour () () (Q.actionMap g a.val.val.1) (Q.actionMap g a.val.val.2) =
    B.colour () () (Q.actionMap g b.val.val.1) (Q.actionMap g b.val.val.2)
  rw [Q.actionMap_preserves,Q.actionMap_preserves,he]

def restrictKernel (K : Setoid (Global r t hne)) : Setoid (LocalSite E o r t hne) where
  r x y := K.r (forget E o r t hne x) (forget E o r t hne y)
  iseqv := ⟨fun _ => K.iseqv.refl _,K.iseqv.symm,K.iseqv.trans⟩

/-- Every permitted local automorphism is the restriction of its actual
    real lift on the owner chart. -/
theorem forget_act (g : FinitarySiteTransport.Action (classClone Q E o)) (a : Relabelling A)
    (h : (Q.classChart E o).Lifts a g.val) (z : LocalSite E o r t hne) :
    forget E o r t hne (FinitarySiteTransport.act (classClone Q E o) (classWord E o r t hne) g z) =
    (globalAction Q r t hne).act a (forget E o r t hne z) := by
  have eq (x : CutClass E o) : (g.val.forward () x).val = Q.actionMap a x.val := by
    obtain ⟨p,hp⟩ := (Q.classChart E o).onto () x
    have he := congrArg Subtype.val (h.maps_value () p)
    rw [hp] at he
    change Q.value (a.forward s p.val) = (g.val.forward () x).val at he
    let z : X s := p.val
    have hx : Q.value z = x.val := congrArg Subtype.val hp
    change Q.value (a.forward s z) = (g.val.forward () x).val at he
    exact he.symm.trans ((Q.actionMap_eq a z).symm.trans (congrArg (Q.actionMap a) hx))
  exact Subtype.ext (Prod.ext (eq z.val.1) (eq z.val.2))

def realInput {n : Nat} (x : Fin n → CutClass E o) : (Q.classChart E o).Input n :=
  ⟨(),fun i => (Q.classChart E o).rep () (x i)⟩

theorem realInput_values {n : Nat} (x : Fin n → CutClass E o) :
    (Q.classChart E o).values (realInput Q E o x) = x :=
  funext fun i => (Q.classChart E o).rep_value () (x i)

theorem realInput_agrees {n : Nat} (x : Fin n → CutClass E o) {f : Operation X n}
    (hf : ListPreserving A f) (g : Operation (fun _ : Unit => CutClass E o) n)
    (h : (Q.classChart E o).Agrees (realInput Q E o x) f g) :
    Q.induced f () (fun i => (x i).val) = (g () x).val := by
  have he := congrArg Subtype.val h.value_eq
  rw [realInput_values] at he
  let z (i : Fin n) : X s := ((Q.classChart E o).rep () (x i)).val
  have hx (i : Fin n) : Q.value (z i) = (x i).val :=
    congrArg Subtype.val ((Q.classChart E o).rep_value () (x i))
  have hw : (fun i => Q.value (z i)) = fun i => (x i).val := funext hx
  change Q.value (f s z) = (g () x).val at he
  exact (congrArg (Q.induced f ()) hw.symm).trans ((Q.induced_eq hf z).trans he)

theorem forget_op_agrees {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (g : Operation (fun _ : Unit => CutClass E o) n) (hg : (classClone Q E o).allowed n g)
    (z : Fin n → LocalSite E o r t hne)
    (h₁ : (Q.classChart E o).Agrees (realInput Q E o (fun i => (z i).val.1)) f g)
    (h₂ : (Q.classChart E o).Agrees (realInput Q E o (fun i => (z i).val.2)) f g) :
    forget E o r t hne (FinitarySiteTransport.op (classClone Q E o) (classWord E o r t hne) g hg z) =
      globalOp Q r t hne f hf (fun i => forget E o r t hne (z i)) :=
  Subtype.ext (Prod.ext (realInput_agrees Q E o _ hf g h₁).symm (realInput_agrees Q E o _ hf g h₂).symm)

/-- The converse direction uses finite local realization on the four
    coordinate tuples, not an extension of the entire local operation. -/
theorem restrict_eligible (K : Setoid (Global r t hne))
    (hK : Eligible (globalAction Q r t hne).act (globalOps Q r t hne) state K) :
    Eligible (FinitarySiteTransport.act (classClone Q E o) (classWord E o r t hne))
      (FinitarySiteTransport.ops (classClone Q E o) (classWord E o r t hne)) state (restrictKernel E o r t hne K) := by
  constructor
  · intro g x y h
    obtain ⟨a,_,ha⟩ := g.property
    change K.r (forget E o r t hne (FinitarySiteTransport.act (classClone Q E o) (classWord E o r t hne) g x))
      (forget E o r t hne (FinitarySiteTransport.act (classClone Q E o) (classWord E o r t hne) g y))
    rw [forget_act Q E o r t hne g a ha,forget_act Q E o r t hne g a ha]
    exact hK.invariant a _ _ h
  · rintro n op ⟨g,hg,rfl⟩ x y hxy
    let a := realInput Q E o (fun i => (x i).val.1)
    let b := realInput Q E o (fun i => (x i).val.2)
    let c := realInput Q E o (fun i => (y i).val.1)
    let d := realInput Q E o (fun i => (y i).val.2)
    obtain ⟨f,hf,ha⟩ := hg [a,b,c,d]
    change ListPreserving A f at hf
    change K.r (forget E o r t hne (FinitarySiteTransport.op (classClone Q E o) (classWord E o r t hne) g hg x))
      (forget E o r t hne (FinitarySiteTransport.op (classClone Q E o) (classWord E o r t hne) g hg y))
    rw [forget_op_agrees Q E o r t hne hf g hg x (ha a (by simp)) (ha b (by simp)),
        forget_op_agrees Q E o r t hne hf g hg y (ha c (by simp)) (ha d (by simp))]
    exact hK.preserved n _ ⟨f,hf,rfl⟩ _ _ hxy
  · intro x y he
    apply (state_eq _ _).mpr
    exact (state_eq _ _).mp (hK.same_state _ _ he)

theorem globalKernel_eligible : Eligible (globalAction Q r t hne).act (globalOps Q r t hne) state
    (globalKernel Q E hE o r t hne inside ht) :=
  ⟨globalKernel_invariant Q E hE o r t hne inside ht, globalKernel_preserved Q E hE o r t hne inside ht,
    fun _ _ h => globalKernel_state Q E hE o r t hne inside ht h⟩

/-- Exact maximality among the global eligible equivalences constrained
    to preserve the class coordinate. -/
theorem globalKernel_greatest (K : Setoid (Global r t hne))
    (hK : Eligible (globalAction Q r t hne).act (globalOps Q r t hne) state K)
    (hparent : ∀ x y, K.r x y → parentHom Q E hE r t hne x = parentHom Q E hE r t hne y)
    (x y : Global r t hne) (hxy : K.r x y) : (globalKernel Q E hE o r t hne inside ht).r x y := by
  let T := globalAction Q r t hne
  let V := parentAction Q E hE
  let p := parentHom Q E hE r t hne
  obtain ⟨g,hg⟩ := parent_transitive Q E hE ht (Quotient.mk E o) (p x)
  let a : SiteFibre Q E hE o r t hne := ⟨T.act g⁻¹ x,by change p (T.act g⁻¹ x) = _; rw [p.equivariant,← hg,V.inv_act]⟩
  let b : SiteFibre Q E hE o r t hne := ⟨T.act g⁻¹ y,by change p (T.act g⁻¹ y) = _; rw [p.equivariant,← hparent x y hxy,← hg,V.inv_act]⟩
  have hr : (restrictKernel E o r t hne K).r (toLocal Q E hE o r t hne inside a) (toLocal Q E hE o r t hne inside b) :=
    hK.invariant g⁻¹ x y hxy
  have he : (localKernel Q E o r t hne).r (toLocal Q E hE o r t hne inside a) (toLocal Q E hE o r t hne inside b) :=
    le_largest (restrict_eligible Q E o r t hne K hK) hr
  exact ⟨g,a,b,he,T.act_inv g x,T.act_inv g y⟩

end
end NspFormalization.RelativeKernelGlobalization

namespace NspFormalization.RelativeKernelGlobalization
noncomputable section
open OrbitAvoidance CoordinateForest CoordinateCharts CutGeometry
open RelativeOperations BinaryExtraction FinitaryImplications FinitarySiteTransport TransportQuotient
universe v y
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {s : S} {Y : Type y} {B : Palette Unit (fun _ => Y)}
variable (Q : Coordinate A s B) (E : Setoid Y) (hE : ColourInvariant (B.colour () ()) E) (o : Y)
variable (r t : B.Colour () ()) (hne : r ≠ t)
variable (inside : ∀ z : Global r t hne, E.r z.val.1 z.val.2)
variable (ht : (full A).EdgeTransitive)

/-- The parent coordinate is an actual congruence for the entire ambient
    operation family. -/
theorem parent_preserved {n : Nat} {f : Operation X n} (hf : ListPreserving A f)
    (x y : Fin n → Global r t hne)
    (h : ∀ i, parentHom Q E hE r t hne (x i) = parentHom Q E hE r t hne (y i)) :
    parentHom Q E hE r t hne (globalOp Q r t hne f hf x) =
      parentHom Q E hE r t hne (globalOp Q r t hne f hf y) := by
  change Quotient.mk E (Q.induced f () (fun i => (x i).val.1)) =
    Quotient.mk E (Q.induced f () (fun i => (y i).val.1))
  exact Quotient.sound (Coordinate.preserves_cut E hE (Q.induced_preserves hf) _ _ (fun i => Quotient.exact (h i)))

abbrev ambientKernel := largest (globalAction Q r t hne).act (globalOps Q r t hne) state

/-- The global extension is exactly the intersection of the unrestricted
    largest kernel with equality of the parent coordinate. -/
theorem globalKernel_iff (x y : Global r t hne) :
    (globalKernel Q E hE o r t hne inside ht).r x y ↔
    (ambientKernel Q r t hne).r x y ∧ parentHom Q E hE r t hne x = parentHom Q E hE r t hne y := by
  constructor
  · intro h
    exact ⟨le_largest (globalKernel_eligible Q E hE o r t hne inside ht) h,
      globalKernel_parent Q E hE o r t hne inside ht h⟩
  · intro h
    let L : Setoid (Global r t hne) := ⟨fun x y => (ambientKernel Q r t hne).r x y ∧
      parentHom Q E hE r t hne x = parentHom Q E hE r t hne y,
      ⟨fun _ => ⟨(ambientKernel Q r t hne).iseqv.refl _,rfl⟩,
        fun h => ⟨(ambientKernel Q r t hne).iseqv.symm h.1,h.2.symm⟩,
        fun h k => ⟨(ambientKernel Q r t hne).iseqv.trans h.1 k.1,h.2.trans k.2⟩⟩⟩
    have he : Eligible (globalAction Q r t hne).act (globalOps Q r t hne) state L := by
      constructor
      · intro g a b hab
        exact ⟨largest_invariant g a b hab.1,by
          rw [(parentHom Q E hE r t hne).equivariant,(parentHom Q E hE r t hne).equivariant,hab.2]⟩
      · rintro n op ⟨f,hf,rfl⟩ a b hab
        exact ⟨largest_preserved n _ ⟨f,hf,rfl⟩ a b (fun i => (hab i).1),
          parent_preserved Q E hE r t hne hf a b (fun i => (hab i).2)⟩
      · exact fun a b hab => largest_same_state a b hab.1
    exact globalKernel_greatest Q E hE o r t hne inside ht L he (fun _ _ h => h.2) x y h

include hE inside ht in
/-- No additional equivalence is created by taking the local closure of
    ambient operations on a class. Its largest kernel is the restriction
    of the unrestricted owner-domain kernel. -/
theorem localKernel_iff (x y : LocalSite E o r t hne) :
    (localKernel Q E o r t hne).r x y ↔
    (ambientKernel Q r t hne).r (forget E o r t hne x) (forget E o r t hne y) := by
  rw [← globalKernel_restrict Q E hE o r t hne inside ht, globalKernel_iff Q E hE o r t hne inside ht]
  exact ⟨And.left,fun h => ⟨h,(toFibre Q E hE o r t hne x).property.trans (toFibre Q E hE o r t hne y).property.symm⟩⟩

end
end NspFormalization.RelativeKernelGlobalization
