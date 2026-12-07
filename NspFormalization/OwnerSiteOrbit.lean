import NspFormalization.OwnerSiteCoarsening
import NspFormalization.FinitaryOwnerTransport

namespace NspFormalization.OwnerSiteOrbit
noncomputable section
open ActualCutForest CoordinateForest OrbitAvoidance BinaryExtraction CutGeometry TopCuts
open FinitarySiteTransport FinitaryImplications RelativeOperations TransportQuotient
open FinitaryOwnerTransport OwnerSiteCoarsening
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {p : Word A} (Q : Projection p)

abbrev C := unrestrictedClone A
abbrev StateFibre (b : Bool) := {x : Q.Sites // Q.siteState (C (A := A)) x = b}

def move (g : Relabelling A) (x : Q.Sites) : Q.Sites := Q.siteAct (C (A := A)) ⟨g,trivial⟩ x

@[simp] theorem move_project (g : Relabelling A) (x : Domain p) :
    move Q g (Q.project x) = Q.project (FinitarySiteTransport.act (C (A := A)) p ⟨g,trivial⟩ x) := rfl

theorem move_state (g : Relabelling A) (x : Q.Sites) :
    Q.siteState (C (A := A)) (move Q g x) = Q.siteState (C (A := A)) x := by
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
  exact act_state (C (A := A)) p ⟨g,trivial⟩ a

def fibreAction (b : Bool) : OrbitAvoidance.Action (Relabelling A) (StateFibre Q b) where
  act g x := ⟨move Q g x.val,(move_state Q g x.val).trans x.property⟩
  one_act x := by
    apply Subtype.ext
    obtain ⟨a,ha⟩ := Quotient.mk_surjective x.val
    change move Q 1 x.val = x.val
    rw [← ha]
    rfl
  mul_act g h x := by
    apply Subtype.ext
    obtain ⟨a,ha⟩ := Quotient.mk_surjective x.val
    change move Q (g*h) x.val = move Q g (move Q h x.val)
    rw [← ha]
    rfl

theorem fibre_transitive (ht : (full A).EdgeTransitive) (b : Bool) : Hom.Transitive (fibreAction Q b) := by
  intro x y
  obtain ⟨a,ha⟩ := Quotient.mk_surjective x.val
  obtain ⟨d,hd⟩ := Quotient.mk_surjective y.val
  change Q.project a = x.val at ha
  change Q.project d = y.val at hd
  have he : state a = state d := by
    change Q.siteState (C (A := A)) (Q.project a) = Q.siteState (C (A := A)) (Q.project d)
    rw [ha,hd,x.property,y.property]
  obtain ⟨g,_,hg⟩ := ht p.s p.t a.val d.val ((state_eq a d).mp he)
  refine ⟨g,Subtype.ext ?_⟩
  change move Q g x.val = y.val
  rw [← ha,← hd,move_project]
  exact congrArg Q.project (Subtype.ext hg)

/-- The selected owner cuts are actual proper above-floor cuts. -/
structure Cuts where
  leftFloor : AboveFloor A p.s Q.left
  rightFloor : AboveFloor A p.t Q.right
  leftProper : Proper Q.left
  rightProper : Proper Q.right
  leftInfinite : Infinite (Quotient Q.left)
  rightInfinite : Infinite (Quotient Q.right)

variable (D : Cuts Q)

def leftIndex : CutIndex A := ⟨⟨p.s,⟨Q.left,Q.left_inv⟩⟩,D.leftFloor,D.leftProper⟩
def rightIndex : CutIndex A := ⟨⟨p.t,⟨Q.right,Q.right_inv⟩⟩,D.rightFloor,D.rightProper⟩
instance : Infinite (leftIndex Q D).Point := D.leftInfinite
instance : Infinite (rightIndex Q D).Point := D.rightInfinite

variable (ht : (full A).EdgeTransitive) (hf : CutChain.ObstructionFree A)
variable [∀ s t, Finite (A.Colour s t)]
local notation "P" => Point A ht hf

/-- No choices of real representatives enter the ordered pair readout. -/
def readPair (x : Q.Sites) : Fin 2 → P :=
  two (encode ht hf (leftIndex Q D) (Q.readPair x).1)
    (encode ht hf (rightIndex Q D) (Q.readPair x).2)

theorem readPair_injective : Function.Injective (readPair Q D ht hf) := by
  intro a b he
  apply Q.readPair_injective
  apply Prod.ext
  · apply encode_injective ht hf (leftIndex Q D)
    exact congrFun he 0
  · apply encode_injective ht hf (rightIndex Q D)
    simpa only [readPair,two_one] using congrFun he 1

theorem readPair_move (g : Relabelling A) (x : Q.Sites) :
    readPair Q D ht hf (move Q g x) = (pairAction ht hf).act g (readPair Q D ht hf x) := by
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
  funext i
  rcases fin2_cases i with rfl | rfl
  · exact (encode ht hf (leftIndex Q D)).equivariant g (Quotient.mk Q.left a.val.1)
  · simp only [readPair,two_one]
    change encode ht hf (rightIndex Q D) (Quotient.mk Q.right (g.forward p.t a.val.2)) =
      (OwnerSiteCoarsening.action ht hf).act g (encode ht hf (rightIndex Q D) (Quotient.mk Q.right a.val.2))
    exact (encode ht hf (rightIndex Q D)).equivariant g (Quotient.mk Q.right a.val.2)

variable {b : Bool} (o : StateFibre Q b)

abbrev NativeSite := Site ht hf (readPair Q D ht hf o.val)

def toSite (x : StateFibre Q b) : NativeSite Q D ht hf o :=
  ⟨readPair Q D ht hf x.val,by
    obtain ⟨g,hg⟩ := fibre_transitive Q ht b o x
    exact ⟨g,trivial,by rw [← readPair_move]; exact congrArg (fun z : StateFibre Q b => readPair Q D ht hf z.val) hg⟩⟩

theorem toSite_bijective : Function.Bijective (toSite Q D ht hf o) := by
  constructor
  · intro x y h
    exact Subtype.ext (readPair_injective Q D ht hf (congrArg Subtype.val h))
  · intro z
    obtain ⟨g,_,hg⟩ := z.property
    refine ⟨(fibreAction Q b).act g o,Subtype.ext ?_⟩
    exact (readPair_move Q D ht hf g o.val).trans hg

def siteEquiv : StateFibre Q b ≃ NativeSite Q D ht hf o :=
  Equiv.ofBijective (toSite Q D ht hf o) (toSite_bijective Q D ht hf o)

theorem siteEquiv_move (g : Relabelling A) (x : StateFibre Q b) :
    siteEquiv Q D ht hf o ((fibreAction Q b).act g x) =
      (siteAction ht hf (readPair Q D ht hf o.val)).act g (siteEquiv Q D ht hf o x) :=
  Subtype.ext (readPair_move Q D ht hf g x.val)

theorem siteEquiv_symm_move (g : Relabelling A) (x : NativeSite Q D ht hf o) :
    (siteEquiv Q D ht hf o).symm ((siteAction ht hf (readPair Q D ht hf o.val)).act g x) =
      (fibreAction Q b).act g ((siteEquiv Q D ht hf o).symm x) := by
  apply (siteEquiv Q D ht hf o).injective
  rw [Equiv.apply_symm_apply,siteEquiv_move,Equiv.apply_symm_apply]


/-- The state fibre is closed under the actual descended operation on
    constant-state tuples, since a real output edge has an input colour. -/
def siteOp {n : Nat} (f : Operation X n) (hf' : ListPreserving A f) :
    (Fin n → Q.Sites) → Q.Sites := qOp Q.siteSetoid (FinitarySiteTransport.op (C (A := A)) p f hf')

omit [∀ s t, Finite (A.Colour s t)] in
theorem siteOp_project {n : Nat} (f : Operation X n) (hf' : ListPreserving A f)
    (x : Fin n → Domain p) :
    siteOp Q f hf' (fun i => Q.project (x i)) = Q.project (FinitarySiteTransport.op (C (A := A)) p f hf' x) :=
  Q.op_project (C (A := A)) ⟨f,hf',rfl⟩ x

def fibreOp {n : Nat} (f : Operation X n) (hf' : ListPreserving A f) (x : Fin n → StateFibre Q b) : StateFibre Q b :=
  ⟨siteOp Q f hf' (fun i => (x i).val),by
    let r (i : Fin n) : Domain p := (x i).val.out
    have hr : (fun i => Q.project (r i)) = fun i => (x i).val := funext (fun i => Quotient.out_eq (x i).val)
    rw [← hr,siteOp_project]
    let y := FinitarySiteTransport.op (C (A := A)) p f hf' r
    obtain ⟨i,hi⟩ := edgeOp_colour hf' (fun j => (r j).val)
    have he : state y = state (r i) := (state_eq _ _).mpr hi
    change state y = b
    rw [he]
    change Q.siteState (C (A := A)) (Q.project (r i)) = b
    rw [congrFun hr i,(x i).property]⟩

/-- Transport the actual operation, not an arbitrary operation on the
    product of the two owner sorts. -/
def nativeOp {n : Nat} (f : Operation X n) (hf' : ListPreserving A f) (x : Fin n → NativeSite Q D ht hf o) :
    NativeSite Q D ht hf o :=
  siteEquiv Q D ht hf o (fibreOp Q f hf' (fun i => (siteEquiv Q D ht hf o).symm (x i)))

def nativeRep (x : NativeSite Q D ht hf o) : Domain p := ((siteEquiv Q D ht hf o).symm x).val.out

theorem nativeRep_state (x : NativeSite Q D ht hf o) : state (nativeRep Q D ht hf o x) = b := by
  change Q.siteState (C (A := A)) (Q.project (nativeRep Q D ht hf o x)) = b
  unfold nativeRep Projection.project
  rw [Quotient.out_eq]
  exact ((siteEquiv Q D ht hf o).symm x).property

theorem nativeRep_project (x : NativeSite Q D ht hf o) :
    Q.project (nativeRep Q D ht hf o x) = ((siteEquiv Q D ht hf o).symm x).val :=
  Quotient.out_eq _

theorem nativeRep_read (x : NativeSite Q D ht hf o) :
    readPair Q D ht hf (Q.project (nativeRep Q D ht hf o x)) = x.val := by
  rw [nativeRep_project]
  exact congrArg Subtype.val ((siteEquiv Q D ht hf o).apply_symm_apply x)

/-- Any representatives of the actual input sites give exactly the output
    pair, including when both endpoint sorts or canonical kinds coincide. -/
theorem nativeOp_read {n : Nat} (f : Operation X n) (hf' : ListPreserving A f)
    (x : Fin n → NativeSite Q D ht hf o) (r : Fin n → Domain p)
    (hr : ∀ i, readPair Q D ht hf (Q.project (r i)) = (x i).val) :
    (nativeOp Q D ht hf o f hf' x).val =
      readPair Q D ht hf (Q.project (FinitarySiteTransport.op (C (A := A)) p f hf' r)) := by
  have h : (fun i => ((siteEquiv Q D ht hf o).symm (x i)).val) = fun i => Q.project (r i) := by
    funext i
    apply readPair_injective Q D ht hf
    exact (congrArg Subtype.val ((siteEquiv Q D ht hf o).apply_symm_apply (x i))).trans (hr i).symm
  change readPair Q D ht hf (siteOp Q f hf' (fun i => ((siteEquiv Q D ht hf o).symm (x i)).val)) = _
  rw [h,siteOp_project]

/-- The actual largest owner congruence restricts to the fixed-state
    orbit, without requiring that projected diagrams be homogeneous. -/
def nativeKernel : Setoid (NativeSite Q D ht hf o) where
  r x y := (Q.siteKernel (C (A := A))).r ((siteEquiv Q D ht hf o).symm x).val ((siteEquiv Q D ht hf o).symm y).val
  iseqv := ⟨fun _ => (Q.siteKernel (C (A := A))).iseqv.refl _,
    (Q.siteKernel (C (A := A))).iseqv.symm,(Q.siteKernel (C (A := A))).iseqv.trans⟩

theorem nativeKernel_invariant : SiteCoarseningWitness.Invariant
    (siteAction ht hf (readPair Q D ht hf o.val)) (nativeKernel Q D ht hf o) := by
  intro g x y h
  change (Q.siteKernel (C (A := A))).r
    ((siteEquiv Q D ht hf o).symm ((siteAction ht hf (readPair Q D ht hf o.val)).act g x)).val
    ((siteEquiv Q D ht hf o).symm ((siteAction ht hf (readPair Q D ht hf o.val)).act g y)).val
  rw [siteEquiv_symm_move,siteEquiv_symm_move]
  exact largest_invariant (⟨g,trivial⟩ : FinitarySiteTransport.Action (C (A := A))) _ _ h

theorem nativeKernel_preserved {n : Nat} (f : Operation X n) (hf' : ListPreserving A f)
    (x y : Fin n → NativeSite Q D ht hf o) (h : ∀ i, (nativeKernel Q D ht hf o).r (x i) (y i)) :
    (nativeKernel Q D ht hf o).r (nativeOp Q D ht hf o f hf' x) (nativeOp Q D ht hf o f hf' y) := by
  change (Q.siteKernel (C (A := A))).r ((siteEquiv Q D ht hf o).symm (siteEquiv Q D ht hf o (fibreOp Q f hf' _))).val
    ((siteEquiv Q D ht hf o).symm (siteEquiv Q D ht hf o (fibreOp Q f hf' _))).val
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact largest_preserved (ops := Q.siteOps (C (A := A))) n (siteOp Q f hf')
    ⟨_,⟨f,hf',rfl⟩,rfl⟩ _ _ h

end
end NspFormalization.OwnerSiteOrbit
