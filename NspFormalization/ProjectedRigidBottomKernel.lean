import NspFormalization.ProjectedDuplicatedCopies
import NspFormalization.RelativeNativeTransport

set_option maxHeartbeats 2000000

namespace NspFormalization.ProjectedRigidBottomKernel
noncomputable section
open AgeExtensionSchedule BinaryExtraction FinitaryImplications FinitarySiteTransport
open RelativeOperations RelativeNativeTransport ProjectedDuplicatedCopies
open SafeBandProjectedAge (Scheme Copy copyLanguage copyLabels copy_finite projected_finite)
universe v z
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

section Aliases
variable {T : Type v} {n : T → Nat} (P : Scheme S n)
variable {m : S → Nat} (k : ∀ s, Fin (m s) → Fin (P.count s))
variable (M : Model.{0,v,0} (copyLanguage P A))
local notation "Q" => scheme P k
local notation "N" => ProjectedDuplicatedCopies.model P k M

theorem synchronized_op {r : Nat} (f : Operation (N).Point r) (hf : ListPreserving (N).palette f)
    (c d : Copy Q) (h : forget P k c = forget P k d) (xs : Fin r → (N).Point c) :
    cast (congrArg M.Point h) (f c xs) = f d (fun i => cast (congrArg M.Point h) (xs i)) := by
  obtain ⟨i,hi⟩ := hf (⟨c,xs⟩,⟨d,fun j => cast (congrArg M.Point h) (xs j)⟩)
  exact (alias_eq_iff P M h hi).mpr rfl

def restrictOp {r : Nat} (sec : Copy P → Copy Q) (hs : ∀ c, forget P k (sec c) = c)
    (f : Operation (N).Point r) : Operation M.Point r :=
  fun c xs => cast (congrArg M.Point (hs c)) (f (sec c) (fun i => cast (congrArg M.Point (hs c).symm) (xs i)))

theorem restrictOp_preserves {r : Nat} (sec : Copy P → Copy Q) (hs : ∀ c, forget P k (sec c) = c)
    (f : Operation (N).Point r) (hf : ListPreserving (N).palette f) :
    ListPreserving M.palette (restrictOp P k M sec hs f) := by
  rintro ⟨⟨c,xs⟩,⟨d,ys⟩⟩
  let a := fun i => cast (congrArg M.Point (hs c).symm) (xs i)
  let b := fun i => cast (congrArg M.Point (hs d).symm) (ys i)
  obtain ⟨i,hi⟩ := hf (⟨sec c,a⟩,⟨sec d,b⟩)
  refine ⟨i,?_⟩
  change M.colour c d (cast (congrArg M.Point (hs c)) (f (sec c) a))
    (cast (congrArg M.Point (hs d)) (f (sec d) b)) = M.colour c d (xs i) (ys i)
  have he {u w : Copy P} (hu : u = c) (hw : w = d) {x x' : M.Point u} {y y' : M.Point w}
      (h : M.colour u w x y = M.colour u w x' y') :
      M.colour c d (cast (congrArg M.Point hu) x) (cast (congrArg M.Point hw) y) =
        M.colour c d (cast (congrArg M.Point hu) x') (cast (congrArg M.Point hw) y') := by
    subst c; subst d; exact h
  have hh := he (hs c) (hs d) hi
  simpa [a,b,cast_cast] using hh

theorem restrictOp_apply {r : Nat} (sec : Copy P → Copy Q) (hs : ∀ c, forget P k (sec c) = c)
    (f : Operation (N).Point r) (hf : ListPreserving (N).palette f) (c : Copy Q)
    (xs : Fin r → (N).Point c) :
    restrictOp P k M sec hs f (forget P k c) xs = f c xs := by
  have he := synchronized_op P k M f hf (sec (forget P k c)) c (hs (forget P k c))
    (fun i => cast (congrArg M.Point (hs (forget P k c)).symm) (xs i))
  simpa [restrictOp,cast_cast] using he

/-- Forget the formal names of a two-colour word. The domain, its real
    points and its two colours are definitionally unchanged. -/
def wordDown (q : Word (N).palette) : Word M.palette where
  s := forget P k q.s
  t := forget P k q.t
  first := q.first
  second := q.second
  distinct := q.distinct

theorem cyclic_down (sec : Copy P → Copy Q) (hs : ∀ c, forget P k (sec c) = c)
    (q : Word (N).palette)
    (h : CyclicTable (unrestrictedClone (N).palette) q) :
    CyclicTable (unrestrictedClone M.palette) (wordDown P k M q) := by
  obtain ⟨f,hf,w,hi,hcy,hr⟩ := h
  let g := restrictOp P k M sec hs f
  have hg : ListPreserving M.palette g := restrictOp_preserves P k M sec hs f hf
  refine ⟨g,hg,w,hi,hcy,?_⟩
  intro xs
  have he : (FinitarySiteTransport.op (unrestrictedClone M.palette) (wordDown P k M q) g hg xs).val =
      (FinitarySiteTransport.op (unrestrictedClone (N).palette) q f hf xs).val :=
    Prod.ext (restrictOp_apply P k M sec hs f hf q.s (fun i => (xs i).val.1))
      (restrictOp_apply P k M sec hs f hf q.t (fun i => (xs i).val.2))
  have he' : (FinitarySiteTransport.op (unrestrictedClone M.palette) (wordDown P k M q) g hg xs) =
      (FinitarySiteTransport.op (unrestrictedClone (N).palette) q f hf xs) := Subtype.ext he
  rw [he']
  exact hr xs

end Aliases

section Double
variable {T : Type v} {n : T → Nat} (P : Scheme S n)
variable (M : Model.{0,v,0} (copyLanguage P A))
local notation "N" => ProjectedDuplicatedCopies.model P (fold P) M

/-- Use separate names for the two endpoints, also for a same-copy word. -/
def doubleWord (p : Word M.palette) : Word (N).palette where
  s := left P p.s
  t := right P p.t
  first := p.first
  second := p.second
  distinct := p.distinct

theorem doubleWord_down (p : Word M.palette) :
    wordDown P (fold P) M (doubleWord P M p) = p := by
  cases p with
  | mk s t a b h =>
    rcases s with ⟨s,i⟩
    rcases t with ⟨t,j⟩
    simp only [wordDown,doubleWord,forget,left,right,fold]
    rw [Fin.addCases_left,Fin.addCases_right]
    rfl

theorem doubleWord_distinct (p : Word M.palette) :
    (doubleWord P M p).s ≠ (doubleWord P M p).t := by
  intro h
  have he := congrArg (forget P (fold P)) h
  change forget P (fold P) (left P p.s) = forget P (fold P) (right P p.t) at he
  rw [forget_left,forget_right] at he
  exact left_ne_right P p.s (by simpa only [doubleWord,← he] using h)

theorem cyclic_of_double (p : Word M.palette)
    (h : CyclicTable (unrestrictedClone (N).palette) (doubleWord P M p)) :
    CyclicTable (unrestrictedClone M.palette) p := by
  have hh := cyclic_down P (fold P) M (left P) (forget_left P) _ h
  rwa [doubleWord_down] at hh

theorem doubleWord_realized (p : Word M.palette) (hp : Nonempty (Test p)) :
    Nonempty (Test (doubleWord P M p)) := by
  rw [← doubleWord_down P M p] at hp
  obtain ⟨t⟩ := hp
  exact ⟨⟨t.first,t.second,t.first_colour,t.second_colour⟩⟩

end Double

end
end NspFormalization.ProjectedRigidBottomKernel
