import NspFormalization.StandardCertificateTime

namespace NspFormalization.FineCertificateRestriction
noncomputable section
open Cslib.Logic.PL Cslib.Complexity
universe v j
variable {S : Type} {X : S → Type v} (A : Palette.{0,v,0} S X)

/-- The dummy and precisely the actually realized tagged colours. -/
def Realized : StandardCertificate.Domain A → Prop
  | none => True
  | some ⟨s,t,c⟩ => ∃ (x : X s) (y : X t), A.colour s t x y = c

abbrev Domain := {d : StandardCertificate.Domain A // Realized A d}

def dummy : Domain A := ⟨none, True.intro⟩
instance : Inhabited (Domain A) := ⟨dummy A⟩

theorem realized_colour (s t : S) (x : X s) (y : X t) :
    Realized A (StandardCertificate.tag A s t (A.colour s t x y)) := ⟨x,y,rfl⟩

instance [Finite S] [∀ s t, Finite (A.Colour s t)] : Finite (Domain A) :=
  Finite.of_injective Subtype.val Subtype.val_injective

noncomputable def retract (d : StandardCertificate.Domain A) : Domain A := by
  classical
  exact if h : Realized A d then ⟨d,h⟩ else dummy A

@[simp] theorem retract_val {d : StandardCertificate.Domain A} (h : Realized A d) :
    (retract A d).val = d := by
  classical
  simp [retract,h]

/-- Keep the certificate alphabet, arities and compiler unchanged. -/
def sem (r : StandardCertificate.Rel A) (xs : List (Domain A)) : Bool :=
  StandardCertificate.sem A r (xs.map Subtype.val)

noncomputable def problem : Set (CSP (StandardCertificate.Rel A) Nat) :=
  ExactCSPSAT (Domain A) (StandardCertificate.arity A) (sem A)

theorem eval_eq {V : Type j} (F : CSP (StandardCertificate.Rel A) V) (f : V → Domain A) :
    F.eval (sem A) f = F.eval (StandardCertificate.sem A) (fun k => (f k).val) := by
  unfold CSP.eval
  congr 1
  funext c
  simp only [Constraint.eval, sem, List.map_map, Function.comp_def]

theorem sat_forget {V : Type j} (F : CSP (StandardCertificate.Rel A) V) :
    F.Satisfiable (sem A) → F.Satisfiable (StandardCertificate.sem A) := by
  rintro ⟨f,hf⟩
  exact ⟨fun k => (f k).val, (eval_eq A F f).symm.trans hf⟩

variable {A}

/-- Repeated-position triangles certify realization even on diagonal pairs. -/
theorem passes_realized {as : List (StandardNetwork.Atom A)}
    {f : StandardCertificate.RawVar → StandardCertificate.Domain A}
    (h : StandardCertificate.Passes as f) (p q : S × Nat)
    (hp : p ∈ StandardNetwork.tags as) (hq : q ∈ StandardNetwork.tags as) :
    Realized A (f (p.2,q.2)) := by
  obtain ⟨x,y,z,hxy,_,_⟩ := h.triangles p hp q hq q hq
  rw [hxy]
  exact realized_colour A p.1 q.1 x y

theorem passes_retract {as : List (StandardNetwork.Atom A)}
    {f : StandardCertificate.RawVar → StandardCertificate.Domain A}
    (h : StandardCertificate.Passes as f) :
    StandardCertificate.Passes as (fun k => (retract A (f k)).val) := by
  have he (p q : S × Nat) (hp : p ∈ StandardNetwork.tags as)
      (hq : q ∈ StandardNetwork.tags as) :
      (retract A (f (p.2,q.2))).val = f (p.2,q.2) :=
    retract_val A (passes_realized h p q hp hq)
  constructor
  · intro p hp q hq
    simpa only [he p q hp hq] using h.typed p hp q hq
  · intro p hp
    simpa only [he p p hp hp] using h.diagonal p hp
  · intro p hp q hq
    simpa only [he p q hp hq,he q p hq hp] using h.converse p hp q hq
  · intro p hp q hq r hr
    simpa only [he p q hp hq,he q r hq hr,he p r hp hr] using h.triangles p hp q hq r hr
  · intro s t L n m ha
    have hp : (s,n) ∈ StandardNetwork.tags as :=
      StandardNetwork.mem_tags ha (by simp [StandardNetwork.Atom.tags])
    have hq : (t,m) ∈ StandardNetwork.tags as :=
      StandardNetwork.mem_tags ha (by simp [StandardNetwork.Atom.tags])
    simpa only [he (s,n) (t,m) hp hq] using h.inputs s t L n m ha

theorem raw_sat_iff (as : List (StandardNetwork.Atom A)) :
    (StandardCertificate.raw as).Satisfiable (sem A) ↔
    (StandardCertificate.raw as).Satisfiable (StandardCertificate.sem A) := by
  refine ⟨sat_forget A _, ?_⟩
  rintro ⟨f,hf⟩
  refine ⟨fun k => retract A (f k), ?_⟩
  rw [eval_eq]
  exact (StandardCertificate.raw_eval_iff as _).mpr
    (passes_retract ((StandardCertificate.raw_eval_iff as f).mp hf))

variable [Finite S] [∀ s t, Finite (A.Colour s t)]

theorem dense_sat_iff (as : List (StandardNetwork.Atom A)) :
    (StandardCertificate.raw as).denseRelabel.Satisfiable (sem A) ↔
    (StandardCertificate.raw as).denseRelabel.Satisfiable (StandardCertificate.sem A) := by
  classical
  let : Fintype (Domain A) := Fintype.ofFinite _
  rw [← CSP.modelCount_pos_iff,CSP.modelCount_denseRelabel,CSP.modelCount_pos_iff,
    raw_sat_iff,StandardCertificate.dense_sat_iff]

theorem dense_mem_iff (as : List (StandardNetwork.Atom A)) :
    (StandardCertificate.raw as).denseRelabel ∈ problem A ↔
    (StandardCertificate.raw as).denseRelabel ∈ StandardCertificate.problem A := by
  rw [problem,StandardCertificate.problem,ExactCSPSAT.mem_iff,ExactCSPSAT.mem_iff,dense_sat_iff]

omit [Finite S] [∀ s t, Finite (A.Colour s t)] in
theorem reject_not_mem : StandardCertificate.reject A ∉ problem A := by
  rintro ⟨h,f,hf⟩
  exact StandardCertificate.reject_not_mem A ⟨h,sat_forget A _ ⟨f,hf⟩⟩

variable [DecidableEq S]

theorem compile_mem_iff (F : CSP (StandardNetwork.Rel A) Nat) :
    StandardCertificate.compile A F ∈ problem A ↔
    StandardCertificate.compile A F ∈ StandardCertificate.problem A := by
  by_cases h : StandardNetwork.valid F = true
  · simp only [StandardCertificate.compile,h,ite_true]
    exact dense_mem_iff _
  · simp [StandardCertificate.compile,h,reject_not_mem,StandardCertificate.reject_not_mem]

theorem compileTotal_mem_iff (hasPoint : Bool) (F : CSP (StandardNetwork.Rel A) Nat) :
    StandardCertificate.compileTotal hasPoint F ∈ problem A ↔
    StandardCertificate.compileTotal hasPoint F ∈ StandardCertificate.problem A := by
  cases hasPoint
  · simp [StandardCertificate.compileTotal,reject_not_mem,StandardCertificate.reject_not_mem]
  · simp only [StandardCertificate.compileTotal,ite_true]
    exact compile_mem_iff F

theorem compileTotal_correct (hasPoint : Bool)
    (hPoint : hasPoint = true ↔ Nonempty (Sigma X))
    (hn : ∀ J : S → Type v, TriangleNormal A J)
    (F : CSP (StandardNetwork.Rel A) Nat) :
    StandardCertificate.compileTotal hasPoint F ∈ problem A ↔ F ∈ StandardNetwork.problem A :=
  (compileTotal_mem_iff hasPoint F).trans (StandardCertificate.compileTotal_correct hasPoint hPoint hn F)

/-- The very same executable compiler is a native polynomial many-one reduction
    to the realized-domain certificate. -/
theorem polyTimeReducible (hn : ∀ J : S → Type v, TriangleNormal A J) :
    PolyTimeReducible (StandardNetwork.encoding A) (StandardCertificate.encoding A)
      (StandardNetwork.problem A) (problem A) := by
  classical
  let hasPoint := decide (Nonempty (Sigma X))
  refine ⟨StandardCertificate.compileTotal hasPoint,StandardCertificateTime.compileTotal_time A hasPoint,?_⟩
  intro F
  exact (compileTotal_correct hasPoint (by simp [hasPoint]) hn F).symm

end
end NspFormalization.FineCertificateRestriction
