import NspFormalization.BinaryExtraction

namespace NspFormalization.RelativeOperations

universe u v w t y z j
variable {S : Type u} {X : S → Type v} {A : Palette S X}
variable {T : Type t} {Y : T → Type y}

/-- The selected ambient clone. Any restrictions on its witnesses are part of
    the allowed predicate, including its closure properties. -/
structure AmbientClone (A : Palette S X) where
  allowed : ∀ n : Nat, Operation X n → Prop
  action : Relabelling A → Prop
  preserves : ∀ n f, allowed n f → ListPreserving A f
  projections : ∀ n (r : Fin n), allowed n (projection r)
  compose : ∀ n m f gs, allowed n f → (∀ r : Fin n, allowed m (gs r)) → allowed m (NspFormalization.compose f gs)
  post : ∀ n a f, action a → allowed n f → allowed n (postcompose a f)

/-- The ambient list clone with a finite (or arbitrary) fixed real frame. -/
def pinnedClone (A : Palette S X) {J : S → Type j} (g : Assignment J X) : AmbientClone A where
  allowed _ f := Pins g f ∧ ListPreserving A f
  action a := ∀ s x, a.forward s (g s x) = g s x
  preserves _ _ h := h.2
  projections _ r := ⟨projection_pins g r,projection_preserves r⟩
  compose _ _ _ _ hf hgs := ⟨compose_pins hf.1 (fun r => (hgs r).1),compose_preserves hf.2 (fun r => (hgs r).2)⟩
  post _ a f ha hf := ⟨fun s x => by change a.forward s (f s (frameIndex g _ s x)) = g s x; rw [hf.1 s x]; exact ha s x,
    postcompose_preserves a hf.2⟩

/-- A coordinate type uses actual representatives in a specified real sort.
    Different coordinate types may use the same real sort. -/
structure Chart (X : S → Type v) (T : Type t) (Y : T → Type y) where
  sort : T → S
  domain : (t : T) → X (sort t) → Prop
  value : (t : T) → {x : X (sort t) // domain t x} → Y t
  onto : ∀ t, Function.Surjective (value t)

namespace Chart

variable (Q : Chart X T Y)

abbrev Real (t : T) := {x : X (Q.sort t) // Q.domain t x}
abbrev Input (n : Nat) := Σ t : T, Fin n → Q.Real t

def values {n : Nat} (p : Q.Input n) : Power Y n p.1 := fun r => Q.value p.1 (p.2 r)

def realOutput {n : Nat} (p : Q.Input n) (f : Operation X n) : X (Q.sort p.1) :=
  f (Q.sort p.1) (fun r => (p.2 r).val)

structure Agrees {n : Nat} (p : Q.Input n) (f : Operation X n) (h : Operation Y n) : Prop where
  in_domain : Q.domain p.1 (Q.realOutput p f)
  value_eq : Q.value p.1 ⟨Q.realOutput p f,in_domain⟩ = h p.1 (Q.values p)

/-- Local realization quantifies over finite families of actual real inputs,
    not merely a chosen representative of each coordinate value. -/
def Local (C : AmbientClone A) {n : Nat} (h : Operation Y n) : Prop :=
  ∀ ps : List (Q.Input n), ∃ f : Operation X n, C.allowed n f ∧ ∀ p ∈ ps, Q.Agrees p f h

theorem local_of_global (C : AmbientClone A) {n : Nat} {f : Operation X n} {h : Operation Y n}
    (hf : C.allowed n f) (ha : ∀ p, Q.Agrees p f h) : Q.Local C h :=
  fun _ => ⟨f,hf,fun p _ => ha p⟩

theorem local_projection (C : AmbientClone A) {n : Nat} (r : Fin n) : Q.Local C (projection r) := by
  apply Q.local_of_global C (C.projections n r)
  intro p
  exact ⟨(p.2 r).property,rfl⟩

/-- The finite witnesses for the inner operations are chosen first. The
    outer witness is evaluated on their actual real outputs. -/
theorem local_compose (C : AmbientClone A) {n m : Nat} {h : Operation Y n} {gs : Fin n → Operation Y m}
    (hh : Q.Local C h) (hgs : ∀ r, Q.Local C (gs r)) : Q.Local C (NspFormalization.compose h gs) := by
  classical
  intro ps
  let inner (r : Fin n) : Operation X m := Classical.choose (hgs r ps)
  have hs (r : Fin n) := Classical.choose_spec (hgs r ps)
  let liftInput (p : {p : Q.Input m // p ∈ ps}) : Q.Input n :=
    ⟨p.val.1,fun r => ⟨Q.realOutput p.val (inner r),((hs r).2 p.val p.property).in_domain⟩⟩
  let qs := ps.attach.map liftInput
  obtain ⟨outer,ho,ht⟩ := hh qs
  refine ⟨NspFormalization.compose outer inner,C.compose n m outer inner ho (fun r => (hs r).1),?_⟩
  intro p hp
  let p' := liftInput ⟨p,hp⟩
  have hm : p' ∈ qs := List.mem_map.mpr ⟨⟨p,hp⟩,by simp,rfl⟩
  have hout := ht p' hm
  refine ⟨hout.in_domain,?_⟩
  have eq : Q.values p' = fun r => gs r p.1 (Q.values p) := funext (fun r => ((hs r).2 p hp).value_eq)
  change Q.value p.1 ⟨Q.realOutput p' outer,hout.in_domain⟩ = h p.1 (fun r => gs r p.1 (Q.values p))
  rw [← eq]
  exact hout.value_eq

/-- A coordinate colour is the exact readout of the fine real colour. -/
def Reads (B : Palette T Y) (read : ∀ t u, A.Colour (Q.sort t) (Q.sort u) → B.Colour t u) : Prop :=
  ∀ t u (x : Q.Real t) (y : Q.Real u), B.colour t u (Q.value t x) (Q.value u y) =
    read t u (A.colour (Q.sort t) (Q.sort u) x.val y.val)

noncomputable def rep (t : T) (y : Y t) : Q.Real t := Classical.choose (Q.onto t y)
@[simp] theorem rep_value (t : T) (y : Y t) : Q.value t (Q.rep t y) = y := Classical.choose_spec (Q.onto t y)

/-- Local realization of a list polymorphism preserves the actual coordinate
    lists, provided their colours are read exactly from the real colours. -/
theorem local_preserves (C : AmbientClone A) (B : Palette T Y)
    (read : ∀ t u, A.Colour (Q.sort t) (Q.sort u) → B.Colour t u) (hr : Q.Reads B read)
    {n : Nat} {h : Operation Y n} (hh : Q.Local C h) : ListPreserving B h := by
  intro p
  let e : Q.Input n := ⟨p.1.1,fun r => Q.rep p.1.1 (p.1.2 r)⟩
  let d : Q.Input n := ⟨p.2.1,fun r => Q.rep p.2.1 (p.2.2 r)⟩
  have he : Q.values e = p.1.2 := funext (fun r => Q.rep_value _ _)
  have hd : Q.values d = p.2.2 := funext (fun r => Q.rep_value _ _)
  obtain ⟨f,hf,ht⟩ := hh [e,d]
  have h1 := ht e (by simp)
  have h2 := ht d (by simp)
  obtain ⟨r,hreal⟩ := C.preserves n f hf (⟨Q.sort e.1,fun r => (e.2 r).val⟩,⟨Q.sort d.1,fun r => (d.2 r).val⟩)
  refine ⟨r,?_⟩
  change B.colour e.1 d.1 (h e.1 p.1.2) (h d.1 p.2.2) = B.colour e.1 d.1 (p.1.2 r) (p.2.2 r)
  rw [← he,← hd,← h1.value_eq,← h2.value_eq]
  exact (hr e.1 d.1 ⟨Q.realOutput e f,h1.in_domain⟩ ⟨Q.realOutput d f,h2.in_domain⟩).trans
    ((congrArg (read e.1 d.1) hreal).trans (hr e.1 d.1 (e.2 r) (d.2 r)).symm)

/-- A permitted coordinate relabelling has an actual ambient lift. -/
structure Lifts (a : Relabelling A) {B : Palette T Y} (b : Relabelling B) : Prop where
  maps_domain : ∀ t (x : Q.Real t), Q.domain t (a.forward (Q.sort t) x.val)
  maps_value : ∀ t (x : Q.Real t), Q.value t ⟨a.forward (Q.sort t) x.val,maps_domain t x⟩ = b.forward t (Q.value t x)

theorem local_post (C : AmbientClone A) {B : Palette T Y} {a : Relabelling A} {b : Relabelling B}
    (ha : C.action a) (hl : Q.Lifts a b) {n : Nat} {h : Operation Y n} (hh : Q.Local C h) :
    Q.Local C (postcompose b h) := by
  intro ps
  obtain ⟨f,hf,ht⟩ := hh ps
  refine ⟨postcompose a f,C.post n a f ha hf,?_⟩
  intro p hp
  have h := ht p hp
  exact ⟨hl.maps_domain p.1 ⟨_,h.in_domain⟩,(hl.maps_value p.1 ⟨_,h.in_domain⟩).trans (congrArg (b.forward p.1) h.value_eq)⟩

/-- The algebraic part of binary extraction on a coordinate chart is
    inherited from actual finite witnesses. Its edge-transitivity and
    compactness still have to be established for that chart. -/
def binaryContext (C : AmbientClone A) (B : Palette T Y)
    (read : ∀ t u, A.Colour (Q.sort t) (Q.sort u) → B.Colour t u) (hr : Q.Reads B read) :
    BinaryExtraction.Context B where
  allowed h := Q.Local C h
  action b := ∃ a : Relabelling A, C.action a ∧ Q.Lifts a b
  preserves _ h := Q.local_preserves C B read hr h
  projections r := Q.local_projection C r
  mix f g h hf hg hh := Q.local_compose C hf (fun r => by
    rcases BinaryExtraction.fin2_cases r with rfl | rfl <;> simp only [BinaryExtraction.two_zero,BinaryExtraction.two_one]
    · exact hg
    · exact hh)
  post _ _ ha hf := by
    obtain ⟨a,ha,hl⟩ := ha
    exact Q.local_post C ha hl hf

end Chart
end NspFormalization.RelativeOperations
