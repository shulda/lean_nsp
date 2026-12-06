import NspFormalization.PrimitiveForkSigns

namespace NspFormalization.PrimitiveDefectSigns
open PrimitiveForks PrimitiveForkSigns DirectedWalks BinaryExtraction BooleanTerms Cslib.Complexity
open CoordinateCharts.Coordinate
universe v
variable {D : Type v} {A : Palette.{0,v,0} Unit (fun _ => D)}

abbrev R (p : A.Colour () ()) (x y : D) : Prop := col A x y = p

def NoCycle (p : A.Colour () ()) : Prop := ∀ a b c : D, ¬ (R p a b ∧ R p b c ∧ R p c a)

def Mono (p : A.Colour () ()) : Prop := ∃ a b c : D, R p a b ∧ R p b c ∧ R p a c

abbrev OutCone (p : A.Colour () ()) (a : D) := {b : D // R p a b}
abbrev InCone (p : A.Colour () ()) (a : D) := {b : D // R p b a}

def ConesConnected (p : A.Colour () ()) : Prop := ∀ a : D,
  StronglyConnected (fun x y : OutCone p a => R p x.val y.val) ∧
  StronglyConnected (fun x y : InCone p a => R p x.val y.val)

/-- The head moves forward or the tail moves backward, while the other
    endpoint remains fixed and both edges belong to the same actual orbital. -/
def Step (p : A.Colour () ()) (e d : Orb A p) : Prop :=
  (e.val.1 = d.val.1 ∧ R p e.val.2 d.val.2) ∨
    (e.val.2 = d.val.2 ∧ R p d.val.1 e.val.1)

variable {p : A.Colour () ()}

theorem irrefl (h : NoCycle p) (a : D) : ¬ R p a a := fun e => h a a a ⟨e,e,e⟩

/-- A missing cyclic triangle and a realized transitive one exclude a
    symmetric colour, even when unused palette labels are allowed. -/
theorem asymmetric (h : NoCycle p) (hm : Mono p) {x y : D} (he : R p x y) : ¬ R p y x := by
  intro he'
  have hp : A.converse () () p = p :=
    (congrArg (A.converse () ()) he.symm).trans ((A.colour_converse () () x y).symm.trans he')
  obtain ⟨a,b,c,hab,hbc,hac⟩ := hm
  have hca : R p c a :=
    (A.colour_converse () () a c).trans ((congrArg (A.converse () ()) hac).trans hp)
  exact h a b c ⟨hab,hbc,hca⟩

private def outOrb (a : D) (b : OutCone p a) : Orb A p := ⟨(a,b.val),b.property⟩
private def inOrb (a : D) (b : InCone p a) : Orb A p := ⟨(b.val,a),b.property⟩

/-- An outgoing cone path lifts to actual positive-edge head moves. -/
theorem same_tail (hc : ConesConnected p) (a b c : D) (hb : R p a b) (hd : R p a c) :
    ∃ n, Directed (Step p) ⟨(a,b),hb⟩ n ⟨(a,c),hd⟩ := by
  obtain ⟨n,w⟩ := (hc a).1 ⟨b,hb⟩ ⟨c,hd⟩
  exact ⟨n,w.map (R' := Step p) (outOrb a) (fun _ _ h => Or.inl ⟨rfl,h⟩)⟩

/-- An incoming cone path read in reverse lifts to backward tail moves. -/
theorem same_head (hc : ConesConnected p) (a b c : D) (hb : R p b a) (hd : R p c a) :
    ∃ n, Directed (Step p) ⟨(b,a),hb⟩ n ⟨(c,a),hd⟩ := by
  have rev {x y : InCone p a} {n : Nat}
      (w : Directed (fun x y : InCone p a => R p x.val y.val) x n y) :
      Directed (Step p) (inOrb a y) n (inOrb a x) := by
    induction w with
    | nil x => exact .nil _
    | @cons x z y n h _ ih =>
      exact ih.append (.edge (Or.inr ⟨rfl,h⟩))
  obtain ⟨n,w⟩ := (hc a).2 ⟨c,hd⟩ ⟨b,hb⟩
  exact ⟨n,rev w⟩

/-- Bipartite square connectivity joins all of the actual positive edges.
    No further sign or endpoint transitivity hypothesis is assumed. -/
theorem move_connected (hh : ∀ I : Unit → Type v, ExtendsFiniteIsomorphisms A I)
    (hp : Primitive A) (hn : NoCycle p) (hm : Mono p) (hc : ConesConnected p) :
    StronglyConnected (Step p) := by
  obtain ⟨a,b,c,hab,hbc,hac⟩ := hm
  let E := BipartiteComponents.components (R p)
  have hE := BipartiteComponents.left_colourInvariant p (full_edge_transitive hh)
  have hne : a ≠ b := fun he => irrefl hn b (he ▸ hab)
  have hall := hp E hE ⟨a,b,BipartiteComponents.Connected.step hac hbc,hne⟩
  have path {x z : D} {n : Nat} (w : AlternatingWalks.Walk (R p) (R p) x n z) :
      ∀ y t (hy : R p x y) (ht : R p z t),
        ∃ m, Directed (Step p) ⟨(x,y),hy⟩ m ⟨(z,t),ht⟩ := by
    induction w with
    | nil x => intro y t hy ht; exact same_tail hc x y t hy ht
    | @cons x u z n v hx hu _ ih =>
      intro y t hy ht
      obtain ⟨i,wi⟩ := same_tail hc x y v hy hx
      obtain ⟨j,wj⟩ := same_head hc v x u hx hu
      obtain ⟨k,wk⟩ := ih v t hu ht
      exact ⟨i+j+k,(wi.append wj).append wk⟩
  rintro ⟨⟨x,y⟩,hy⟩ ⟨⟨z,t⟩,ht⟩
  obtain ⟨n,w⟩ := hall x z
  exact path w y t hy ht

private theorem bit_true (e : D × D) : sign (R p) e = true ↔ R p e.1 e.2 := by
  classical
  simp [sign]

private theorem bit_false (e : D × D) : sign (R p) e = false ↔ ¬ R p e.1 e.2 := by
  classical
  simp [sign]

private theorem bit_congr {e d : D × D} (h : R p e.1 e.2 ↔ R p d.1 d.2) :
    sign (R p) e = sign (R p) d := by
  classical
  cases he : sign (R p) e <;> cases hd : sign (R p) d <;> try rfl
  · exact ((bit_false e).mp he (h.mpr ((bit_true d).mp hd))).elim
  · exact ((bit_false d).mp hd (h.mp ((bit_true e).mp he))).elim

private theorem domain_swap {e : D × D} (h : Domain p e) : Domain p e.swap := h.symm

private theorem output_domain {n : Nat} {f : Operation (fun _ : Unit => D) n}
    (hf : ListPreserving A f) (e : EdgeTuple D n) (he : ∀ i, Domain p (e i)) : Domain p (out f e) := by
  obtain ⟨i,hi⟩ := hf (⟨(),fun i => (e i).1⟩,⟨(),fun i => (e i).2⟩)
  change col A (out f e).1 (out f e).2 = col A (e i).1 (e i).2 at hi
  rcases he i with h | h
  · exact Or.inl (hi.trans h)
  · exact Or.inr ((A.colour_converse () () (out f e).1 (out f e).2).trans
      ((congrArg (A.converse () ()) hi).trans ((A.colour_converse () () (e i).1 (e i).2).symm.trans h)))

/-- A coordinatewise forward move or equality is preserved as a forward
    move or equality by every list-preserving operation. -/
theorem output_step {n : Nat} {f : Operation (fun _ : Unit => D) n}
    (hf : ListPreserving A f) (x y : Fin n → D) (h : ∀ i, x i = y i ∨ R p (x i) (y i)) :
    f () x = f () y ∨ R p (f () x) (f () y) := by
  obtain ⟨i,hi⟩ := hf (⟨(),x⟩,⟨(),y⟩)
  change col A (f () x) (f () y) = col A (x i) (y i) at hi
  rcases h i with he | he
  · exact Or.inl ((A.identity_iff _ _ _).mp (hi.trans ((A.identity_iff _ _ _).mpr he)))
  · exact Or.inr (hi.trans he)

private theorem replace_domain {n : Nat} (e : EdgeTuple D n) (k : Fin n) (d : D × D)
    (he : ∀ i, Domain p (e i)) (hd : Domain p d) : ∀ i, Domain p (replace e k d i) := by
  intro i; by_cases h : i = k <;> simp only [replace,h,ite_true,ite_false] <;> first | exact hd | exact he i

/-- Along a single positive-edge move the output cannot change from
    forward to backward: such a change would close a directed triangle. -/
theorem move_monotone {n : Nat} {f : Operation (fun _ : Unit => D) n}
    (hf : ListPreserving A f) (hn : NoCycle p) (e : EdgeTuple D n) (k : Fin n)
    (he : ∀ i, Domain p (e i)) {a b : Orb A p} (h : Step p a b) :
    R p (out f (replace e k a.val)).1 (out f (replace e k a.val)).2 →
      R p (out f (replace e k b.val)).1 (out f (replace e k b.val)).2 := by
  let u := replace e k a.val
  let v := replace e k b.val
  have hD := output_domain hf v (replace_domain e k b.val he (Or.inl b.property))
  change R p (out f u).1 (out f u).2 → R p (out f v).1 (out f v).2
  intro hu
  rcases h with ⟨heq,hm⟩ | ⟨heq,hm⟩
  · have eq : (out f u).1 = (out f v).1 := by
      apply congrArg (f ())
      funext i; by_cases hi : i = k <;> simp [u,v,replace,hi,heq]
    have st : (out f u).2 = (out f v).2 ∨ R p (out f u).2 (out f v).2 := by
      apply output_step hf
      intro i; by_cases hi : i = k
      · exact Or.inr (by simpa only [u,v,replace,hi,ite_true] using hm)
      · exact Or.inl (by simp [u,v,replace,hi])
    rcases st with st | st
    · rwa [eq,st] at hu
    · rcases hD with hD | hD
      · exact hD
      · exact (hn _ _ _ ⟨hu,st,by rwa [eq]⟩).elim
  · have eq : (out f u).2 = (out f v).2 := by
      apply congrArg (f ())
      funext i; by_cases hi : i = k <;> simp [u,v,replace,hi,heq]
    have st : (out f v).1 = (out f u).1 ∨ R p (out f v).1 (out f u).1 := by
      apply output_step hf
      intro i; by_cases hi : i = k
      · exact Or.inr (by simpa only [u,v,replace,hi,ite_true] using hm)
      · exact Or.inl (by simp [u,v,replace,hi])
    rcases st with st | st
    · rwa [← st,eq] at hu
    · rcases hD with hD | hD
      · exact hD
      · exact (hn _ _ _ ⟨st,hu,by rwa [eq]⟩).elim

/-- Strong connectivity makes the output sign constant along every
    positive-edge replacement, with all other coordinates fixed. -/
theorem replace_positive {n : Nat} {f : Operation (fun _ : Unit => D) n}
    (hf : ListPreserving A f) (hn : NoCycle p) (hc : StronglyConnected (Step p))
    (e : EdgeTuple D n) (k : Fin n) (he : ∀ i, Domain p (e i)) (a b : Orb A p) :
    R p (out f (replace e k a.val)).1 (out f (replace e k a.val)).2 ↔
      R p (out f (replace e k b.val)).1 (out f (replace e k b.val)).2 := by
  have mono {a b : Orb A p} {m : Nat} (w : Directed (Step p) a m b) :
      R p (out f (replace e k a.val)).1 (out f (replace e k a.val)).2 →
        R p (out f (replace e k b.val)).1 (out f (replace e k b.val)).2 := by
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun he' => ih (move_monotone hf hn e k he h he')
  obtain ⟨_,w⟩ := hc a b
  obtain ⟨_,w'⟩ := hc b a
  exact ⟨mono w,mono w'⟩

private theorem replace_self {n : Nat} (e : EdgeTuple D n) (k : Fin n) : replace e k (e k) = e := by
  funext i; by_cases h : i = k <;> simp [replace,h]

private theorem reverse_replace {n : Nat} (e : EdgeTuple D n) (k : Fin n) (d : D × D) :
    (fun i => (replace e k d i).swap) = replace (fun i => (e i).swap) k d.swap := by
  funext i; by_cases h : i = k <;> simp [replace,h]

/-- Reversing the entire tuple reduces a negative-edge replacement to
    the positive-edge case; the two signs are mutually exclusive. -/
theorem replace_sign {n : Nat} {f : Operation (fun _ : Unit => D) n}
    (hf : ListPreserving A f) (hn : NoCycle p) (hm : Mono p) (hc : StronglyConnected (Step p))
    (e : EdgeTuple D n) (k : Fin n) (he : ∀ i, Domain p (e i))
    (d : D × D) (hd : Domain p d) (hb : sign (R p) (e k) = sign (R p) d) :
    sign (R p) (out f e) = sign (R p) (out f (replace e k d)) := by
  cases h : sign (R p) (e k)
  · have h' : sign (R p) d = false := hb.symm.trans h
    have ha := (he k).resolve_left ((bit_false (e k)).mp h)
    have hd' := hd.resolve_left ((bit_false d).mp h')
    let rev : EdgeTuple D n := fun i => (e i).swap
    have hr := replace_positive hf hn hc rev k (fun i => domain_swap (he i))
      ⟨(e k).swap,ha⟩ ⟨d.swap,hd'⟩
    change R p (out f (replace rev k (rev k))).1 (out f (replace rev k (rev k))).2 ↔
      R p (out f (replace rev k d.swap)).1 (out f (replace rev k d.swap)).2 at hr
    rw [replace_self,← show (fun i => (replace e k d i).swap) = replace rev k d.swap from reverse_replace e k d] at hr
    change R p (out f e).2 (out f e).1 ↔ R p (out f (replace e k d)).2 (out f (replace e k d)).1 at hr
    have heo := output_domain hf e he
    have hdo := output_domain hf (replace e k d) (replace_domain e k d he hd)
    apply bit_congr
    constructor
    · intro hu
      exact hdo.resolve_right (fun hv => asymmetric hn hm hu (hr.mpr hv))
    · intro hv
      exact heo.resolve_right (fun hu => asymmetric hn hm hv (hr.mp hu))
  · have h' : sign (R p) d = true := hb.symm.trans h
    have hr := replace_positive hf hn hc e k he ⟨e k,(bit_true _).mp h⟩ ⟨d,(bit_true _).mp h'⟩
    change R p (out f (replace e k (e k))).1 (out f (replace e k (e k))).2 ↔
      R p (out f (replace e k d)).1 (out f (replace e k d)).2 at hr
    rw [replace_self] at hr
    exact bit_congr hr

/-- Coordinatewise replacement proves actual sign canonicity, rather
    than assuming a canonical polymorphism. -/
theorem sign_uniform {n : Nat} {f : Operation (fun _ : Unit => D) n}
    (hf : ListPreserving A f) (hn : NoCycle p) (hm : Mono p) (hc : StronglyConnected (Step p))
    (e d : EdgeTuple D n) (he : ∀ i, Domain p (e i)) (hd : ∀ i, Domain p (d i))
    (hb : ∀ i, sign (R p) (e i) = sign (R p) (d i)) : sign (R p) (out f e) = sign (R p) (out f d) := by
  classical
  let patch (s : Finset (Fin n)) : EdgeTuple D n := fun i => if i ∈ s then d i else e i
  have hpatch (s : Finset (Fin n)) (i : Fin n) : Domain p (patch s i) := by
    by_cases h : i ∈ s <;> simp only [patch,h,ite_true,ite_false] <;> first | exact hd i | exact he i
  have hrec (s : Finset (Fin n)) : sign (R p) (out f e) = sign (R p) (out f (patch s)) := by
    induction s using Finset.induction_on with
    | empty => simp [patch]
    | insert k s hk ih =>
      apply ih.trans
      have heq : patch (insert k s) = replace (patch s) k (d k) := by
        funext i; by_cases h : i = k
        · subst i; simp [patch,replace]
        · simp [patch,replace,h]
      rw [heq]
      apply replace_sign hf hn hm hc (patch s) k (hpatch s) (d k) (hd k)
      simpa only [patch,hk,ite_false] using hb k
  have heq : patch Finset.univ = d := by funext i; simp [patch]
  simpa only [heq] using hrec Finset.univ

private theorem reads_domain {b : Bool} {x y : D} (h : Reads p b x y) : Domain p (x,y) := by
  cases b
  · exact Or.inr h
  · exact Or.inl h

private theorem reads_sign (hn : NoCycle p) (hm : Mono p) {b : Bool} {x y : D} (h : Reads p b x y) :
    sign (R p) (x,y) = b := by
  cases b
  · exact (bit_false _).mpr (asymmetric hn hm h)
  · exact (bit_true _).mpr h

private theorem rep_domain (r : Orb A p) (b : Bool) : Domain p (orientedEdge b r.val) := by
  cases b
  · exact Or.inr r.property
  · exact Or.inl r.property

private theorem rep_sign (hn : NoCycle p) (hm : Mono p) (r : Orb A p) (b : Bool) :
    sign (R p) (orientedEdge b r.val) = b := by
  cases b
  · exact reads_sign hn hm (b := false) r.property
  · exact reads_sign hn hm (b := true) r.property

private theorem reads_rule {n : Nat} {f : Operation (fun _ : Unit => D) n}
    (hf : ListPreserving A f) (hn : NoCycle p) (hm : Mono p) (hc : StronglyConnected (Step p))
    (r : Orb A p) (e : EdgeTuple D n) (he : ∀ i, Domain p (e i)) :
    sign (R p) (out f e) = rule (R p) r.val f (fun i => sign (R p) (e i)) :=
  sign_uniform hf hn hm hc e _ he (fun i => rep_domain r (sign (R p) (e i)))
    (fun i => (rep_sign hn hm r (sign (R p) (e i))).symm)

private theorem rule_idempotent {n : Nat} {f : Operation (fun _ : Unit => D) n}
    (hf : ListPreserving A f) (hn : NoCycle p) (hm : Mono p) (r : Orb A p) :
    Idempotent (rule (R p) r.val f) := by
  intro b
  have h : R p (f () (fun _ => r.val.1)) (f () (fun _ => r.val.2)) := by
    obtain ⟨i,hi⟩ := hf (⟨(),fun _ => r.val.1⟩,⟨(),fun _ => r.val.2⟩)
    exact hi.trans r.property
  cases b
  · exact (bit_false _).mpr (asymmetric hn hm h)
  · exact (bit_true _).mpr h

private theorem triangle_nae (hn : NoCycle p) (a b c : D)
    (hab : Domain p (a,b)) (hbc : Domain p (b,c)) (hca : Domain p (c,a)) :
    NAE (sign (R p) (a,b)) (sign (R p) (b,c)) (sign (R p) (c,a)) := by
  classical
  by_contra h
  have h₁ : sign (R p) (a,b) = sign (R p) (b,c) := Classical.not_not.mp (fun he => h (Or.inl he))
  have h₂ : sign (R p) (b,c) = sign (R p) (c,a) := Classical.not_not.mp (fun he => h (Or.inr he))
  cases ha : sign (R p) (a,b)
  · exact hn c b a ⟨hbc.resolve_left ((bit_false _).mp (h₁.symm.trans ha)),
      hab.resolve_left ((bit_false _).mp ha),hca.resolve_left ((bit_false _).mp (h₂.symm.trans (h₁.symm.trans ha)))⟩
  · exact hn a b c ⟨(bit_true _).mp ha,(bit_true _).mp (h₁.symm.trans ha),
      (bit_true _).mp (h₂.symm.trans (h₁.symm.trans ha))⟩

/-- The six nonconstant sign words are realized by the transitive
    triangle, and the two constant ones are forbidden by NoCycle. -/
theorem rule_nae {n : Nat} {f : Operation (fun _ : Unit => D) n}
    (hf : ListPreserving A f) (hn : NoCycle p) (hm : Mono p) (hc : StronglyConnected (Step p))
    (r : Orb A p) : PreservesNAE (rule (R p) r.val f) := by
  intro x y z h
  obtain ⟨a,b,c,hab,hbc,hac⟩ := hm
  have hm : Mono p := ⟨a,b,c,hab,hbc,hac⟩
  have hr (i : Fin n) := realize_sign_triangle hab hbc hac (x i) (y i) (z i) (h i)
  choose a' b' c' ha hb hc' using hr
  let e : EdgeTuple D n := fun i => (a' i,b' i)
  let d : EdgeTuple D n := fun i => (b' i,c' i)
  let t : EdgeTuple D n := fun i => (c' i,a' i)
  have he (i : Fin n) : Domain p (e i) := reads_domain (ha i)
  have hd (i : Fin n) : Domain p (d i) := reads_domain (hb i)
  have ht (i : Fin n) : Domain p (t i) := reads_domain (hc' i)
  have sx : (fun i => sign (R p) (e i)) = x := funext (fun i => reads_sign hn hm (ha i))
  have sy : (fun i => sign (R p) (d i)) = y := funext (fun i => reads_sign hn hm (hb i))
  have sz : (fun i => sign (R p) (t i)) = z := funext (fun i => reads_sign hn hm (hc' i))
  have eRule := reads_rule hf hn hm hc r e he
  have dRule := reads_rule hf hn hm hc r d hd
  have tRule := reads_rule hf hn hm hc r t ht
  rw [sx] at eRule; rw [sy] at dRule; rw [sz] at tRule
  rw [← eRule,← dRule,← tRule]
  exact triangle_nae hn _ _ _ (output_domain hf e he) (output_domain hf d hd) (output_domain hf t ht)

noncomputable def code (hn : NoCycle p) (hm : Mono p) (r : Orb A p) :
    BooleanCode (fun _ : Unit => D) (Slots.{v}) where
  domain t := Domain p (edgeRead t)
  bit t := sign (R p) (edgeRead t)
  onto b := ⟨edgeWrite (orientedEdge b r.val),by
    have he (e : D × D) : edgeRead (edgeWrite e) = e := by cases e; rfl
    rw [he]; exact rep_domain r b,by
    have he (e : D × D) : edgeRead (edgeWrite e) = e := by cases e; rfl
    rw [he]; exact rep_sign hn hm r b⟩

private theorem code_invariant (hn : NoCycle p) (hm : Mono p) (r : Orb A p) :
    (code hn hm r).Invariant A (emptyFrame (fun _ : Unit => D)) := by
  intro g _ t ht
  change Domain p (edgeRead t) at ht
  refine ⟨?_,?_⟩
  · change Domain p (g.forward () (edgeRead t).1,g.forward () (edgeRead t).2)
    rcases ht with ht | ht
    · exact Or.inl ((g.preserves () () _ _).trans ht)
    · exact Or.inr ((g.preserves () () _ _).trans ht)
  · change sign (R p) (g.forward () (edgeRead t).1,g.forward () (edgeRead t).2) = sign (R p) (edgeRead t)
    apply bit_congr
    change col A (g.forward () (edgeRead t).1) (g.forward () (edgeRead t).2) = p ↔ col A (edgeRead t).1 (edgeRead t).2 = p
    exact Iff.of_eq (congrArg (fun c => c = p) (g.preserves () () _ _))

private theorem code_induces {n : Nat} {f : Operation (fun _ : Unit => D) n}
    (hf : ListPreserving A f) (hn : NoCycle p) (hm : Mono p) (hc : StronglyConnected (Step p))
    (r : Orb A p) : Induces (code hn hm r) f (rule (R p) r.val f) := by
  intro ts ht
  let e : EdgeTuple D n := fun i => edgeRead (ts i)
  change ∀ i, Domain p (e i) at ht
  exact ⟨output_domain hf e ht,reads_rule hf hn hm hc r e ht⟩

private theorem slots_finite : FiniteFamily (Slots.{v}) := by
  refine ⟨[⟨(),⟨false⟩⟩,⟨(),⟨true⟩⟩],?_⟩
  rintro ⟨⟨⟩,⟨b⟩⟩
  cases b <;> simp

/-- Native nonhardness excludes a missing cyclic monochromatic triangle
    once the actual incoming and outgoing cones are strongly connected. -/
theorem no_defect_of_cones [Countable D] [Infinite D] [∀ s t, Finite (A.Colour s t)]
    (hh : ∀ I : Unit → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hp : Primitive A) (hm : Mono p) (hc : ConesConnected p) : ¬ NoCycle p := by
  intro hn
  have conn := move_connected hh hp hn hm hc
  obtain ⟨a,b,c,hab,hbc,hac⟩ := hm
  have hm' : Mono p := ⟨a,b,c,hab,hbc,hac⟩
  let r : Orb A p := ⟨(a,b),hab⟩
  let C := code hn hm' r
  let g := emptyFrame (fun _ : Unit => D)
  have hJ : FiniteFamily (fun _ : Unit => PEmpty.{v+1}) := ⟨[],by rintro ⟨s,j⟩; exact j.elim⟩
  apply StandardNonhard.no_nae hno (fun _ => relocates_of_homogeneous hh)
  refine ⟨_,_,g,hJ,slots_finite,C,?_⟩
  apply C.nae_pp g hJ slots_finite hh (relocates_of_homogeneous hh) (code_invariant hn hm' r)
  intro n _ F _ hF
  exact projectionAction_of_induced_nae C (code_induces hF hn hm' conn r)
    (rule_idempotent hF hn hm' r) (rule_nae hF hn hm' conn r)

end NspFormalization.PrimitiveDefectSigns
