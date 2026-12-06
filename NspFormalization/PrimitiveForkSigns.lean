import NspFormalization.PrimitiveForks
import NspFormalization.BooleanTerms

namespace NspFormalization.PrimitiveForkSigns
open PrimitiveForks DirectedWalks BinaryExtraction CutGeometry BooleanTerms Cslib.Complexity
open CoordinateCharts.Coordinate
universe v
variable {α : Type v} {A : Palette.{0,v,0} Unit (fun _ => α)}
variable {P : α → α → Prop} {p : A.Colour () ()}

abbrev EdgeTuple (α : Type v) (n : Nat) := Fin n → α × α

def out {n : Nat} (f : Operation (fun _ : Unit => α) n) (e : EdgeTuple α n) : α × α :=
  (f () (fun i => (e i).1), f () (fun i => (e i).2))

def Comp (P : α → α → Prop) (e : α × α) : Prop := P e.1 e.2 ∨ P e.2 e.1

def Near (P : α → α → Prop) (x y : α) : Prop := x = y ∨ Incomp P x y

noncomputable def sign (P : α → α → Prop) (e : α × α) : Bool :=
  @decide (P e.1 e.2) (Classical.propDecidable _)

private theorem sign_true (e : α × α) : sign P e = true ↔ P e.1 e.2 := by
  classical
  simp [sign]

private theorem sign_false (e : α × α) : sign P e = false ↔ ¬ P e.1 e.2 := by
  classical
  simp [sign]

private theorem preserves {n : Nat} {f : Operation (fun _ : Unit => α) n}
    (hf : ListPreserving A f) (hi : Invariant P A) (x y : Fin n → α)
    (h : ∀ i, P (x i) (y i)) : P (f () x) (f () y) := by
  obtain ⟨i,hi'⟩ := hf (⟨(),x⟩,⟨(),y⟩)
  exact (hi _ _ _ _ hi').mpr (h i)

private theorem comp_of_colour (hi : Invariant P A) {e d : α × α}
    (hc : col A e.1 e.2 = col A d.1 d.2) : Comp P e ↔ Comp P d := by
  have hr : col A e.2 e.1 = col A d.2 d.1 := by
    exact (A.colour_converse () () e.1 e.2).trans ((congrArg (A.converse () ()) hc).trans (A.colour_converse () () d.1 d.2).symm)
  exact or_congr (hi _ _ _ _ hc) (hi _ _ _ _ hr)

private theorem near_of_colour (hi : Invariant P A) {x y z t : α}
    (hc : col A x y = col A z t) : Near P x y ↔ Near P z t := by
  have he : x = y ↔ z = t := by
    rw [← A.identity_iff () x y,← A.identity_iff () z t]
    exact Iff.of_eq (congrArg (fun c => c = A.identity ()) hc)
  have hr : col A y x = col A t z := by
    exact (A.colour_converse () () x y).trans ((congrArg (A.converse () ()) hc).trans (A.colour_converse () () z t).symm)
  exact or_congr he (and_congr (not_congr he) (and_congr (not_congr (hi _ _ _ _ hc)) (not_congr (hi _ _ _ _ hr))))

private theorem output_comp {n : Nat} {f : Operation (fun _ : Unit => α) n}
    (hf : ListPreserving A f) (hi : Invariant P A) (e : EdgeTuple α n)
    (h : ∀ i, Comp P (e i)) : Comp P (out f e) := by
  obtain ⟨i,hi'⟩ := hf (⟨(),fun i => (e i).1⟩,⟨(),fun i => (e i).2⟩)
  exact (comp_of_colour hi (e := out f e) (d := e i) hi').mpr (h i)

private theorem output_near {n : Nat} {f : Operation (fun _ : Unit => α) n}
    (hf : ListPreserving A f) (hi : Invariant P A) (x y : Fin n → α)
    (h : ∀ i, Near P (x i) (y i)) : Near P (f () x) (f () y) := by
  obtain ⟨i,hi'⟩ := hf (⟨(),x⟩,⟨(),y⟩)
  exact (near_of_colour hi hi').mpr (h i)

private theorem near_not (hs : Strict P) {x y : α} (h : Near P x y) : ¬ P x y ∧ ¬ P y x := by
  rcases h with rfl | h
  · exact ⟨hs.irrefl _,hs.irrefl _⟩
  · exact h.2

/-- For comparable output edges, a shared endpoint and a near change of
    the other endpoint cannot change the sign. -/
theorem sign_stable (hs : Strict P) {e d : α × α} (he : Comp P e) (hd : Comp P d)
    (h : (e.1 = d.1 ∧ Near P e.2 d.2) ∨ (e.2 = d.2 ∧ Near P e.1 d.1)) :
    sign P e = sign P d := by
  classical
  have iff' : P e.1 e.2 ↔ P d.1 d.2 := by
    constructor
    · intro hpos
      rcases hd with hd | hd
      · exact hd
      · exfalso
        rcases h with ⟨hEq,hn⟩ | ⟨hEq,hn⟩
        · exact (near_not hs hn).2 (hs.trans (by rwa [hEq]) hpos)
        · exact (near_not hs hn).1 (hs.trans (by rwa [← hEq]) hd)
    · intro hpos
      rcases he with he | he
      · exact he
      · exfalso
        rcases h with ⟨hEq,hn⟩ | ⟨hEq,hn⟩
        · exact (near_not hs hn).1 (hs.trans (by rwa [← hEq]) hpos)
        · exact (near_not hs hn).2 (hs.trans (by rwa [hEq]) he)
  cases he' : sign P e <;> cases hd' : sign P d <;> try rfl
  · exact ((sign_false e).mp he' (iff'.mpr ((sign_true d).mp hd'))).elim
  · exact ((sign_false d).mp hd' (iff'.mp ((sign_true e).mp he'))).elim

private theorem output_stable {n : Nat} {f : Operation (fun _ : Unit => α) n}
    (hf : ListPreserving A f) (hi : Invariant P A) (hs : Strict P)
    (e d : EdgeTuple α n) (he : ∀ i, Comp P (e i)) (hd : ∀ i, Comp P (d i))
    (h : ((∀ i, (e i).1 = (d i).1) ∧ (∀ i, Near P (e i).2 (d i).2)) ∨
      ((∀ i, (e i).2 = (d i).2) ∧ (∀ i, Near P (e i).1 (d i).1))) :
    sign P (out f e) = sign P (out f d) := by
  apply sign_stable hs (output_comp hf hi e he) (output_comp hf hi d hd)
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inl ⟨congrArg (f ()) (funext h₁),output_near hf hi _ _ h₂⟩
  · exact Or.inr ⟨congrArg (f ()) (funext h₁),output_near hf hi _ _ h₂⟩

def replace {n : Nat} (e : EdgeTuple α n) (k : Fin n) (a : α × α) : EdgeTuple α n :=
  fun j => if j = k then a else e j

private theorem replace_comp {n : Nat} (e : EdgeTuple α n) (k : Fin n) (a : α × α)
    (he : ∀ i, Comp P (e i)) (ha : Comp P a) : ∀ i, Comp P (replace e k a i) := by
  intro i; by_cases h : i = k <;> simp only [replace,h,ite_true,ite_false] <;> first | exact ha | exact he i

private theorem replace_stable {n : Nat} {f : Operation (fun _ : Unit => α) n}
    (hf : ListPreserving A f) (hi : Invariant P A) (hs : Strict P)
    (e : EdgeTuple α n) (k : Fin n) (a b : α × α) (he : ∀ i, Comp P (e i))
    (ha : Comp P a) (hb : Comp P b)
    (h : (a.1 = b.1 ∧ Near P a.2 b.2) ∨ (a.2 = b.2 ∧ Near P a.1 b.1)) :
    sign P (out f (replace e k a)) = sign P (out f (replace e k b)) := by
  apply output_stable hf hi hs _ _ (replace_comp e k a he ha) (replace_comp e k b he hb)
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · refine Or.inl ⟨?_,?_⟩
    · intro i; by_cases h : i = k <;> simp only [replace,h,ite_true,ite_false,h₁]
    · intro i; by_cases h : i = k <;> simp only [replace,h,ite_true,ite_false]; exact h₂; exact Or.inl rfl
  · refine Or.inr ⟨?_,?_⟩
    · intro i; by_cases h : i = k <;> simp only [replace,h,ite_true,ite_false,h₁]
    · intro i; by_cases h : i = k <;> simp only [replace,h,ite_true,ite_false]; exact h₂; exact Or.inl rfl

def orientedEdge (b : Bool) (e : α × α) : α × α := if b then e else e.swap

private theorem positive_comp (b : Bool) (e : Positive P) : Comp P (orientedEdge b e.val) := by
  cases b
  · exact Or.inr e.property
  · exact Or.inl e.property

/-- One coordinate can follow an entire positive-edge move path in
    either orientation while all other comparable coordinates stay put. -/
theorem replace_walk {n : Nat} {f : Operation (fun _ : Unit => α) n}
    (hf : ListPreserving A f) (hi : Invariant P A) (hs : Strict P)
    (e : EdgeTuple α n) (k : Fin n) (he : ∀ i, Comp P (e i)) (b : Bool)
    {x y : Positive P} {m : Nat} (w : Directed (Move P) x m y) :
    sign P (out f (replace e k (orientedEdge b x.val))) =
      sign P (out f (replace e k (orientedEdge b y.val))) := by
  induction w with
  | nil _ => rfl
  | @cons x z y m h _ ih =>
    apply Eq.trans _ ih
    apply replace_stable hf hi hs e k _ _ he (positive_comp b x) (positive_comp b z)
    cases b
    · rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact Or.inr ⟨h₁,Or.inr h₂⟩
      · exact Or.inl ⟨h₁,Or.inr h₂⟩
    · rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact Or.inl ⟨h₁,Or.inr h₂⟩
      · exact Or.inr ⟨h₁,Or.inr h₂⟩


/-- The two signs of a generating colour. Reversed colour is read directly
    from the actual reversed ordered pair. -/
def Domain (p : A.Colour () ()) (e : α × α) : Prop := col A e.1 e.2 = p ∨ col A e.2 e.1 = p

def Reads (p : A.Colour () ()) (b : Bool) (x y : α) : Prop :=
  if b then col A x y = p else col A y x = p

private theorem reads_domain {b : Bool} {x y : α} (h : Reads p b x y) : Domain p (x,y) := by
  cases b
  · exact Or.inr h
  · exact Or.inl h

private theorem reads_sign (hs : Strict P) (hle : ∀ a b, col A a b = p → P a b)
    {b : Bool} {x y : α} (h : Reads p b x y) : sign P (x,y) = b := by
  cases b
  · apply (sign_false _).mpr
    exact fun hp => hs.irrefl x (hs.trans hp (hle y x h))
  · exact (sign_true _).mpr (hle x y h)

private theorem domain_comp (hle : ∀ a b, col A a b = p → P a b) {e : α × α}
    (he : Domain p e) : Comp P e := he.elim (fun h => Or.inl (hle _ _ h)) (fun h => Or.inr (hle _ _ h))

private theorem output_domain {n : Nat} {f : Operation (fun _ : Unit => α) n}
    (hf : ListPreserving A f) (e : EdgeTuple α n) (he : ∀ i, Domain p (e i)) : Domain p (out f e) := by
  obtain ⟨i,hi'⟩ := hf (⟨(),fun i => (e i).1⟩,⟨(),fun i => (e i).2⟩)
  change col A (out f e).1 (out f e).2 = col A (e i).1 (e i).2 at hi'
  rcases he i with h | h
  · exact Or.inl (hi'.trans h)
  · exact Or.inr ((A.colour_converse () () (out f e).1 (out f e).2).trans
      ((congrArg (A.converse () ()) hi').trans ((A.colour_converse () () (e i).1 (e i).2).symm.trans h)))

private theorem oriented_sign (hs : Strict P) (hle : ∀ a b, col A a b = p → P a b)
    (b : Bool) (e : Orb A p) : sign P (orientedEdge b e.val) = b := by
  cases b
  · exact reads_sign hs hle (b := false) e.property
  · exact reads_sign hs hle (b := true) e.property

private theorem domain_oriented (hs : Strict P) (hle : ∀ a b, col A a b = p → P a b)
    (e : α × α) (he : Domain p e) : ∃ t : Orb A p, orientedEdge (sign P e) t.val = e := by
  rcases he with he | he
  · have hb := (sign_true e).mpr (hle _ _ he)
    exact ⟨⟨e,he⟩,by rw [hb]; rfl⟩
  · have hb := (sign_false e).mpr (fun h => hs.irrefl e.1 (hs.trans h (hle _ _ he)))
    exact ⟨⟨e.swap,he⟩,by rw [hb]; cases e; rfl⟩

private theorem replace_same_sign {n : Nat} {f : Operation (fun _ : Unit => α) n}
    (hf : ListPreserving A f) (hi : Invariant P A) (hs : Strict P)
    (hle : ∀ a b, col A a b = p → P a b)
    (conn : ∀ e d : Orb A p, ∃ m, Directed (Move P) (toPositive hle e) m (toPositive hle d))
    (e : EdgeTuple α n) (k : Fin n) (he : ∀ i, Domain p (e i))
    (d : α × α) (hd : Domain p d) (hb : sign P (e k) = sign P d) :
    sign P (out f e) = sign P (out f (replace e k d)) := by
  obtain ⟨x,hx⟩ := domain_oriented hs hle (e k) (he k)
  obtain ⟨y,hy⟩ := domain_oriented hs hle d hd
  obtain ⟨m,w⟩ := conn x y
  have hw := replace_walk hf hi hs e k (fun i => domain_comp hle (he i)) (sign P (e k)) w
  change sign P (out f (replace e k (orientedEdge (sign P (e k)) x.val))) =
    sign P (out f (replace e k (orientedEdge (sign P (e k)) y.val))) at hw
  rw [hx,show orientedEdge (sign P (e k)) y.val = d from hb ▸ hy] at hw
  have hrep : replace e k (e k) = e := by
    funext j; by_cases h : j = k <;> simp [replace,h]
  rwa [hrep] at hw

/-- The output sign is determined by the input sign word on the two
    generating colour orbitals, in every finite arity. -/
theorem sign_uniform {n : Nat} {f : Operation (fun _ : Unit => α) n}
    (hf : ListPreserving A f) (hi : Invariant P A) (hs : Strict P)
    (hle : ∀ a b, col A a b = p → P a b)
    (conn : ∀ e d : Orb A p, ∃ m, Directed (Move P) (toPositive hle e) m (toPositive hle d))
    (e d : EdgeTuple α n) (he : ∀ i, Domain p (e i)) (hd : ∀ i, Domain p (d i))
    (hb : ∀ i, sign P (e i) = sign P (d i)) : sign P (out f e) = sign P (out f d) := by
  classical
  let patch (s : Finset (Fin n)) : EdgeTuple α n := fun i => if i ∈ s then d i else e i
  have hpatch (s : Finset (Fin n)) (i : Fin n) : Domain p (patch s i) := by
    by_cases h : i ∈ s <;> simp only [patch,h,ite_true,ite_false] <;> first | exact hd i | exact he i
  have hrec (s : Finset (Fin n)) : sign P (out f e) = sign P (out f (patch s)) := by
    induction s using Finset.induction_on with
    | empty => simp [patch]
    | insert k s hk ih =>
      apply ih.trans
      have heq : patch (insert k s) = replace (patch s) k (d k) := by
        funext i; by_cases h : i = k
        · subst i; simp [patch,replace]
        · simp [patch,replace,h]
      rw [heq]
      apply replace_same_sign hf hi hs hle conn (patch s) k (hpatch s) (d k) (hd k)
      simpa only [patch,hk,ite_false] using hb k
  have heq : patch Finset.univ = d := by funext i; simp [patch]
  simpa only [heq] using hrec Finset.univ

/-- The finite sign word is read by one fixed actual generating edge. -/
noncomputable def rule {n : Nat} (P : α → α → Prop) (e : α × α)
    (f : Operation (fun _ : Unit => α) n) : BooleanTerms.Op (Fin n) :=
  fun b => sign P (out f (fun i => orientedEdge (b i) e))

private theorem rep_domain (e : Orb A p) (b : Bool) : Domain p (orientedEdge b e.val) := by
  cases b
  · exact Or.inr e.property
  · exact Or.inl e.property

private theorem reads_rule {n : Nat} {f : Operation (fun _ : Unit => α) n}
    (hf : ListPreserving A f) (hi : Invariant P A) (hs : Strict P)
    (hle : ∀ a b, col A a b = p → P a b)
    (conn : ∀ e d : Orb A p, ∃ m, Directed (Move P) (toPositive hle e) m (toPositive hle d))
    (r : Orb A p) (e : EdgeTuple α n) (he : ∀ i, Domain p (e i)) :
    sign P (out f e) = rule P r.val f (fun i => sign P (e i)) :=
  sign_uniform hf hi hs hle conn e _ he (fun i => rep_domain r (sign P (e i))) (fun i => (oriented_sign hs hle (sign P (e i)) r).symm)

private theorem rule_idempotent {n : Nat} {f : Operation (fun _ : Unit => α) n}
    (hf : ListPreserving A f) (hi : Invariant P A) (hs : Strict P)
    (hle : ∀ a b, col A a b = p → P a b) (r : Orb A p) :
    BooleanTerms.Idempotent (rule P r.val f) := by
  intro b
  cases b
  · apply (sign_false _).mpr
    have h := preserves hf hi (fun _ => r.val.1) (fun _ => r.val.2) (fun _ => hle _ _ r.property)
    exact fun hn => hs.irrefl _ (hs.trans hn h)
  · apply (sign_true _).mpr
    exact preserves hf hi _ _ (fun _ => hle _ _ r.property)

/-- Every nonconstant cyclic sign triple is realized by permuting one
    transitive monochromatic triangle. -/
theorem realize_sign_triangle {a b c : α}
    (hab : col A a b = p) (hbc : col A b c = p) (hac : col A a c = p)
    (x y z : Bool) (h : BooleanTerms.NAE x y z) :
    ∃ a b c, Reads p x a b ∧ Reads p y b c ∧ Reads p z c a := by
  cases x <;> cases y <;> cases z
  · exact (h.elim (fun h => h rfl) (fun h => h rfl)).elim
  · exact ⟨c,b,a,hbc,hab,hac⟩
  · exact ⟨b,a,c,hab,hac,hbc⟩
  · exact ⟨c,a,b,hac,hab,hbc⟩
  · exact ⟨a,c,b,hac,hbc,hab⟩
  · exact ⟨b,c,a,hbc,hac,hab⟩
  · exact ⟨a,b,c,hab,hbc,hac⟩
  · exact (h.elim (fun h => h rfl) (fun h => h rfl)).elim

private theorem triangle_nae (hs : Strict P) (a b c : α)
    (hab : Comp P (a,b)) (hbc : Comp P (b,c)) (hca : Comp P (c,a)) :
    BooleanTerms.NAE (sign P (a,b)) (sign P (b,c)) (sign P (c,a)) := by
  classical
  by_contra hn
  have h₁ : sign P (a,b) = sign P (b,c) := Classical.not_not.mp (fun h => hn (Or.inl h))
  have h₂ : sign P (b,c) = sign P (c,a) := Classical.not_not.mp (fun h => hn (Or.inr h))
  cases h : sign P (a,b)
  · have hnot₁ := (sign_false (P := P) (a,b)).mp h
    have hnot₂ := (sign_false (P := P) (b,c)).mp (h₁.symm.trans h)
    have hnot₃ := (sign_false (P := P) (c,a)).mp (h₂.symm.trans (h₁.symm.trans h))
    exact hs.irrefl a (hs.trans (hca.resolve_left hnot₃) (hs.trans (hbc.resolve_left hnot₂) (hab.resolve_left hnot₁)))
  · have hpos₁ := (sign_true (P := P) (a,b)).mp h
    have hpos₂ := (sign_true (P := P) (b,c)).mp (h₁.symm.trans h)
    have hpos₃ := (sign_true (P := P) (c,a)).mp (h₂.symm.trans (h₁.symm.trans h))
    exact hs.irrefl a (hs.trans hpos₁ (hs.trans hpos₂ hpos₃))

/-- The induced sign operation preserves Boolean NAE: a constant sign
    output on a cyclic triple of comparable pairs would be a strict cycle. -/
theorem rule_nae {n : Nat} {f : Operation (fun _ : Unit => α) n}
    (hf : ListPreserving A f) (hi : Invariant P A) (hs : Strict P)
    (hle : ∀ a b, col A a b = p → P a b)
    (conn : ∀ e d : Orb A p, ∃ m, Directed (Move P) (toPositive hle e) m (toPositive hle d))
    (r : Orb A p) (mono : ∃ a b c, col A a b = p ∧ col A b c = p ∧ col A a c = p) :
    BooleanTerms.PreservesNAE (rule P r.val f) := by
  intro x y z h
  obtain ⟨a,b,c,hab,hbc,hac⟩ := mono
  have hr (i : Fin n) := realize_sign_triangle hab hbc hac (x i) (y i) (z i) (h i)
  choose a' b' c' ha hb hc using hr
  let e : EdgeTuple α n := fun i => (a' i,b' i)
  let d : EdgeTuple α n := fun i => (b' i,c' i)
  let t : EdgeTuple α n := fun i => (c' i,a' i)
  have he (i : Fin n) : Domain p (e i) := reads_domain (ha i)
  have hd (i : Fin n) : Domain p (d i) := reads_domain (hb i)
  have ht (i : Fin n) : Domain p (t i) := reads_domain (hc i)
  have sx : (fun i => sign P (e i)) = x := funext (fun i => reads_sign hs hle (ha i))
  have sy : (fun i => sign P (d i)) = y := funext (fun i => reads_sign hs hle (hb i))
  have sz : (fun i => sign P (t i)) = z := funext (fun i => reads_sign hs hle (hc i))
  have eRule := reads_rule hf hi hs hle conn r e he
  have dRule := reads_rule hf hi hs hle conn r d hd
  have tRule := reads_rule hf hi hs hle conn r t ht
  rw [sx] at eRule; rw [sy] at dRule; rw [sz] at tRule
  rw [← eRule,← dRule,← tRule]
  exact triangle_nae hs _ _ _ (output_comp hf hi e (fun i => domain_comp hle (he i)))
    (output_comp hf hi d (fun i => domain_comp hle (hd i))) (output_comp hf hi t (fun i => domain_comp hle (ht i)))


abbrev Slots : Unit → Type v := fun _ => ULift.{v} Bool

def edgeRead (t : Assignment (Slots.{v}) (fun _ : Unit => α)) : α × α := (t () ⟨false⟩,t () ⟨true⟩)

def edgeWrite (e : α × α) : Assignment (Slots.{v}) (fun _ : Unit => α) :=
  fun _ i => if i.down then e.2 else e.1

private theorem edgeRead_write (e : α × α) : edgeRead (edgeWrite e) = e := by cases e; rfl

/-- Actual ordered-pair Boolean code, with signs read from the strict
    order and domain restricted to the generating colour and its reverse. -/
noncomputable def code (hs : Strict P) (hle : ∀ a b, col A a b = p → P a b)
    (r : Orb A p) : BooleanCode (fun _ : Unit => α) (Slots.{v}) where
  domain t := Domain p (edgeRead t)
  bit t := sign P (edgeRead t)
  onto b := ⟨edgeWrite (orientedEdge b r.val),by rw [edgeRead_write]; exact rep_domain r b,
    by rw [edgeRead_write]; exact oriented_sign hs hle b r⟩

private theorem code_invariant (hs : Strict P) (hle : ∀ a b, col A a b = p → P a b)
    (hi : Invariant P A) (r : Orb A p) :
    (code hs hle r).Invariant A (emptyFrame (fun _ : Unit => α)) := by
  intro g _ t ht
  change Domain p (edgeRead t) at ht
  refine ⟨?_,?_⟩
  · change Domain p (g.forward () (edgeRead t).1,g.forward () (edgeRead t).2)
    rcases ht with ht | ht
    · exact Or.inl ((g.preserves () () _ _).trans ht)
    · exact Or.inr ((g.preserves () () _ _).trans ht)
  · change sign P (g.forward () (edgeRead t).1,g.forward () (edgeRead t).2) = sign P (edgeRead t)
    have he := hi _ _ _ _ (g.preserves () () (edgeRead t).1 (edgeRead t).2)
    cases h : sign P (edgeRead t)
    · exact (sign_false _).mpr (fun hn => (sign_false _).mp h (he.mp hn))
    · exact (sign_true _).mpr (he.mpr ((sign_true _).mp h))

private theorem code_induces {n : Nat} {f : Operation (fun _ : Unit => α) n}
    (hf : ListPreserving A f) (hi : Invariant P A) (hs : Strict P)
    (hle : ∀ a b, col A a b = p → P a b)
    (conn : ∀ e d : Orb A p, ∃ m, Directed (Move P) (toPositive hle e) m (toPositive hle d))
    (r : Orb A p) : BooleanTerms.Induces (code hs hle r) f (rule P r.val f) := by
  intro ts ht
  let e : EdgeTuple α n := fun i => edgeRead (ts i)
  change ∀ i, Domain p (e i) at ht
  exact ⟨output_domain hf e ht,reads_rule hf hi hs hle conn r e ht⟩

private theorem slots_finite : FiniteFamily (Slots.{v}) := by
  refine ⟨[⟨(),⟨false⟩⟩,⟨(),⟨true⟩⟩],?_⟩
  rintro ⟨⟨⟩,⟨b⟩⟩
  cases b <;> simp

private theorem no_matching [Infinite α] (hp : Primitive A) (E : Setoid α)
    (hE : ColourInvariant (col A) E) : ¬ PacketSwaps.TwoPointClasses (S := Unit) (X := fun _ => α) (s := ()) E := by
  intro hm
  let a := Infinite.natEmbedding α 0
  obtain ⟨b,hab,hba,hall⟩ := hm a
  have htotal := hp E hE ⟨a,b,hab,hba.symm⟩
  classical
  let f : α → Bool := fun x => decide (x = a)
  have hf : Function.Injective f := by
    intro x y he
    rcases hall x (htotal a x) with hx | hx <;> rcases hall y (htotal a y) with hy | hy
    · exact hx.trans hy.symm
    · exfalso; simp [f,hx,hy,hba] at he
    · exfalso; simp [f,hx,hy,hba] at he
    · exact hx.trans hy.symm
  exact (not_finite_iff_infinite.mpr (inferInstance : Infinite α)) (Finite.of_injective f hf)

/-- No nonempty nontotal invariant strict partial order exists on an
    infinite countable primitive homogeneous triangle-normal nonhard sort. -/
theorem partial_order_total [Countable α] [Infinite α] [∀ s t, Finite (A.Colour s t)]
    (hn : ∀ I : Unit → Type v, TriangleNormal A I)
    (hh : ∀ I : Unit → Type v, ExtendsFiniteIsomorphisms A I)
    (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (hp : Primitive A) (hs : Strict P) (hi : Invariant P A) (he : ∃ a b, P a b) :
    ∀ a b, a = b ∨ P a b ∨ P b a := by
  classical
  intro a b
  by_contra h
  have hnt : ∃ a b, Incomp P a b := ⟨a,b,fun e => h (Or.inl e),
    fun e => h (Or.inr (Or.inl e)),fun e => h (Or.inr (Or.inr e))⟩
  obtain ⟨q,hq,hs',hi',hnt'⟩ := closure_choice hs hi (full_edge_transitive hh) he hnt
  have hle (x y : α) (hc : col A x y = q) : closure q x y := closure_edge hc
  have gen (x y : α) (hc : closure q x y) : ∃ n, Directed (fun u v => col A u v = q) x n y := by
    obtain ⟨n,_,w⟩ := hc; exact ⟨n,w⟩
  obtain ⟨u,w,hw⟩ := hq
  let r : Orb A q := ⟨(u,w),hw⟩
  have conn := native_endpoint_connected hn hh hno hp hs' hi' hle gen ⟨u,w,hle u w hw⟩ hnt'
  obtain ⟨f,hf,_,hfi⟩ := OneSortInjection.injection_of_nonhard_no_matching A hh hn (no_matching hp) hno
  have mono := SelfSquares.mono_triangle hf hfi (s := ()) (p := q) ⟨u,w,hw⟩
  let C := code hs' hle r
  let g := emptyFrame (fun _ : Unit => α)
  have hJ : FiniteFamily (fun _ : Unit => PEmpty.{v+1}) := ⟨[],by rintro ⟨s,j⟩; exact j.elim⟩
  apply StandardNonhard.no_nae hno (fun _ => relocates_of_homogeneous hh)
  refine ⟨_,_,g,hJ,slots_finite,C,?_⟩
  apply C.nae_pp g hJ slots_finite hh (relocates_of_homogeneous hh) (code_invariant hs' hle hi' r)
  intro n _ F _ hF
  exact projectionAction_of_induced_nae C (code_induces hF hi' hs' hle conn r)
    (rule_idempotent hF hi' hs' hle r) (rule_nae hF hi' hs' hle conn r mono)

end NspFormalization.PrimitiveForkSigns
