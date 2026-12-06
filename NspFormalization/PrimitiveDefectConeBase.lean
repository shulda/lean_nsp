import NspFormalization.PrimitiveAcyclicOrder
import NspFormalization.StandardRootedInduced

namespace NspFormalization.PrimitiveDefectConeBase
open PrimitiveForks PrimitiveAcyclicOrder OrderedRootActions BinaryExtraction
open DirectedWalks SelfSquares CutGeometry RootedSquares Cslib.Complexity
universe v
variable {D : Type v} {A : Palette.{0,v,0} Unit (fun _ => D)}

abbrev Edge (p : A.Colour () ()) (x y : D) : Prop := col A x y = p

def Deficient (p : A.Colour () ()) : Prop := ∀ x y z : D, ¬ (Edge p x y ∧ Edge p y z ∧ Edge p z x)

def Maximal (p : A.Colour () ()) : Prop :=
  Occurs p ∧ Deficient p ∧ ∀ q : A.Colour () (), Occurs (A := A) (s := ()) q → Deficient (A := A) q → LeRel (OutSquare (A := A) (s := ()) q) (OutSquare p)

abbrev frame (a : D) : Assignment (fun _ : Unit => ULift.{v} Unit) (fun _ => D) := fun _ _ => a

theorem frame_finite : FiniteFamily (fun _ : Unit => ULift.{v} Unit) := FiniteFamily.of_finite

abbrev Cone (a b : D) := Root (A := A) (s := ()) (frame a) b
abbrev conePalette (a b : D) := RootedInduced.palette (A := A) (s := ()) (frame a) b

theorem root_iff (a b x : D) : SameRoot (A := A) (s := ()) (frame a) x b ↔ col A a x = col A a b := by
  constructor
  · intro h; exact h () ⟨()⟩
  · intro h t i; cases t; exact h

theorem deficient_ne_id {p : A.Colour () ()} (h : Deficient p) (a : D) : p ≠ A.identity () := by
  intro he
  have h' : Edge p a a := ((A.identity_iff _ _ _).mpr rfl).trans he.symm
  exact h a a a ⟨h',h',h'⟩

theorem converse_occurs {p : A.Colour () ()} (h : Occurs p) : Occurs (A.converse () () p) := by
  obtain ⟨a,b,hab⟩ := h
  exact ⟨b,a,(A.colour_converse () () a b).trans (congrArg (A.converse () ()) hab)⟩

theorem converse_involutive {p : A.Colour () ()} (h : Occurs p) : A.converse () () (A.converse () () p) = p := by
  obtain ⟨a,b,hab⟩ := h
  rw [← hab,← A.colour_converse () () a b,← A.colour_converse () () b a]

theorem converse_deficient {p : A.Colour () ()} (ho : Occurs p) (h : Deficient p) : Deficient (A.converse () () p) := by
  intro x y z he
  have rev {a b : D} (h' : Edge (A.converse () () p) a b) : Edge p b a :=
    (A.colour_converse () () a b).trans ((congrArg (A.converse () ()) h').trans (converse_involutive ho))
  exact h z y x ⟨rev he.2.1,rev he.1,rev he.2.2⟩

section Native
variable [Countable D] [Infinite D] [∀ s t, Finite (A.Colour s t)]
variable (hn : ∀ I : Unit → Type v, TriangleNormal A I)
variable (hh : ∀ I : Unit → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hp : Primitive A)
include hn hh hno hp

theorem injection : ModuleFreeInjection.GoodInjection A := by
  apply OneSortInjection.injection_of_nonhard_no_matching A hh hn ?_ hno
  intro E hE hm
  let a := Infinite.natEmbedding D 0
  obtain ⟨b,hab,hba,hall⟩ := hm a
  have hu := hp E hE ⟨a,b,hab,hba.symm⟩
  classical
  let f : D → Bool := fun x => decide (x = a)
  have hf : Function.Injective f := by
    intro x y he
    rcases hall x (hu a x) with hx | hx <;> rcases hall y (hu a y) with hy | hy
    · exact hx.trans hy.symm
    · exfalso; simp [f,hx,hy,hba] at he
    · exfalso; simp [f,hx,hy,hba] at he
    · exact hx.trans hy.symm
  exact (not_finite_iff_infinite.mpr (inferInstance : Infinite D)) (Finite.of_injective f hf)

theorem maximal_exists (h : ∃ p : A.Colour () (), Occurs p ∧ Deficient p) : ∃ p : A.Colour () (), Maximal (A := A) p := by
  obtain ⟨f,hf,hc,hi⟩ := injection hn hh hno hp
  obtain ⟨p,hd,ho,hm⟩ := largest_square hf hc hi (ModuleFreeInjection.pair_align hh) Deficient
    (by obtain ⟨p,ho,hd⟩ := h; exact ⟨p,hd,ho⟩)
  exact ⟨p,ho,hd,fun q hq hq' => hm q hq' hq⟩

theorem repeated_square (p : A.Colour () ()) (ho : Occurs p) : OutSquare p = InSquare p := by
  obtain ⟨f,hf,hc,hi⟩ := injection hn hh hno hp
  exact squares_equal hf hc hi (ModuleFreeInjection.pair_align hh) ho

theorem maximal_converse {p : A.Colour () ()} (hm : Maximal p) : Maximal (A.converse () () p) := by
  refine ⟨converse_occurs hm.1,converse_deficient hm.1 hm.2.1,?_⟩
  intro q hq hd x y hs
  apply (out_converse hm.1 x y).mpr
  rw [← repeated_square hn hh hno hp p hm.1]
  exact hm.2.2 q hq hd x y hs

theorem mono (p : A.Colour () ()) (ho : Occurs p) :
    ∃ a b c : D, Edge p a b ∧ Edge p b c ∧ Edge p a c := by
  obtain ⟨f,hf,_,hi⟩ := injection hn hh hno hp
  exact mono_triangle hf hi ho

omit hn hno hp [Countable D] [Infinite D] [∀ s t, Finite (A.Colour s t)] in
theorem outgoing_nonempty {p : A.Colour () ()} (ho : Occurs p) (a : D) : ∃ b, Edge p a b := by
  obtain ⟨x,y,hxy⟩ := ho
  obtain ⟨e,he,hcol⟩ := ModuleFreeInjection.point_align hh x a
  exact ⟨e y,by change A.colour () () a (e y) = p; rw [← he,hcol]; exact hxy⟩

theorem cone_infinite (a b : D) (hne : col A a b ≠ A.identity ()) : Infinite (Cone (A := A) a b) := by
  classical
  apply not_finite_iff_infinite.mp
  intro hfin
  let : Fintype (Cone (A := A) a b) := Fintype.ofFinite _
  let n := Fintype.card (Cone (A := A) a b) + 1
  obtain ⟨f,hf,_,hi⟩ := injection hn hh hno hp
  obtain ⟨l,hl⟩ := monoLine_three hf hi (p := col A a b) ⟨a,b,rfl⟩
  obtain ⟨g,hg⟩ := RootedGrid.monoLine_of_triangle hn hne hl (n+1)
  obtain ⟨e,he,hcol⟩ := ModuleFreeInjection.point_align hh (g 0) a
  let lift (i : Fin n) : Cone (A := A) a b := ⟨e (g i.succ), (root_iff a b _).mpr (by
    calc
      col A a (e (g i.succ)) = col A (e (g 0)) (e (g i.succ)) := congrArg (fun t => col A t (e (g i.succ))) he.symm
      _ = col A (g 0) (g i.succ) := hcol _ _
      _ = col A a b := hg _ _ (by change 0 < i.val + 1; omega))⟩
  have inj : Function.Injective lift := by
    intro i j h
    have heq : g i.succ = g j.succ := e.injective (show e (g i.succ) = e (g j.succ) from congrArg (fun z : Cone (A := A) a b => z.val) h)
    have heq' := RootedGrid.mono_injective hne hg heq
    exact Fin.succ_inj.mp heq'
  have hcard := Fintype.card_le_of_injective lift inj
  rw [Fintype.card_fin] at hcard
  exact Nat.not_succ_le_self _ hcard

omit hn hno hp [Countable D] [Infinite D] [∀ s t, Finite (A.Colour s t)] in
/-- The palette of a realized outgoing cone is exactly the actual incoming
    repeated square, including the identity and all realized converses. -/
theorem cone_pair (a b x y : D) : InSquare (col A a b) x y ↔
    ∃ u v : Cone (A := A) a b, col A u.val v.val = col A x y := by
  constructor
  · rintro ⟨z,hx,hy⟩
    obtain ⟨e,he,hcol⟩ := ModuleFreeInjection.point_align hh z a
    refine ⟨⟨e x,(root_iff a b _).mpr ?_⟩,⟨e y,(root_iff a b _).mpr ?_⟩,hcol x y⟩
    · exact (congrArg (fun t => col A t (e x)) he.symm).trans ((hcol z x).trans hx)
    · exact (congrArg (fun t => col A t (e y)) he.symm).trans ((hcol z y).trans hy)
  · rintro ⟨u,v,h⟩
    exact in_transport (ModuleFreeInjection.pair_align hh) h ⟨a,(root_iff a b _).mp u.property,(root_iff a b _).mp v.property⟩

omit hno hp [Countable D] [Infinite D] [∀ s t, Finite (A.Colour s t)] in
theorem copy (a b : D) {I : Type v} [Finite I] (f : I → D)
    (hs : ∀ i j, InSquare (col A a b) (f i) (f j)) :
    ∃ g : I → Cone (A := A) a b, ∀ i j, col A (g i).val (g j).val = col A (f i) (f j) := by
  obtain ⟨t,ht,hr⟩ := RootedCopy.copy_single (frame a) frame_finite hn hh f b (by
    intro i j
    obtain ⟨u,v,h⟩ := (cone_pair hh a b (f i) (f j)).mp (hs i j)
    exact ⟨u.val,v.val,u.property,v.property,h⟩)
  exact ⟨fun i => ⟨t i,hr i⟩,ht⟩

end Native

/-- A positive return in a realized nonidentity orbital makes mutual
    reachability nontrivial. Primitivity then gives strong connectivity. -/
theorem strongly_of_return (hh : ∀ I : Unit → Type v, ExtendsFiniteIsomorphisms A I)
    (hp : Primitive A) {p : A.Colour () ()} (hne : p ≠ A.identity ())
    (hr : ∃ a : D, closure p a a) : StronglyConnected (Edge p) := by
  let Reach (a b : D) := a = b ∨ closure p a b
  have rt (a b c : D) (h : Reach a b) (h' : Reach b c) : Reach a c := by
    rcases h with rfl | ⟨n,hn,w⟩
    · exact h'
    rcases h' with rfl | ⟨m,hm,w'⟩
    · exact Or.inr ⟨n,hn,w⟩
    exact Or.inr ⟨n+m,by omega,w.append w'⟩
  let E : Setoid D := ⟨fun a b => Reach a b ∧ Reach b a,
    fun _ => ⟨Or.inl rfl,Or.inl rfl⟩,fun h => ⟨h.2,h.1⟩,
    fun h h' => ⟨rt _ _ _ h.1 h'.1,rt _ _ _ h'.2 h.2⟩⟩
  have ri (a b c d : D) (he : col A a b = col A c d) : Reach a b ↔ Reach c d := by
    have id : a = b ↔ c = d := by change A.colour () () a b = A.colour () () c d at he; rw [← A.identity_iff () a b,← A.identity_iff () c d,he]
    exact or_congr id (closure_invariant (p := p) (full_edge_transitive hh) _ _ _ _ he)
  have inv : ColourInvariant (col A) E := by
    intro a b c d he
    exact and_congr (ri _ _ _ _ he) (ri _ _ _ _ (by change A.colour () () b a = A.colour () () d c; exact (A.colour_converse () () a b).trans ((congrArg (A.converse () ()) he).trans (A.colour_converse () () c d).symm)))
  obtain ⟨a,n,hn,w⟩ := hr
  have nontrivial : ∃ a b, E.r a b ∧ a ≠ b := by
    cases w with
    | nil => omega
    | @cons a b c n h w =>
      have hn' : a ≠ b := fun he => hne (h.symm.trans ((A.identity_iff _ _ _).mpr he))
      refine ⟨a,b,⟨Or.inr (closure_edge h),?_⟩,hn'⟩
      by_cases h0 : n = 0
      · subst n; exact Or.inl (Directed.nil_eq w)
      · exact Or.inr ⟨n,by omega,w⟩
  intro x y
  rcases (hp E inv nontrivial x y).1 with h | ⟨n,_,w⟩
  · subst y; exact ⟨0,.nil _⟩
  · exact ⟨n,w⟩

section Ordered
variable [LinearOrder D]

/-- In a colour-read linear order no realized diversity colour has a
    directed monochromatic triangle. -/
theorem ordered_deficient (ho : OrderReads A ()) {p : A.Colour () ()}
    (hr : Occurs p) (hne : p ≠ A.identity ()) : Deficient p := by
  intro a b c he
  rcases (forward_or_converse ho hr hne).1 with h | h
  · have h₁ := forward_reads ho h he.1
    have h₂ := forward_reads ho h he.2.1
    have h₃ := forward_reads ho h he.2.2
    exact lt_asymm (h₁.trans h₂) h₃
  · have rev {x y : D} (h' : Edge p x y) : Edge (A.converse () () p) y x :=
      (A.colour_converse () () x y).trans (congrArg (A.converse () ()) h')
    have h₁ := forward_reads ho h (rev he.1)
    have h₂ := forward_reads ho h (rev he.2.1)
    have h₃ := forward_reads ho h (rev he.2.2)
    exact lt_asymm (h₂.trans h₁) h₃

/-- On a freely coloured order every realized diversity colour has a
    common successor over any pair, even if the colour points backwards. -/
theorem free_out_square (hh : ∀ I : Unit → Type v, ExtendsFiniteIsomorphisms A I)
    (ho : OrderReads A ()) (hf : Free A) {p : A.Colour () ()}
    (hr : Occurs p) (hne : p ≠ A.identity ()) (a b : D) : OutSquare p a b := by
  have strict (x y : D) (hxy : x < y) : OutSquare p x y := by
    let q := col A x y
    have hq : Forward (A := A) q := ⟨x,y,hxy,rfl⟩
    rcases (forward_or_converse ho hr hne).1 with h | h
    · obtain ⟨u,v,w,huv,hvw,huw⟩ := hf q p p hq h h
      exact out_transport (ModuleFreeInjection.pair_align hh) huv ⟨w,huw,hvw⟩
    · obtain ⟨u,v,w,huv,hvw,huw⟩ := hf (A.converse () () p) q (A.converse () () p) h hq h
      have rev {s t : D} (h' : Edge (A.converse () () p) s t) : Edge p t s :=
        (A.colour_converse () () s t).trans ((congrArg (A.converse () ()) h').trans (converse_involutive hr))
      exact out_transport (ModuleFreeInjection.pair_align hh) hvw ⟨u,rev huv,rev huw⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact strict _ _ hab
  · obtain ⟨c,hc⟩ := outgoing_nonempty hh hr a
    exact ⟨c,hc,hc⟩
  · obtain ⟨c,h₁,h₂⟩ := strict _ _ hba
    exact ⟨c,h₂,h₁⟩

end Ordered

section MaximalCone
variable [Countable D] [Infinite D] [∀ s t, Finite (A.Colour s t)]
variable (hn : ∀ I : Unit → Type v, TriangleNormal A I)
variable (hh : ∀ I : Unit → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hp : Primitive A)
variable (a b : D)
local notation "B" => conePalette (A := A) a b
local notation "C" => Cone (A := A) a b
local notation "r" => col A a b

include hn hh hno hp

theorem square_refl (x : D) : InSquare r x x := by
  rw [← repeated_square hn hh hno hp r ⟨a,b,rfl⟩]
  obtain ⟨z,hz⟩ := outgoing_nonempty hh (p := r) ⟨a,b,rfl⟩ x
  exact ⟨z,hz,hz⟩

omit hn hh hno hp [Countable D] [Infinite D] [∀ s t, Finite (A.Colour s t)] in
theorem square_symm {x y : D} (h : InSquare r x y) : InSquare r y x := by
  obtain ⟨z,h₁,h₂⟩ := h
  exact ⟨z,h₂,h₁⟩

/-- A realized colour on the cone which is acyclic there cannot have a
    cyclic triangle in the ambient sort. The finite diagram is copied
    with all three chords, not just a path. -/
theorem deficient_of_cone {q : A.Colour () ()} (hq : Occurs (A := B) (s := ()) q)
    (hd : Deficient (A := B) q) : Deficient q := by
  intro x y z hcycle
  obtain ⟨u,v,huv⟩ := hq
  have sq {x y : D} (h : Edge q x y) : InSquare r x y :=
    (cone_pair hh a b x y).mpr ⟨u,v,huv.trans h.symm⟩
  have xy := sq hcycle.1
  have yz := sq hcycle.2.1
  have zx := sq hcycle.2.2
  let f (i : ULift.{v} (Fin 3)) : D := if i.down = 0 then x else if i.down = 1 then y else z
  have hav (i j : ULift.{v} (Fin 3)) : InSquare r (f i) (f j) := by
    have hi : i.down = 0 ∨ i.down = 1 ∨ i.down = 2 := by omega
    have hj : j.down = 0 ∨ j.down = 1 ∨ j.down = 2 := by omega
    rcases hi with hi|hi|hi <;> rcases hj with hj|hj|hj <;>
      simp [f,hi,hj] <;> first
      | exact square_refl hn hh hno hp a b _
      | exact xy
      | exact yz
      | exact zx
      | exact square_symm a b xy
      | exact square_symm a b yz
      | exact square_symm a b zx
  obtain ⟨g,hg⟩ := copy hn hh a b f hav
  apply hd (g ⟨0⟩) (g ⟨1⟩) (g ⟨2⟩)
  exact ⟨(hg ⟨0⟩ ⟨1⟩).trans hcycle.1,(hg ⟨1⟩ ⟨2⟩).trans hcycle.2.1,(hg ⟨2⟩ ⟨0⟩).trans hcycle.2.2⟩

omit hn hno hp [Countable D] [Infinite D] [∀ s t, Finite (A.Colour s t)] in
/-- If the cone is freely ordered, every diversity colour of its palette
    has a repeated square containing the whole cone square. -/
theorem free_square_le [LinearOrder C] (ho : OrderReads B ()) (hf : Free B)
    {q : A.Colour () ()} (hq : Occurs (A := B) (s := ()) q) (hne : q ≠ A.identity ()) :
    LeRel (InSquare r) (OutSquare q) := by
  intro x y hs
  obtain ⟨u,v,h⟩ := (cone_pair hh a b x y).mp hs
  obtain ⟨w,hw,hw'⟩ := free_out_square (A := B) (RootedInduced.homogeneous (s := ()) (frame a) b frame_finite hh) ho hf hq hne u v
  exact out_transport (ModuleFreeInjection.pair_align hh) h ⟨w.val,hw,hw'⟩

/-- Maximal deficiency and a colour-read order on the cone force the repeated
    square to be an actual equivalence, and hence universal. -/
theorem universal_of_order [LinearOrder C] (hm : Maximal r) (ho : OrderReads B ()) :
    ∀ x y : D, InSquare r x y := by
  obtain ⟨f,hf',hc,hi⟩ := injection hn hh hno hp
  have ha := ModuleFreeInjection.pair_align hh
  have bound (q : A.Colour () ()) (hq : Occurs (A := B) (s := ()) q) : LeRel (OutSquare q) (InSquare r) := by
    by_cases hne : q = A.identity ()
    · intro x y h
      obtain ⟨z,hx,hy⟩ := h
      have hx' := (A.identity_iff _ _ _).mp (hx.trans hne)
      have hy' := (A.identity_iff _ _ _).mp (hy.trans hne)
      rw [hx',hy']
      exact square_refl hn hh hno hp a b _
    · obtain ⟨u,v,huv⟩ := hq
      have hq' : Occurs (A := B) (s := ()) q := ⟨u,v,huv⟩
      have hd : Deficient (A := B) q := ordered_deficient ho hq' hne
      have hb := hm.2.2 q ⟨u.val,v.val,huv⟩ (deficient_of_cone hn hh hno hp a b hq' hd)
      rw [← repeated_square hn hh hno hp r hm.1]
      exact hb
  have trans (x y z : D) (hxy : InSquare r x y) (hyz : InSquare r y z) : InSquare r x z := by
    let p := col A x y
    let q := col A z y
    obtain ⟨u,v,huv⟩ := (cone_pair hh a b x y).mp hxy
    obtain ⟨u',v',huv'⟩ := (cone_pair hh a b z y).mp (square_symm a b hyz)
    have hp' : Occurs (A := A) (s := ()) p := ⟨x,y,rfl⟩
    have hq' : Occurs (A := A) (s := ()) q := ⟨z,y,rfl⟩
    rcases selects_one hf' hc hp' hq' with hs | hs
    · exact bound p ⟨u,v,huv⟩ x z (mixed_out_left hf' hi ha hs rfl rfl)
    · exact bound q ⟨u',v',huv'⟩ x z (mixed_out_right hf' hi ha hs rfl rfl)
  let E : Setoid D := ⟨InSquare r,square_refl hn hh hno hp a b,fun h => square_symm a b h,fun h h' => trans _ _ _ h h'⟩
  have inv : ColourInvariant (col A) E := fun _ _ _ _ h => ⟨in_transport ha h,in_transport ha h.symm⟩
  have hab : InSquare r a b := in_contains hf' hi ha rfl
  have hne : a ≠ b := fun he => deficient_ne_id hm.2.1 a ((A.identity_iff _ _ _).mpr he)
  exact hp E inv ⟨a,b,hab,hne⟩

/-- An ordered cone of a maximal deficient colour is impossible
    when that colour has a positive return in the ambient sort. -/
theorem not_ordered_cone [LinearOrder C] (hm : Maximal r) (ho : OrderReads B ())
    (hret : ∃ x : D, closure r x x) : False := by
  have hall := universal_of_order hn hh hno hp a b hm ho
  obtain ⟨x,n,hn',w⟩ := hret
  obtain ⟨V,u,v,hu,hv,hw⟩ := RootedCopy.finite_walk_support w
  obtain ⟨g,hg⟩ := copy hn hh a b (fun i : V => i.val) (fun _ _ => hall _ _)
  have hg' := hw.map (R' := fun x y : C => col B x y = r) g (fun i j h => (hg i j).trans h)
  have huv : u = v := Subtype.ext (hu.trans hv.symm)
  have hocc : Occurs (A := B) (s := ()) r := by
    obtain ⟨u,v,h⟩ := (cone_pair hh a b a b).mp (hall a b)
    exact ⟨u,v,h⟩
  have hnid := deficient_ne_id hm.2.1 a
  rw [huv] at hg'
  rcases (forward_or_converse ho hocc hnid).1 with h | h
  · have he : closure (A := B) r (g v) (g v) := ⟨n,hn',hg'⟩
    exact lt_irrefl _ (closure_le (P := fun x y : C => x < y) ⟨lt_irrefl,fun h h' => h.trans h'⟩
      (fun _ _ h' => forward_reads ho h h') _ _ he)
  · have rev {x y : C} (h' : col B x y = r) : y < x := by
      apply forward_reads ho h
      exact (A.colour_converse () () x.val y.val).trans (congrArg (A.converse () ()) h')
    have he : closure (A := B) r (g v) (g v) := ⟨n,hn',hg'⟩
    exact lt_irrefl _ (closure_le (P := fun x y : C => y < x) ⟨lt_irrefl,fun h h' => h'.trans h⟩
      (fun _ _ h' => rev h') _ _ he)

/-- The order alternative is excluded for an actual maximal deficient
    rooted cone, so its realized generating colour is strongly connected. -/
theorem rooted_connected (hm : Maximal r) (hret : ∃ x : D, closure r x x) :
    StronglyConnected (fun x y : C => col A x.val y.val = r) := by
  have hnid := deficient_ne_id hm.2.1 a
  let : Countable C := Function.Injective.countable Subtype.val_injective
  let : Infinite C := cone_infinite hn hh hno hp a b hnid
  have hn' := RootedInduced.normal (s := ()) (frame a) b frame_finite hn hh
  have hh' := RootedInduced.homogeneous (s := ()) (frame a) b frame_finite hh
  have hno' := StandardRootedInduced.nonhard (s := ()) (frame a) b frame_finite hh hno
  have hp' : Primitive B := RootedInduced.primitive (s := ()) (frame a) b frame_finite hn hh hno hp
  obtain ⟨f,hf,_,hi⟩ := injection hn hh hno hp
  have hr : Occurs (A := B) (s := ()) r := by
    obtain ⟨u,v,h⟩ := (cone_pair hh a b a b).mp (in_contains hf hi (ModuleFreeInjection.pair_align hh) rfl)
    exact ⟨u,v,h⟩
  by_cases h : ∃ x : C, closure (A := B) r x x
  · exact strongly_of_return hh' hp' hnid h
  · have ac : Acyclic (A := B) r := fun x hx => h ⟨x,hx⟩
    obtain ⟨O,_,ho⟩ := order_of_acyclic hn' hh' hno' hp' r hr ac
    let : LinearOrder C := O
    exact (not_ordered_cone hn hh hno hp a b hm ho hret).elim

end MaximalCone

/-- Reverse a finite directed walk while changing every edge by a
    specified converse-preserving map. -/
theorem reverse_map {X Y : Type v} {R : X → X → Prop} {Q : Y → Y → Prop}
    (f : X → Y) (hf : ∀ x y, R x y → Q (f y) (f x))
    {x y : X} {n : Nat} (w : Directed R x n y) : Directed Q (f y) n (f x) := by
  induction w with
  | nil x => exact .nil _
  | @cons x z y n h _ ih => exact ih.append (.edge (hf _ _ h))

section ActualCones
variable [Countable D] [Infinite D] [∀ s t, Finite (A.Colour s t)]
variable (hn : ∀ I : Unit → Type v, TriangleNormal A I)
variable (hh : ∀ I : Unit → Type v, ExtendsFiniteIsomorphisms A I)
variable (hno : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
variable (hp : Primitive A)
include hn hh hno hp

theorem outgoing_connected {p : A.Colour () ()} (hm : Maximal p)
    (hret : ∃ x : D, closure p x x) (a : D) :
    StronglyConnected (fun x y : {b : D // Edge p a b} => Edge p x.val y.val) := by
  obtain ⟨b,hb⟩ := outgoing_nonempty hh hm.1 a
  change col A a b = p at hb
  subst p
  let toCone (x : Cone (A := A) a b) : {x : D // Edge (col A a b) a x} := ⟨x.val,(root_iff a b _).mp x.property⟩
  let fromCone (x : {x : D // Edge (col A a b) a x}) : Cone (A := A) a b := ⟨x.val,(root_iff a b _).mpr x.property⟩
  intro x y
  obtain ⟨n,w⟩ := rooted_connected hn hh hno hp a b hm hret (fromCone x) (fromCone y)
  exact ⟨n,w.map (R' := fun x y : {x : D // Edge (col A a b) a x} => Edge (col A a b) x.val y.val) toCone (fun _ _ h => h)⟩

theorem incoming_connected {p : A.Colour () ()} (hm : Maximal p)
    (hret : ∃ x : D, closure p x x) (a : D) :
    StronglyConnected (fun x y : {b : D // Edge p b a} => Edge p x.val y.val) := by
  let q := A.converse () () p
  have conv {x y : D} (h : Edge p x y) : Edge q y x :=
    (A.colour_converse () () x y).trans (congrArg (A.converse () ()) h)
  have conv' {x y : D} (h : Edge q x y) : Edge p y x :=
    (A.colour_converse () () x y).trans ((congrArg (A.converse () ()) h).trans (converse_involutive hm.1))
  have ret : ∃ x : D, closure q x x := by
    obtain ⟨x,n,hn',w⟩ := hret
    exact ⟨x,n,hn',reverse_map (Q := Edge q) id (fun _ _ h => conv h) w⟩
  have sc := outgoing_connected hn hh hno hp (maximal_converse hn hh hno hp hm) ret a
  let toCone (x : {b : D // Edge q a b}) : {b : D // Edge p b a} := ⟨x.val,conv' x.property⟩
  let fromCone (x : {b : D // Edge p b a}) : {b : D // Edge q a b} := ⟨x.val,conv x.property⟩
  intro x y
  obtain ⟨n,w⟩ := sc (fromCone y) (fromCone x)
  exact ⟨n,reverse_map (Q := fun x y : {b : D // Edge p b a} => Edge p x.val y.val) toCone (fun _ _ h => conv' h) w⟩

end ActualCones

end NspFormalization.PrimitiveDefectConeBase
