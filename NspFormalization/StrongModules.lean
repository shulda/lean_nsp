import NspFormalization.CoordinateForest
import NspFormalization.OwnerQuotient

namespace NspFormalization.StrongModules
open OrbitAvoidance CoordinateForest
universe u v w
variable {G : Type u} [Group G] {α : Type v} {K : Type w}
variable (T : Action G α) (col : α → α → K)

/-- Both directed colours to every exterior point are constant on a module. -/
def Module (C : Set α) : Prop := ∀ x y, x ∈ C → y ∈ C → ∀ z, z ∉ C →
  col x z = col y z ∧ col z x = col z y

def Strong (C : Set α) : Prop := Module col C ∧
  ∀ D : Set α, Module col D → (∃ x, x ∈ C ∧ x ∈ D) → C ⊆ D ∨ D ⊆ C

def Preserves : Prop := ∀ g x y, col (T.act g x) (T.act g y) = col x y

def TripleAlign : Prop := ∀ a b c a' b' c' : α,
  col a b = col a' b' → col a c = col a' c' → col b c = col b' c' →
  ∃ g, T.act g a = a' ∧ T.act g b = b' ∧ T.act g c = c'

def translate (C : Set α) (g : G) : Set α := {x | T.act g⁻¹ x ∈ C}

@[simp] theorem mem_translate_act (C : Set α) (g : G) (x : α) :
    T.act g x ∈ translate T C g ↔ x ∈ C := by
  change T.act g⁻¹ (T.act g x) ∈ C ↔ x ∈ C
  rw [T.inv_act]

@[simp] theorem translate_one (C : Set α) : translate T C 1 = C := by
  ext x
  change T.act (1 : G)⁻¹ x ∈ C ↔ x ∈ C
  rw [inv_one,T.one_act]

theorem translate_mul (C : Set α) (a b : G) : translate T (translate T C b) a = translate T C (a*b) := by
  ext x
  change T.act b⁻¹ (T.act a⁻¹ x) ∈ C ↔ T.act (a*b)⁻¹ x ∈ C
  rw [mul_inv_rev,T.mul_act]

theorem mem_translate_move (C : Set α) (a b : G) (x : α) :
    T.act a x ∈ translate T C (a*b) ↔ x ∈ translate T C b := by
  rw [← translate_mul]
  exact mem_translate_act _ _ _ _

theorem module_translate (hc : Preserves T col) {C : Set α} (hC : Module col C) (g : G) :
    Module col (translate T C g) := by
  intro x y hx hy z hz
  have h := hC _ _ hx hy _ hz
  rw [hc g⁻¹ x z,hc g⁻¹ y z,hc g⁻¹ z x,hc g⁻¹ z y] at h
  exact h

theorem strong_translate (hc : Preserves T col) {C : Set α} (hC : Strong col C) (g : G) :
    Strong col (translate T C g) := by
  refine ⟨module_translate T col hc hC.1 g,?_⟩
  intro D hD hm
  obtain ⟨x,hx,hy⟩ := hm
  have hmeet : ∃ y, y ∈ C ∧ y ∈ translate T D g⁻¹ := by
    refine ⟨T.act g⁻¹ x,hx,?_⟩
    change T.act (g⁻¹)⁻¹ (T.act g⁻¹ x) ∈ D
    rwa [inv_inv,T.act_inv]
  rcases hC.2 _ (module_translate T col hc hD g⁻¹) hmeet with h|h
  · left
    intro y hy
    have he := h hy
    change T.act (g⁻¹)⁻¹ (T.act g⁻¹ y) ∈ D at he
    rwa [inv_inv,T.act_inv] at he
  · right
    intro y hy
    apply h
    change T.act (g⁻¹)⁻¹ (T.act g⁻¹ y) ∈ D
    rwa [inv_inv,T.act_inv]

variable {C : Set α}

theorem laminar (hc : Preserves T col) (hC : Strong col C) (a b : G)
    (hm : ∃ x, x ∈ translate T C a ∧ x ∈ translate T C b) :
    translate T C a ⊆ translate T C b ∨ translate T C b ⊆ translate T C a :=
  (strong_translate T col hc hC a).2 _ (module_translate T col hc hC.1 b) hm

def Common (C : Set α) (x y : α) : Prop := ∃ g, x ∈ translate T C g ∧ y ∈ translate T C g

theorem common_move (g : G) {x y : α} (h : Common T C x y) : Common T C (T.act g x) (T.act g y) := by
  obtain ⟨a,hx,hy⟩ := h
  exact ⟨g*a,(mem_translate_move T C g a x).mpr hx,(mem_translate_move T C g a y).mpr hy⟩

theorem common_refl (ht : Hom.Transitive T) (hn : ∃ x, x ∈ C) (x : α) : Common T C x x := by
  obtain ⟨y,hy⟩ := hn
  obtain ⟨g,rfl⟩ := ht y x
  exact ⟨g,(mem_translate_act T C g y).mpr hy,(mem_translate_act T C g y).mpr hy⟩

theorem common_symm {x y : α} (h : Common T C x y) : Common T C y x := by
  obtain ⟨g,hx,hy⟩ := h
  exact ⟨g,hy,hx⟩

theorem common_trans (hc : Preserves T col) (hC : Strong col C) {x y z : α}
    (hxy : Common T C x y) (hyz : Common T C y z) : Common T C x z := by
  obtain ⟨a,hx,hy⟩ := hxy
  obtain ⟨b,hy',hz⟩ := hyz
  rcases laminar T col hc hC a b ⟨y,hy,hy'⟩ with h|h
  · exact ⟨b,h hx,hz⟩
  · exact ⟨a,hx,h hz⟩

def commonSetoid (hc : Preserves T col) (hC : Strong col C) (ht : Hom.Transitive T)
    (hn : ∃ x, x ∈ C) : Setoid α where
  r := Common T C
  iseqv := ⟨common_refl T ht hn,common_symm T,common_trans T col hc hC⟩

/-- The union of the translates in one common-translate class is itself a module. -/
theorem common_module (hc : Preserves T col) (hC : Strong col C) (o : α) :
    Module col {x | Common T C o x} := by
  intro x y hx hy z hz
  have hxy := common_trans T col hc hC (common_symm T hx) hy
  obtain ⟨a,hxa,hya⟩ := hxy
  have hnz : z ∉ translate T C a := fun hza => hz (common_trans T col hc hC hx ⟨a,hxa,hza⟩)
  exact module_translate T col hc hC.1 a _ _ hxa hya _ hnz

/-- Under triple alignment, two translates in the same common-translate
    class cannot be disjoint. -/
theorem chain_of_common (hc : Preserves T col) (hC : Strong col C) (htri : TripleAlign T col)
    (a b : G) {x y : α} (hx : x ∈ translate T C a) (hy : y ∈ translate T C b)
    (hxy : Common T C x y) : translate T C a ⊆ translate T C b ∨ translate T C b ⊆ translate T C a := by
  classical
  by_cases hm : ∃ z, z ∈ translate T C a ∧ z ∈ translate T C b
  · exact laminar T col hc hC a b hm
  have cross (u v : α) (hu : u ∈ translate T C a) (hv : v ∈ translate T C b) : col u v = col x y := by
    have hv' : v ∉ translate T C a := fun h => hm ⟨v,h,hv⟩
    have hx' : x ∉ translate T C b := fun h => hm ⟨x,hx,h⟩
    exact ((module_translate T col hc hC.1 a) u x hu hx v hv').1.trans
      ((module_translate T col hc hC.1 b) v y hv hy x hx').2
  obtain ⟨d,hxd,hyd⟩ := hxy
  let a₀ := T.act (a*d⁻¹) x
  let a₁ := T.act (a*d⁻¹) y
  let b₀ := T.act (b*d⁻¹) x
  let b₁ := T.act (b*d⁻¹) y
  have move (t : G) (z : α) (hz : z ∈ translate T C d) : T.act (t*d⁻¹) z ∈ translate T C t := by
    have h := (mem_translate_move T C (t*d⁻¹) d z).mpr hz
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using h
  have ha₀ : a₀ ∈ translate T C a := move a x hxd
  have ha₁ : a₁ ∈ translate T C a := move a y hyd
  have hb₀ : b₀ ∈ translate T C b := move b x hxd
  have hb₁ : b₁ ∈ translate T C b := move b y hyd
  obtain ⟨g,h₀,h₁,h₂⟩ := htri a₀ a₁ b₀ a₀ b₀ b₁
    ((hc _ x y).trans (cross _ _ ha₀ hb₀).symm)
    ((cross _ _ ha₀ hb₀).trans (cross _ _ ha₀ hb₁).symm)
    ((cross _ _ ha₁ hb₀).trans (hc _ x y).symm)
  have in₀ : a₀ ∈ translate T C (g*a) := h₀ ▸ (mem_translate_move T C g a a₀).mpr ha₀
  have in₁ : b₀ ∈ translate T C (g*a) := h₁ ▸ (mem_translate_move T C g a a₁).mpr ha₁
  have notin : b₁ ∉ translate T C (g*a) := by
    rw [← h₂,mem_translate_move]
    exact fun h => hm ⟨b₀,h,hb₀⟩
  rcases laminar T col hc hC (g*a) b ⟨b₀,in₁,hb₀⟩ with h|h
  · exact (hm ⟨a₀,ha₀,h in₀⟩).elim
  · exact (notin (h hb₁)).elim

/-- A point is strictly earlier if one translate contains it but not the
    other point. Inside a common class all translates are now a chain. -/
def Before (C : Set α) (x y : α) : Prop := ∃ a, x ∈ translate T C a ∧ y ∉ translate T C a

theorem before_move (g : G) {x y : α} (h : Before T C x y) : Before T C (T.act g x) (T.act g y) := by
  obtain ⟨a,hx,hy⟩ := h
  exact ⟨g*a,(mem_translate_move T C g a x).mpr hx,fun e => hy ((mem_translate_move T C g a y).mp e)⟩

theorem before_irrefl (x : α) : ¬ Before T C x x := by rintro ⟨_,h,hn⟩; exact hn h

theorem earlier_colours (hc : Preserves T col) (hC : Strong col C) (htri : TripleAlign T col)
    {x y z : α} (hxy : Common T C x y) (hx : Before T C x z) (hy : Before T C y z) :
    col x z = col y z ∧ col z x = col z y := by
  obtain ⟨a,hxa,hza⟩ := hx
  obtain ⟨b,hyb,hzb⟩ := hy
  rcases chain_of_common T col hc hC htri a b hxa hyb hxy with h|h
  · exact module_translate T col hc hC.1 b _ _ (h hxa) hyb _ hzb
  · exact module_translate T col hc hC.1 a _ _ hxa (h hyb) _ hza

/-- Comparison of the colours of two strictly increasing pairs in one
    common-translate class. Transitivity moves their second endpoints. -/
theorem increasing_colours (hc : Preserves T col) (hC : Strong col C) (htri : TripleAlign T col)
    (ht : Hom.Transitive T) {x y z w : α}
    (hxy : Common T C x y) (hzw : Common T C z w)
    (h₁ : Before T C x y) (h₂ : Before T C z w) : col x y = col z w ∧ col y x = col w z := by
  obtain ⟨g,hg⟩ := ht y w
  have hm := common_move T g hxy
  rw [hg] at hm
  have hb := before_move T g h₁
  rw [hg] at hb
  have hall := earlier_colours T col hc hC htri
    (common_trans T col hc hC hm (common_symm T hzw)) hb h₂
  rw [← hg,hc g x y,hc g y x] at hall
  simpa only [hg] using hall

/-- A tail beginning at one membership class is a module. -/
def tail (C : Set α) (o : α) : Set α := {x | Common T C o x ∧ ¬ Before T C x o}

theorem tail_module (hc : Preserves T col) (hC : Strong col C) (htri : TripleAlign T col)
    (ht : Hom.Transitive T) (o : α) : Module col (tail T C o) := by
  classical
  intro x y hx hy z hz
  rcases (show Common T C o x ∧ ¬ Before T C x o from hx) with ⟨hx₁,hx₂⟩
  rcases (show Common T C o y ∧ ¬ Before T C y o from hy) with ⟨hy₁,hy₂⟩
  by_cases hzo : Common T C o z
  · have hb : Before T C z o := by by_contra hn; exact hz ⟨hzo,hn⟩
    obtain ⟨a,hza,hoa⟩ := hb
    have b₁ : Before T C z x := ⟨a,hza,fun h => hx₂ ⟨a,h,hoa⟩⟩
    have b₂ : Before T C z y := ⟨a,hza,fun h => hy₂ ⟨a,h,hoa⟩⟩
    have hzx := common_trans T col hc hC (common_symm T hzo) hx₁
    have hzy := common_trans T col hc hC (common_symm T hzo) hy₁
    exact ⟨(increasing_colours T col hc hC htri ht hzx hzy b₁ b₂).2,
      (increasing_colours T col hc hC htri ht hzx hzy b₁ b₂).1⟩
  · exact common_module T col hc hC o x y hx₁ hy₁ z hzo

/-- A nonempty strong module is exactly a common-translate class. -/
theorem common_class_eq (hc : Preserves T col) (hC : Strong col C) (htri : TripleAlign T col)
    (ht : Hom.Transitive T) {o : α} (ho : o ∈ C) : ∀ x, Common T C o x ↔ x ∈ C := by
  classical
  intro x
  constructor
  · intro hox
    by_contra hx
    have before : Before T C o x := ⟨1,by simpa only [translate_one] using ho,by simpa only [translate_one] using hx⟩
    obtain ⟨g,hg⟩ := ht x o
    let z := T.act g o
    have hzo : Common T C z o := by simpa only [z,hg] using common_move T g hox
    have hzbefore : Before T C z o := by simpa only [z,hg] using before_move T g before
    have hz : z ∈ C := by
      obtain ⟨a,hza,hoa⟩ := hzbefore
      have ho₁ : o ∈ translate T C 1 := by simpa only [translate_one] using ho
      rcases chain_of_common T col hc hC htri a 1 hza ho₁ hzo with h|h
      · simpa only [translate_one] using h hza
      · exact (hoa (h ho₁)).elim
    have hxtail : x ∈ tail T C o := by
      refine ⟨hox,?_⟩
      intro h
      obtain ⟨a,hxa,hoa⟩ := h
      have ho₁ : o ∈ translate T C 1 := by simpa only [translate_one] using ho
      rcases chain_of_common T col hc hC htri a 1 hxa ho₁ (common_symm T hox) with h|h
      · exact hx (by simpa only [translate_one] using h hxa)
      · exact hoa (h ho₁)
    have hotail : o ∈ tail T C o := ⟨common_refl T ht ⟨o,ho⟩ o,before_irrefl T o⟩
    rcases hC.2 _ (tail_module T col hc hC htri ht o) ⟨o,ho,hotail⟩ with h|h
    · exact (h hz).2 hzbefore
    · exact hx (h hxtail)
  · intro hx
    exact ⟨1,by simpa only [translate_one] using ho,by simpa only [translate_one] using hx⟩

/-- A translate either is the original module or is disjoint from it. -/
theorem strong_block (hc : Preserves T col) (hC : Strong col C) (htri : TripleAlign T col)
    (ht : Hom.Transitive T) (g : G) (hm : ∃ x, x ∈ C ∧ x ∈ translate T C g) : translate T C g = C := by
  obtain ⟨x,hx,hxg⟩ := hm
  ext y
  constructor
  · intro hy
    exact (common_class_eq T col hc hC htri ht hx y).mp ⟨g,hxg,hy⟩
  · intro hy
    have hxy := (common_class_eq T col hc hC htri ht hx y).mpr hy
    have hpre := common_move T g⁻¹ hxy
    have hprex : T.act g⁻¹ x ∈ C := hxg
    exact (common_class_eq T col hc hC htri ht hprex _).mp hpre

end NspFormalization.StrongModules

namespace NspFormalization.StrongModules
open OrbitAvoidance CoordinateForest BinaryExtraction CutGeometry OwnerQuotient
universe u v w
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X} {s : S}

abbrev Three := ULift.{v} (Fin 3)

def triple (a b c : X s) (i : Three.{v}) : X s :=
  if i.down.val = 0 then a else if i.down.val = 1 then b else c

theorem three_cases (i : Three.{v}) : i = ⟨0⟩ ∨ i = ⟨1⟩ ∨ i = ⟨2⟩ := by
  rcases i with ⟨i⟩
  have he : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases he with h|h|h
  · left; exact congrArg ULift.up (Fin.ext h)
  · right; left; exact congrArg ULift.up (Fin.ext h)
  · right; right; exact congrArg ULift.up (Fin.ext h)

theorem three_finite : FiniteFamily (fun _ : Unit => Three.{v}) := by
  refine ⟨[⟨(),⟨0⟩⟩,⟨(),⟨1⟩⟩,⟨(),⟨2⟩⟩],?_⟩
  rintro ⟨t,x⟩
  cases t
  rcases three_cases x with rfl|rfl|rfl <;> simp

/-- The triple-alignment assumption follows from actual homogeneous finite
    diagrams on the given real sort, even inside a sorted template. -/
theorem real_triple_align (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L) (s : S) :
    TripleAlign (sortAction A s) (A.colour s s) := by
  intro a b c a' b' c' hab hac hbc
  have hba := (A.colour_converse s s a b).trans ((congrArg (A.converse s s) hab).trans (A.colour_converse s s a' b').symm)
  have hca := (A.colour_converse s s a c).trans ((congrArg (A.converse s s) hac).trans (A.colour_converse s s a' c').symm)
  have hcb := (A.colour_converse s s b c).trans ((congrArg (A.converse s s) hbc).trans (A.colour_converse s s b' c').symm)
  have diag (x y : X s) : A.colour s s x x = A.colour s s y y :=
    ((A.identity_iff _ _ _).mpr rfl).trans (((A.identity_iff _ _ _).mpr rfl).symm)
  have same : ∀ i j : Three.{v}, A.colour s s (triple a b c i) (triple a b c j) =
      A.colour s s (triple a' b' c' i) (triple a' b' c' j) := by
    intro i j
    rcases three_cases i with rfl|rfl|rfl <;> rcases three_cases j with rfl|rfl|rfl <;>
      simp only [triple] <;> first | exact diag _ _ | exact hab | exact hac | exact hbc | exact hba | exact hca | exact hcb
  let J := Only s Three.{v}
  have hf : FiniteFamily J := only_finite (s := s) three_finite
  obtain ⟨g,hg⟩ := (relocates_of_homogeneous (J := J) hh) hf
    (onlyAssignment (triple a b c)) (onlyAssignment (triple a' b' c'))
    (only_preserves _ _ same)
  refine ⟨g,?_,?_,?_⟩
  · exact hg s (slot _ ⟨0⟩)
  · exact hg s (slot _ ⟨1⟩)
  · exact hg s (slot _ ⟨2⟩)

theorem real_preserves (A : Palette S X) (s : S) : Preserves (sortAction A s) (A.colour s s) :=
  fun g x y => g.preserves s s x y

/-- The translate equivalence of a nonempty strong module is a genuine
    invariant real cut, with all classes modules. -/
theorem real_strong_cut (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
    {C : Set (X s)} (hC : Strong (A.colour s s) C) (o : X s) (ho : o ∈ C) :
    ∃ E : Setoid (X s), ColourInvariant (A.colour s s) E ∧
      (∀ a, Module (A.colour s s) {x | E.r a x}) ∧ (∀ x, E.r o x ↔ x ∈ C) := by
  let T := sortAction A s
  let col := A.colour s s
  let E := commonSetoid T col (real_preserves A s) hC (sort_transitive (full_edge_transitive hh) s) ⟨o,ho⟩
  refine ⟨E,?_,?_,?_⟩
  · intro x y z w hc
    obtain ⟨g,_,hg⟩ := (full_edge_transitive hh) s s (x,y) (z,w) hc
    have h₁ : T.act g x = z := congrArg Prod.fst hg
    have h₂ : T.act g y = w := congrArg Prod.snd hg
    change Common T C x y ↔ Common T C z w
    rw [← h₁,← h₂]
    constructor
    · exact common_move T g
    · intro he
      have e := common_move T g⁻¹ he
      rwa [T.inv_act,T.inv_act] at e
  · exact common_module T col (real_preserves A s) hC
  · exact common_class_eq T col (real_preserves A s) hC (real_triple_align hh s)
      (sort_transitive (full_edge_transitive hh) s) ho

/-- A proper nonsingleton strong module supplies the first alternative of
    the one-sort module decomposition. -/
theorem proper_strong_cut (hh : ∀ L : S → Type v, ExtendsFiniteIsomorphisms A L)
    {C : Set (X s)} (hC : Strong (A.colour s s) C)
    (hdiv : ∃ x y, x ∈ C ∧ y ∈ C ∧ x ≠ y) (hout : ∃ z, z ∉ C) :
    ∃ E : Setoid (X s), ColourInvariant (A.colour s s) E ∧
      (∀ a, Module (A.colour s s) {x | E.r a x}) ∧
      (∃ x y, E.r x y ∧ x ≠ y) ∧ (∃ x y, ¬ E.r x y) := by
  obtain ⟨x,y,hx,hy,hne⟩ := hdiv
  obtain ⟨z,hz⟩ := hout
  obtain ⟨E,hE,hmod,hclass⟩ := real_strong_cut hh hC x hx
  exact ⟨E,hE,hmod,⟨x,y,(hclass y).mpr hy,hne⟩,⟨x,z,fun he => hz ((hclass z).mp he)⟩⟩

end NspFormalization.StrongModules
