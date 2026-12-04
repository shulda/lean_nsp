import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Hom.Basic

namespace NspFormalization

universe u v w

/-- Proper nonempty lower cuts with no greatest element. -/
structure OpenCut (A : Type u) [LinearOrder A] where
  carrier : Set A
  nonempty : ∃ a, a ∈ carrier
  proper : ∃ a, a ∉ carrier
  lower : ∀ {a b}, a ≤ b → b ∈ carrier → a ∈ carrier
  rounded : ∀ a ∈ carrier, ∃ b ∈ carrier, a < b

namespace OpenCut
variable {A : Type u} [LinearOrder A]

instance : Membership A (OpenCut A) := ⟨fun c a => a ∈ c.carrier⟩

@[ext] theorem ext {L U : OpenCut A} (h : ∀ a, a ∈ L ↔ a ∈ U) : L = U := by
  cases L
  cases U
  congr
  exact Set.ext h

instance : PartialOrder (OpenCut A) where
  le L U := ∀ a, a ∈ L → a ∈ U
  le_refl _ _ h := h
  le_trans _ _ _ h g a ha := g a (h a ha)
  le_antisymm _ _ h g := ext (fun a => ⟨h a,g a⟩)

theorem mem_of_le {L U : OpenCut A} (h : L ≤ U) {a : A} (ha : a ∈ L) : a ∈ U := h a ha

theorem cut_total (L U : OpenCut A) : L ≤ U ∨ U ≤ L := by
  classical
  by_cases h : L ≤ U
  · exact Or.inl h
  · right
    obtain ⟨a,ha,hn⟩ : ∃ a, a ∈ L ∧ a ∉ U := by
      by_contra hh
      apply h
      intro a ha
      by_contra hn
      exact hh ⟨a,ha,hn⟩
    intro b hb
    apply L.lower _ ha
    by_contra hab
    exact hn (U.lower (le_of_not_ge hab) hb)

noncomputable instance : LinearOrder (OpenCut A) where
  le_total := cut_total
  toDecidableLE := Classical.decRel _
  toDecidableEq := Classical.decEq _
  toDecidableLT := Classical.decRel _

/-- A member of a lower cut lies below any nonmember. -/
theorem lt_of_mem_notMem {L : OpenCut A} {a b : A} (ha : a ∈ L) (hb : b ∉ L) : a < b :=
  lt_of_not_ge (fun h => hb (L.lower h ha))

theorem lt_iff_witness {L U : OpenCut A} : L < U ↔ L ≤ U ∧ ∃ a, a ∈ U ∧ a ∉ L := by
  classical
  constructor
  · intro h
    refine ⟨le_of_lt h,?_⟩
    by_contra hn
    apply not_le_of_gt h
    intro a ha
    by_contra hh
    exact hn ⟨a,ha,hh⟩
  · rintro ⟨h,a,ha,hn⟩
    exact lt_of_le_not_ge h (fun g => hn (g a ha))

section Principal


def principal [DenselyOrdered A] [NoMinOrder A] (a : A) : OpenCut A where
  carrier := {b | b < a}
  nonempty := exists_lt a
  proper := ⟨a,lt_irrefl a⟩
  lower := fun h hb => lt_of_le_of_lt h hb
  rounded := fun _ h => by
    obtain ⟨b,hb,hba⟩ := exists_between h
    exact ⟨b,hba,hb⟩

@[simp] theorem mem_principal [DenselyOrdered A] [NoMinOrder A] (a b : A) : b ∈ principal a ↔ b < a := Iff.rfl

theorem principal_strictMono [DenselyOrdered A] [NoMinOrder A] : StrictMono (principal (A := A)) := by
  intro a b hab
  apply lt_iff_witness.mpr
  exact ⟨fun _ h => lt_trans h hab,a,hab,lt_irrefl a⟩

theorem principal_lt_iff [DenselyOrdered A] [NoMinOrder A] {a : A} {U : OpenCut A} : principal a < U ↔ a ∈ U := by
  constructor
  · intro h
    obtain ⟨_,b,hb,hn⟩ := lt_iff_witness.mp h
    exact U.lower (le_of_not_gt hn) hb
  · intro h
    exact lt_iff_witness.mpr ⟨fun b hb => U.lower (le_of_lt hb) h,a,h,lt_irrefl a⟩

theorem principal_dense [DenselyOrdered A] [NoMinOrder A] {L U : OpenCut A} (h : L < U) :
    ∃ a, L < principal a ∧ principal a < U := by
  obtain ⟨_,b,hb,hn⟩ := lt_iff_witness.mp h
  obtain ⟨c,hc,hbc⟩ := U.rounded b hb
  exact ⟨c,lt_iff_witness.mpr ⟨fun a ha => lt_trans (lt_of_mem_notMem ha hn) hbc,b,hbc,hn⟩,
    principal_lt_iff.mpr hc⟩

instance [DenselyOrdered A] [NoMinOrder A] : DenselyOrdered (OpenCut A) := ⟨fun _ _ h => by
  obtain ⟨a,h₁,h₂⟩ := principal_dense h
  exact ⟨principal a,h₁,h₂⟩⟩

instance [DenselyOrdered A] [NoMinOrder A] : NoMinOrder (OpenCut A) := ⟨fun L => by
  obtain ⟨a,ha⟩ := L.nonempty
  exact ⟨principal a,principal_lt_iff.mpr ha⟩⟩

instance [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A] : NoMaxOrder (OpenCut A) := ⟨fun L => by
  obtain ⟨a,ha⟩ := L.proper
  obtain ⟨b,hab⟩ := exists_gt a
  exact ⟨principal b,lt_iff_witness.mpr ⟨fun x hx => lt_trans (lt_of_mem_notMem hx ha) hab,a,hab,ha⟩⟩⟩

end Principal

/-- Supremum of a nonempty bounded-above family of points. -/
def supPoints [DenselyOrdered A] [NoMinOrder A] (T : Set A)
    (hne : ∃ t, t ∈ T) (hb : ∃ b, ∀ t ∈ T, t ≤ b) : OpenCut A where
  carrier := {a | ∃ t ∈ T, a < t}
  nonempty := by
    obtain ⟨t,ht⟩ := hne
    obtain ⟨a,ha⟩ := exists_lt t
    exact ⟨a,t,ht,ha⟩
  proper := by
    obtain ⟨b,hb⟩ := hb
    exact ⟨b,fun ⟨t,ht,h⟩ => (not_lt_of_ge (hb t ht)) h⟩
  lower := by
    intro a b hab ⟨t,ht,hbt⟩
    exact ⟨t,ht,lt_of_le_of_lt hab hbt⟩
  rounded := by
    rintro a ⟨t,ht,hat⟩
    obtain ⟨b,hab,hbt⟩ := exists_between hat
    exact ⟨b,⟨t,ht,hbt⟩,hab⟩

/-- The extra strict inequality removes a possible greatest lower bound. -/
def infPoints [DenselyOrdered A] [NoMinOrder A] (T : Set A)
    (hne : ∃ t, t ∈ T) (hb : ∃ b, ∀ t ∈ T, b ≤ t) : OpenCut A where
  carrier := {a | ∃ b, a < b ∧ ∀ t ∈ T, b ≤ t}
  nonempty := by
    obtain ⟨b,hb⟩ := hb
    obtain ⟨a,ha⟩ := exists_lt b
    exact ⟨a,b,ha,hb⟩
  proper := by
    obtain ⟨t,ht⟩ := hne
    exact ⟨t,fun ⟨b,h,hb⟩ => (not_lt_of_ge (hb t ht)) h⟩
  lower := by
    intro a b hab ⟨c,hbc,hc⟩
    exact ⟨c,lt_of_le_of_lt hab hbc,hc⟩
  rounded := by
    rintro a ⟨b,hab,hb⟩
    obtain ⟨c,hac,hcb⟩ := exists_between hab
    exact ⟨c,⟨b,hcb,hb⟩,hac⟩

theorem supPoints_le_iff [DenselyOrdered A] [NoMinOrder A] (T : Set A)
    (hne : ∃ t, t ∈ T) (hb : ∃ b, ∀ t ∈ T, t ≤ b) (U : OpenCut A) :
    supPoints T hne hb ≤ U ↔ ∀ t ∈ T, principal t ≤ U := by
  constructor
  · intro h t ht a ha
    exact h a ⟨t,ht,ha⟩
  · intro h a ⟨t,ht,ha⟩
    exact h t ht a ha

theorem le_infPoints_iff [DenselyOrdered A] [NoMinOrder A] (T : Set A)
    (hne : ∃ t, t ∈ T) (hb : ∃ b, ∀ t ∈ T, b ≤ t) (L : OpenCut A) :
    L ≤ infPoints T hne hb ↔ ∀ t ∈ T, L ≤ principal t := by
  constructor
  · intro h t ht a ha
    obtain ⟨b,hab,hb'⟩ := h a ha
    exact lt_of_lt_of_le hab (hb' t ht)
  · intro h a ha
    obtain ⟨b,hb',hab⟩ := L.rounded a ha
    exact ⟨b,hab,fun t ht => le_of_lt (h t ht b hb')⟩

variable {B : Type v} [LinearOrder B]

/-- Increasing bijections transport cuts by direct image. -/
def map (e : A ≃o B) (L : OpenCut A) : OpenCut B where
  carrier := {b | e.symm b ∈ L}
  nonempty := by
    obtain ⟨a,ha⟩ := L.nonempty
    exact ⟨e a,by change e.symm (e a) ∈ L; rw [e.symm_apply_apply]; exact ha⟩
  proper := by
    obtain ⟨a,ha⟩ := L.proper
    exact ⟨e a,by change e.symm (e a) ∉ L; rw [e.symm_apply_apply]; exact ha⟩
  lower := fun h hb => L.lower (e.symm.monotone h) hb
  rounded := by
    intro b hb
    obtain ⟨a,ha,hba⟩ := L.rounded _ hb
    exact ⟨e a,by change e.symm (e a) ∈ L; rw [e.symm_apply_apply]; exact ha,by simpa using e.strictMono hba⟩

@[simp] theorem mem_map (e : A ≃o B) (L : OpenCut A) (b : B) :
    b ∈ map e L ↔ e.symm b ∈ L := Iff.rfl

theorem map_le_iff (e : A ≃o B) (L U : OpenCut A) : map e L ≤ map e U ↔ L ≤ U := by
  constructor
  · intro h a ha
    have g := h (e a) (by simpa using ha : e a ∈ map e L)
    simpa using g
  · intro h b hb
    exact h _ hb

def mapIso (e : A ≃o B) : OpenCut A ≃o OpenCut B where
  toFun := map e
  invFun := map e.symm
  left_inv L := ext (by intro a; simp)
  right_inv U := ext (by intro b; simp)
  map_rel_iff' := map_le_iff e _ _

@[simp] theorem map_principal [DenselyOrdered A] [NoMinOrder A]
    [DenselyOrdered B] [NoMinOrder B] (e : A ≃o B) (a : A) :
    map e (principal a) = principal (e a) := by
  apply ext
  intro b
  simp only [mem_map,mem_principal]
  exact ⟨fun h => by simpa using e.strictMono h,
    fun h => by simpa using e.symm.strictMono h⟩

/-- Reverse a proper open lower cut by removing the possible endpoint of
    its upper complement. A complement alone need not be open. -/
def reverse [NoMaxOrder A] [DenselyOrdered A] (L : OpenCut A) : OpenCut Aᵒᵈ where
  carrier := {a | ∃ b : A, b ∉ L ∧ b < OrderDual.ofDual a}
  nonempty := by
    obtain ⟨b,hb⟩ := L.proper
    obtain ⟨a,ha⟩ := exists_gt b
    exact ⟨OrderDual.toDual a,b,hb,ha⟩
  proper := by
    obtain ⟨a,ha⟩ := L.nonempty
    exact ⟨OrderDual.toDual a,fun ⟨b,hb,h⟩ => hb (L.lower (le_of_lt h) ha)⟩
  lower := by
    intro a b hab ⟨c,hc,hcb⟩
    exact ⟨c,hc,lt_of_lt_of_le hcb hab⟩
  rounded := by
    rintro a ⟨b,hb,hba⟩
    obtain ⟨c,hbc,hca⟩ := exists_between hba
    exact ⟨OrderDual.toDual c,⟨b,hb,hbc⟩,hca⟩

@[simp] theorem mem_reverse [NoMaxOrder A] [DenselyOrdered A]
    (L : OpenCut A) (a : A) : OrderDual.toDual a ∈ reverse L ↔ ∃ b, b ∉ L ∧ b < a := Iff.rfl

theorem reverse_reverse [NoMinOrder A] [NoMaxOrder A] [DenselyOrdered A] (L : OpenCut A) :
    reverse (reverse L) = L := by
  apply ext
  intro a
  change (∃ b : A, (¬ ∃ c : A, c ∉ L ∧ c < b) ∧ a < b) ↔ a ∈ L
  constructor
  · rintro ⟨b,hb,hab⟩
    classical
    by_contra hn
    exact hb ⟨a,hn,hab⟩
  · intro ha
    obtain ⟨b,hb,hab⟩ := L.rounded a ha
    exact ⟨b,fun ⟨c,hc,hcb⟩ => hc (L.lower (le_of_lt hcb) hb),hab⟩

theorem reverse_le_reverse [NoMaxOrder A] [DenselyOrdered A] {L U : OpenCut A} (incl : L ≤ U) :
    reverse U ≤ reverse L := fun _ ⟨b,hb,h⟩ => ⟨b,fun hl => hb (incl b hl),h⟩

/-- Reversal identifies the cut order with the dual of the reversed cut order. -/
def reverseIso [NoMinOrder A] [NoMaxOrder A] [DenselyOrdered A] : OpenCut A ≃o (OpenCut Aᵒᵈ)ᵒᵈ where
  toFun L := OrderDual.toDual (reverse L)
  invFun U := reverse (OrderDual.ofDual U)
  left_inv := reverse_reverse
  right_inv U := reverse_reverse (OrderDual.ofDual U)
  map_rel_iff' := by
    intro L U
    change reverse U ≤ reverse L ↔ L ≤ U
    constructor
    · intro h
      have g := reverse_le_reverse h
      rw [reverse_reverse,reverse_reverse] at g
      exact g
    · exact reverse_le_reverse

@[simp] theorem reverse_principal [NoMinOrder A] [NoMaxOrder A] [DenselyOrdered A] (a : A) :
    reverse (principal a) = principal (OrderDual.toDual a) := by
  apply ext
  intro b
  change (∃ c : A, ¬ c < a ∧ c < OrderDual.ofDual b) ↔ a < OrderDual.ofDual b
  exact ⟨fun ⟨c,hc,hcb⟩ => lt_of_le_of_lt (le_of_not_gt hc) hcb,
    fun h => ⟨a,lt_irrefl a,h⟩⟩

/-- The order-isomorphism action on points also transports their supremum. -/
theorem map_supPoints [DenselyOrdered A] [NoMinOrder A]
    [DenselyOrdered B] [NoMinOrder B] (e : A ≃o B) (T : Set A)
    (hne : ∃ t, t ∈ T) (hb : ∃ b, ∀ t ∈ T, t ≤ b)
    (hne' : ∃ t : B, e.symm t ∈ T)
    (hb' : ∃ b : B, ∀ t : B, e.symm t ∈ T → t ≤ b) :
    map e (supPoints T hne hb) = supPoints {t | e.symm t ∈ T} hne' hb' := by
  apply ext
  intro a
  change (∃ t ∈ T, e.symm a < t) ↔ ∃ t : B, e.symm t ∈ T ∧ a < t
  constructor
  · rintro ⟨t,ht,hat⟩
    exact ⟨e t,by simpa using ht,by simpa using e.strictMono hat⟩
  · rintro ⟨t,ht,hat⟩
    exact ⟨e.symm t,ht,e.symm.strictMono hat⟩

/-- The open lower cut for the infimum is equivariant as well. -/
theorem map_infPoints [DenselyOrdered A] [NoMinOrder A]
    [DenselyOrdered B] [NoMinOrder B] (e : A ≃o B) (T : Set A)
    (hne : ∃ t, t ∈ T) (hb : ∃ b, ∀ t ∈ T, b ≤ t)
    (hne' : ∃ t : B, e.symm t ∈ T)
    (hb' : ∃ b : B, ∀ t : B, e.symm t ∈ T → b ≤ t) :
    map e (infPoints T hne hb) = infPoints {t | e.symm t ∈ T} hne' hb' := by
  apply ext
  intro a
  change (∃ b, e.symm a < b ∧ ∀ t ∈ T, b ≤ t) ↔
    ∃ b : B, a < b ∧ ∀ t : B, e.symm t ∈ T → b ≤ t
  constructor
  · rintro ⟨b,hab,hb⟩
    refine ⟨e b,by simpa using e.strictMono hab,?_⟩
    intro t ht
    have h := e.monotone (hb (e.symm t) ht)
    simpa using h
  · rintro ⟨b,hab,hb⟩
    refine ⟨e.symm b,e.symm.strictMono hab,?_⟩
    intro t ht
    have h := e.symm.monotone (hb (e t) (by simpa using ht))
    simpa using h

/-- Reversal commutes with the action of an increasing bijection. -/
theorem reverse_map [NoMaxOrder A] [NoMaxOrder B]
    [DenselyOrdered A] [DenselyOrdered B] (e : A ≃o B) (L : OpenCut A) :
    reverse (map e L) = map e.dual (reverse L) := by
  apply ext
  intro b
  change (∃ t : B, e.symm t ∉ L ∧ t < OrderDual.ofDual b) ↔
    ∃ t : A, t ∉ L ∧ t < e.symm (OrderDual.ofDual b)
  constructor
  · rintro ⟨t,ht,htb⟩
    exact ⟨e.symm t,ht,e.symm.strictMono htb⟩
  · rintro ⟨t,ht,htb⟩
    exact ⟨e t,by simpa using ht,by simpa using e.strictMono htb⟩

end OpenCut

/-- A strictly increasing map whose image is order-dense in the cut order. -/
structure DenseCutEmbedding (D : Type u) (A : Type v) [LinearOrder D] [LinearOrder A] where
  toFun : D → OpenCut A
  strictMono : StrictMono toFun
  dense : ∀ L U : OpenCut A, L < U → ∃ d, L < toFun d ∧ toFun d < U

namespace DenseCutEmbedding
variable {D : Type u} {A : Type v} [LinearOrder D] [LinearOrder A]
variable (f : DenseCutEmbedding D A)

/-- Extend by taking the union of all image cuts of points in the source cut. -/
def extend (L : OpenCut D) : OpenCut A where
  carrier := {a | ∃ d ∈ L, a ∈ f.toFun d}
  nonempty := by
    obtain ⟨d,hd⟩ := L.nonempty
    obtain ⟨a,ha⟩ := (f.toFun d).nonempty
    exact ⟨a,d,hd,ha⟩
  proper := by
    obtain ⟨d,hd⟩ := L.proper
    obtain ⟨a,ha⟩ := (f.toFun d).proper
    exact ⟨a,fun ⟨e,he,h⟩ => ha (OpenCut.mem_of_le (f.strictMono.monotone (le_of_lt (OpenCut.lt_of_mem_notMem he hd))) h)⟩
  lower := by
    intro a b hab ⟨d,hd,hb⟩
    exact ⟨d,hd,(f.toFun d).lower hab hb⟩
  rounded := by
    rintro a ⟨d,hd,ha⟩
    obtain ⟨b,hb,hab⟩ := (f.toFun d).rounded a ha
    exact ⟨b,⟨d,hd,hb⟩,hab⟩

@[simp] theorem mem_extend (L : OpenCut D) (a : A) :
    a ∈ f.extend L ↔ ∃ d ∈ L, a ∈ f.toFun d := Iff.rfl

theorem extend_mono : Monotone f.extend := by
  intro L U h a ha
  obtain ⟨d,hd,ha⟩ := (f.mem_extend L a).mp ha
  exact ⟨d,h d hd,ha⟩

theorem image_lt_extend {L : OpenCut D} {d : D} (hd : d ∈ L) :
    f.toFun d < f.extend L := by
  obtain ⟨e,he,hde⟩ := L.rounded d hd
  exact lt_of_lt_of_le (f.strictMono hde) (fun a ha => ⟨e,he,ha⟩)

theorem extend_le_image {L : OpenCut D} {d : D} (hd : d ∉ L) :
    f.extend L ≤ f.toFun d := by
  rintro a ⟨e,he,ha⟩
  exact OpenCut.mem_of_le (f.strictMono.monotone (le_of_lt (OpenCut.lt_of_mem_notMem he hd))) ha

theorem image_lt_extend_iff (L : OpenCut D) (d : D) : f.toFun d < f.extend L ↔ d ∈ L := by
  constructor
  · intro h
    classical
    by_contra hn
    exact (not_le_of_gt h) (f.extend_le_image hn)
  · exact f.image_lt_extend

/-- The inverse cut consists of those points whose image is strictly below U. -/
def inverse [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A] (U : OpenCut A) : OpenCut D where
  carrier := {d | f.toFun d < U}
  nonempty := by
    obtain ⟨L,hL⟩ := exists_lt U
    obtain ⟨d,_,hd⟩ := f.dense L U hL
    exact ⟨d,hd⟩
  proper := by
    obtain ⟨V,hV⟩ := exists_gt U
    obtain ⟨d,hd,_⟩ := f.dense U V hV
    exact ⟨d,not_lt_of_ge (le_of_lt hd)⟩
  lower := fun h hd => lt_of_le_of_lt (f.strictMono.monotone h) hd
  rounded := by
    intro d hd
    obtain ⟨e,hde,he⟩ := f.dense (f.toFun d) U hd
    exact ⟨e,he,f.strictMono.lt_iff_lt.mp hde⟩

@[simp] theorem mem_inverse [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A]
    (U : OpenCut A) (d : D) : d ∈ f.inverse U ↔ f.toFun d < U := Iff.rfl

@[simp] theorem inverse_extend [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A]
    (L : OpenCut D) : f.inverse (f.extend L) = L := OpenCut.ext (f.image_lt_extend_iff L)

@[simp] theorem extend_inverse [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A]
    (U : OpenCut A) : f.extend (f.inverse U) = U := by
  apply OpenCut.ext
  intro a
  constructor
  · rintro ⟨d,hd,ha⟩
    exact OpenCut.mem_of_le (le_of_lt hd) ha
  · intro ha
    obtain ⟨d,h₁,h₂⟩ := f.dense (OpenCut.principal a) U (OpenCut.principal_lt_iff.mpr ha)
    exact ⟨d,h₂,OpenCut.principal_lt_iff.mp h₁⟩

theorem inverse_mono [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A] : Monotone f.inverse := by
  intro L U h d hd
  exact lt_of_lt_of_le hd h

/-- The dense extension is an order isomorphism, with the displayed inverse. -/
def completionIso [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A] : OpenCut D ≃o OpenCut A where
  toFun := f.extend
  invFun := f.inverse
  left_inv := f.inverse_extend
  right_inv := f.extend_inverse
  map_rel_iff' := by
    intro L U
    change f.extend L ≤ f.extend U ↔ L ≤ U
    constructor
    · intro h
      have g := f.inverse_mono h
      simpa only [inverse_extend] using g
    · intro h
      exact f.extend_mono h

@[simp] theorem extend_principal [DenselyOrdered D] [NoMinOrder D]
    [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A] (d : D) :
    f.extend (OpenCut.principal d) = f.toFun d := by
  apply OpenCut.ext
  intro a
  constructor
  · exact fun h => f.extend_le_image (OpenCut.mem_principal d d |>.not.mpr (lt_irrefl d)) a h
  · intro ha
    obtain ⟨e,h₁,h₂⟩ := f.dense (OpenCut.principal a) (f.toFun d) (OpenCut.principal_lt_iff.mpr ha)
    exact ⟨e,f.strictMono.lt_iff_lt.mp h₂,OpenCut.principal_lt_iff.mp h₁⟩

/-- An intertwining identity for point maps extends to all cuts. -/
theorem extend_equivariant (e : D ≃o D) (g : A ≃o A)
    (he : ∀ d, f.toFun (e d) = OpenCut.map g (f.toFun d)) (L : OpenCut D) :
    f.extend (OpenCut.map e L) = OpenCut.map g (f.extend L) := by
  apply OpenCut.ext
  intro a
  simp only [mem_extend,OpenCut.mem_map]
  constructor
  · rintro ⟨d,hd,ha⟩
    refine ⟨e.symm d,hd,?_⟩
    have h := he (e.symm d)
    rw [e.apply_symm_apply] at h
    rw [h] at ha
    exact ha
  · rintro ⟨d,hd,ha⟩
    refine ⟨e d,by simpa using hd,?_⟩
    rw [he]
    exact ha

theorem inverse_equivariant [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A]
    (e : D ≃o D) (g : A ≃o A)
    (he : ∀ d, f.toFun (e d) = OpenCut.map g (f.toFun d)) (U : OpenCut A) :
    f.inverse (OpenCut.map g U) = OpenCut.map e (f.inverse U) := by
  have h := f.extend_equivariant e g he (f.inverse U)
  rw [extend_inverse] at h
  rw [← h,inverse_extend]

/-- A dense point embedding is a dense cut embedding after principal cuts. -/
def ofPoints [DenselyOrdered A] [NoMinOrder A] (p : D → A)
    (hp : StrictMono p) (hd : ∀ a b, a < b → ∃ d, a < p d ∧ p d < b) :
    DenseCutEmbedding D A where
  toFun := fun d => OpenCut.principal (p d)
  strictMono := fun _ _ h => OpenCut.principal_strictMono (hp h)
  dense := by
    intro L U h
    obtain ⟨a,ha,haU⟩ := OpenCut.principal_dense h
    obtain ⟨b,hab,hbU⟩ := OpenCut.principal_dense haU
    obtain ⟨d,hd₁,hd₂⟩ := hd a b (OpenCut.principal_strictMono.lt_iff_lt.mp hab)
    exact ⟨d,lt_trans ha (OpenCut.principal_strictMono hd₁),
      lt_trans (OpenCut.principal_strictMono hd₂) hbU⟩

/-- Inverting the completion isomorphism on principal cuts gives the
    dense cut embedding in the other direction. -/
def inverseEmbedding [DenselyOrdered D] [NoMinOrder D]
    [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A] : DenseCutEmbedding A D where
  toFun a := f.inverse (OpenCut.principal a)
  strictMono := fun _ _ h => f.completionIso.symm.strictMono (OpenCut.principal_strictMono h)
  dense := by
    intro L U h
    obtain ⟨a,ha,ha'⟩ := OpenCut.principal_dense (f.completionIso.strictMono h)
    refine ⟨a,?_,?_⟩
    · have h₁ := f.completionIso.symm.strictMono ha
      change f.inverse (f.extend L) < f.inverse (OpenCut.principal a) at h₁
      simpa only [inverse_extend] using h₁
    · have h₂ := f.completionIso.symm.strictMono ha'
      change f.inverse (OpenCut.principal a) < f.inverse (f.extend U) at h₂
      simpa only [inverse_extend] using h₂

variable {B : Type w} [LinearOrder B]

/-- Dense cut embeddings compose by extending the outer map to cuts. -/
def comp [DenselyOrdered B] [NoMinOrder B] [NoMaxOrder B]
    (g : DenseCutEmbedding A B) : DenseCutEmbedding D B where
  toFun d := g.extend (f.toFun d)
  strictMono := fun _ _ h => g.completionIso.strictMono (f.strictMono h)
  dense := by
    intro L U h
    obtain ⟨d,hd₁,hd₂⟩ := f.dense (g.inverse L) (g.inverse U) (g.completionIso.symm.strictMono h)
    have h₁ := g.completionIso.strictMono hd₁
    have h₂ := g.completionIso.strictMono hd₂
    change g.extend (g.inverse L) < g.extend (f.toFun d) at h₁
    change g.extend (f.toFun d) < g.extend (g.inverse U) at h₂
    exact ⟨d,by simpa only [extend_inverse] using h₁,by simpa only [extend_inverse] using h₂⟩

/-- A decreasing dense point-to-cut map extends as an order-reversing
    isomorphism. The source dual has open lower cuts, not closed complements. -/
def antiCompletionIso [DenselyOrdered D] [NoMinOrder D] [NoMaxOrder D]
    [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A]
    (p : D → OpenCut A) (hp : StrictAnti p)
    (hd : ∀ L U : OpenCut A, L < U → ∃ d, L < p d ∧ p d < U) :
    OpenCut D ≃o (OpenCut A)ᵒᵈ :=
  OpenCut.reverseIso.trans
    (({ toFun := fun d : Dᵒᵈ => p (OrderDual.ofDual d),
        strictMono := fun _ _ h => hp h,
        dense := fun L U h => by
          obtain ⟨d,h₁,h₂⟩ := hd L U h
          exact ⟨OrderDual.toDual d,h₁,h₂⟩ } : DenseCutEmbedding Dᵒᵈ A).completionIso.dual)

@[simp] theorem antiCompletionIso_principal [DenselyOrdered D] [NoMinOrder D] [NoMaxOrder D]
    [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A]
    (p : D → OpenCut A) (hp : StrictAnti p)
    (hd : ∀ L U : OpenCut A, L < U → ∃ d, L < p d ∧ p d < U) (d : D) :
    OrderDual.ofDual (antiCompletionIso p hp hd (OpenCut.principal d)) = p d := by
  let q : DenseCutEmbedding Dᵒᵈ A := {
    toFun := fun d => p (OrderDual.ofDual d)
    strictMono := fun _ _ h => hp h
    dense := fun L U h => by
      obtain ⟨e,h₁,h₂⟩ := hd L U h
      exact ⟨OrderDual.toDual e,h₁,h₂⟩ }
  change q.extend (OpenCut.reverse (OpenCut.principal d)) = p d
  rw [OpenCut.reverse_principal,q.extend_principal]
  rfl

end DenseCutEmbedding
end NspFormalization
