import NspFormalization.GapPlacement

namespace NspFormalization
universe u v a
variable {S : Type u} {X : S → Type v} {A : Palette S X}

namespace Relabelling

def id (A : Palette S X) : Relabelling A where
  forward := fun _ x => x
  backward := fun _ x => x
  backward_forward := fun _ _ => rfl
  forward_backward := fun _ _ => rfl
  preserves := fun _ _ _ _ => rfl

def thenMove (a b : Relabelling A) : Relabelling A where
  forward := fun s x => b.forward s (a.forward s x)
  backward := fun s x => a.backward s (b.backward s x)
  backward_forward := by intro s x; rw [b.backward_forward,a.backward_forward]
  forward_backward := by intro s x; rw [a.forward_backward,b.forward_backward]
  preserves := by intro s t x y; rw [b.preserves,a.preserves]

end Relabelling

namespace OrderPlacement.LocalOrder
variable {J : S → Type v} {g : Assignment J X} {α : Type a} [LinearOrder α] [DenselyOrdered α]
variable (C : LocalOrder A g α) {ref : S}

/-- Relative placement in multiple gaps. Each step fixes every actual point
    outside the gap being moved, in addition to the original exterior.
    Thus a same-side safe menu suffices even for cross-gap fine labels. -/
theorem place_in_gaps {B I G : Type v} [Finite B] [Finite I] [Finite G] {E : S → Type v}
    (e : Assignment E X) (hE : FiniteFamily E) (L : C.FibreLink ref)
    (hn : ∀ F : S → Type v, TriangleNormal A F)
    (hh : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (htri : C.TriangleFreedom ref) (d : A.Colour ref ref) (hd : C.Forward d) (hm : C.SafeMenu d)
    (hdense : ∀ l r : α, l < r → ∃ x, C.Domain ref x ∧ l < C.value ref x ∧ C.value ref x < r)
    (typ : I → S) (w : ∀ i, X (typ i)) (group : I → B) (pos : B → α)
    (hw : ∀ i, C.Domain (typ i) (w i)) (hval : ∀ i, C.value (typ i) (w i) = pos (group i))
    (hinj : Function.Injective pos) (gap : B → G) (l r : G → α) (lo hi : B → α)
    (hpos : ∀ i, l (gap i) < pos i ∧ pos i < r (gap i))
    (hints : ∀ i, l (gap i) ≤ lo i ∧ lo i < hi i ∧ hi i ≤ r (gap i))
    (hord : ∀ i j, gap i = gap j → pos i < pos j → hi i ≤ lo j)
    (hdisj : ∀ k j, k ≠ j → r k ≤ l j ∨ r j ≤ l k)
    (hgap : ∀ k t (x : E t), C.Domain t (e t x) → C.value t (e t x) ≤ l k ∨ r k ≤ C.value t (e t x)) :
    ∃ a : Relabelling A, (∀ t j, a.forward t (e t j) = e t j) ∧
      ∀ i, C.Domain (typ i) (a.forward (typ i) (w i)) ∧
        lo (group i) < C.value (typ i) (a.forward (typ i) (w i)) ∧
        C.value (typ i) (a.forward (typ i) (w i)) < hi (group i) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let Partial (done : List G) (a : Relabelling A) :=
    (∀ t j, a.forward t (e t j) = e t j) ∧
    ∀ i, C.Domain (typ i) (a.forward (typ i) (w i)) ∧
      (gap (group i) ∈ done → lo (group i) < C.value (typ i) (a.forward (typ i) (w i)) ∧
        C.value (typ i) (a.forward (typ i) (w i)) < hi (group i)) ∧
      (gap (group i) ∉ done → C.value (typ i) (a.forward (typ i) (w i)) = pos (group i))
  have go (done : List G) (hnd : done.Nodup) : ∃ a, Partial done a := by
    induction done with
    | nil => exact ⟨Relabelling.id A,fun _ _ => rfl,fun i => ⟨hw i,by simp,fun _ => hval i⟩⟩
    | cons k ks ih =>
      obtain ⟨hk,hks⟩ := List.nodup_cons.mp hnd
      obtain ⟨a,ha⟩ := ih hks
      let cur (i : I) := a.forward (typ i) (w i)
      have curGap (i : I) : l (gap (group i)) < C.value (typ i) (cur i) ∧ C.value (typ i) (cur i) < r (gap (group i)) := by
        by_cases h : gap (group i) ∈ ks
        · exact ⟨lt_of_le_of_lt (hints (group i)).1 ((ha.2 i).2.1 h).1,
            lt_of_lt_of_le ((ha.2 i).2.1 h).2 (hints (group i)).2.2⟩
        · change l (gap (group i)) < C.value (typ i) (a.forward (typ i) (w i)) ∧ _
          rw [(ha.2 i).2.2 h]; exact hpos (group i)
      let Fixed := {i : I // gap (group i) ≠ k}
      let Moving := {i : I // gap (group i) = k}
      let Blocks := {j : B // gap j = k}
      let ftyp (i : Fixed) := typ i.val
      let f := pack ftyp (fun i => cur i.val)
      let F := FrameAnd E (Slot ftyp)
      let frame : Assignment F X := withFrame e f
      have hf : FiniteFamily F := hE.sum (slot_finite ftyp)
      have frameGap (t : S) (x : F t) (hx : C.Domain t (frame t x)) : C.value t (frame t x) ≤ l k ∨ r k ≤ C.value t (frame t x) := by
        rcases x with x | ⟨i,hi'⟩
        · exact hgap k t x hx
        · subst t
          rcases hdisj _ _ i.property with h | h
          · exact Or.inl (le_trans (le_of_lt (curGap i.val).2) h)
          · exact Or.inr (le_trans h (le_of_lt (curGap i.val).1))
      let mtyp (i : Moving) := typ i.val
      let mw (i : Moving) := cur i.val
      let mg (i : Moving) : Blocks := ⟨group i.val,i.property⟩
      obtain ⟨b,hb,hplaced⟩ := C.place_in_gap frame hf L hn hh htri d hd (hm.over C frame) hdense
        mtyp mw mg (fun j => pos j.val) (fun i => (ha.2 i.val).1)
        (fun i => (ha.2 i.val).2.2 (by rw [i.property]; exact hk))
        (fun i j h => Subtype.ext (hinj h)) (l k) (r k)
        (fun j => lo j.val) (fun j => hi j.val)
        (fun j => by simpa only [j.property] using hpos j.val)
        (fun j => by simpa only [j.property] using hints j.val)
        (fun i j h => hord i.val j.val (i.property.trans j.property.symm) h) frameGap
      refine ⟨a.thenMove b,?_,?_⟩
      · intro t j
        change b.forward t (a.forward t (e t j)) = e t j
        rw [ha.1]
        exact hb t (.inl j)
      · intro i
        change C.Domain (typ i) (b.forward (typ i) (cur i)) ∧
          (gap (group i) ∈ k :: ks → lo (group i) < C.value (typ i) (b.forward (typ i) (cur i)) ∧
            C.value (typ i) (b.forward (typ i) (cur i)) < hi (group i)) ∧
          (gap (group i) ∉ k :: ks → C.value (typ i) (b.forward (typ i) (cur i)) = pos (group i))
        by_cases h : gap (group i) = k
        · have hh' := hplaced ⟨i,h⟩
          exact ⟨hh'.1,fun _ => hh'.2,fun hn => (hn (by simp [h])).elim⟩
        · have hfix : b.forward (typ i) (cur i) = cur i := hb (typ i) (.inr (slot ftyp ⟨i,h⟩))
          rw [hfix]
          exact ⟨(ha.2 i).1,fun hd' => (ha.2 i).2.1 ((List.mem_cons.mp hd').resolve_left h),
            fun hd' => (ha.2 i).2.2 (fun hc => hd' (List.mem_cons_of_mem _ hc))⟩
  obtain ⟨a,ha⟩ := go (Finset.univ : Finset G).toList (Finset.nodup_toList _)
  exact ⟨a,ha.1,fun i => ⟨(ha.2 i).1,(ha.2 i).2.1 (by simp)⟩⟩

end OrderPlacement.LocalOrder
end NspFormalization
