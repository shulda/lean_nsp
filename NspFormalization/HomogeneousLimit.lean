import NspFormalization.AgeExtensionSchedule

namespace NspFormalization.HomogeneousLimit
open AgeExtensionSchedule
universe u v w k
variable {S : Type u} {L : Language.{u,w} S}

/-- A finite partial isomorphism presented by two embeddings of one chart. -/
structure Partial (M : Model.{u,v,w} L) where
  chart : Model.{u,v,w} L
  finite : FiniteFamily chart.Point
  left : Emb chart M
  right : Emb chart M

namespace Partial
variable {M : Model.{u,v,w} L}

def graph (p : Partial M) (s : S) (x y : M.Point s) : Prop :=
  ∃ z : p.chart.Point s, p.left.map s z = x ∧ p.right.map s z = y

def Extends (p q : Partial M) : Prop :=
  ∀ s x y, p.graph s x y → q.graph s x y

theorem graph_functional (p : Partial M) {s : S} {x y z : M.Point s}
    (hy : p.graph s x y) (hz : p.graph s x z) : y = z := by
  obtain ⟨a,ha,hay⟩ := hy
  obtain ⟨b,hb,hbz⟩ := hz
  have hab := p.left.injective s (ha.trans hb.symm)
  exact hay.symm.trans (hab ▸ hbz)

theorem graph_injective (p : Partial M) {s : S} {x y z : M.Point s}
    (hx : p.graph s x z) (hy : p.graph s y z) : x = y := by
  obtain ⟨a,hax,ha⟩ := hx
  obtain ⟨b,hby,hb⟩ := hy
  have hab := p.right.injective s (ha.trans hb.symm)
  exact hax.symm.trans (hab ▸ hby)

theorem graph_preserves (p : Partial M) {s t : S} {x x' : M.Point s} {y y' : M.Point t}
    (hx : p.graph s x x') (hy : p.graph t y y') : M.colour s t x' y' = M.colour s t x y := by
  obtain ⟨a,ha,ha'⟩ := hx
  obtain ⟨b,hb,hb'⟩ := hy
  rw [← ha',← hb',p.right.preserves,← ha,← hb,p.left.preserves]

def swap (p : Partial M) : Partial M := ⟨p.chart,p.finite,p.right,p.left⟩

@[simp] theorem graph_swap (p : Partial M) (s : S) (x y : M.Point s) :
    p.swap.graph s x y ↔ p.graph s y x := by
  simp only [graph,swap]
  constructor <;> rintro ⟨a,h,k⟩ <;> exact ⟨a,k,h⟩

/-- Forth: include a prescribed point on the left, while retaining every old pair. -/
theorem exists_forth (hE : M.FiniteExtension) (rank : Sigma M.Point → Nat)
    (hr : Function.Injective rank) (p : Partial M) (s : S) (x : M.Point s) :
    ∃ q : Partial M, p.Extends q ∧ ∃ y, q.graph s x y := by
  obtain ⟨xs,hxs⟩ := p.finite
  obtain ⟨b,hb⟩ := Compactness.list_rank_bound rank (⟨s,x⟩ :: xs.map p.left.total)
  let I := Compactness.Stage rank b
  let V := M.induced I (fun _ z => z.val) (fun _ _ _ h => Subtype.ext h)
  let i : Emb V M := M.inducedEmb I (fun _ z => z.val) (fun _ _ _ h => Subtype.ext h)
  let f : Emb p.chart V := {
    map := fun t z => ⟨p.left.map t z,hb _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨t,z⟩,hxs _,rfl⟩))⟩
    injective := fun t _ _ h => p.left.injective t (congrArg Subtype.val h)
    preserves := fun t u z w => p.left.preserves t u z w }
  obtain ⟨e,he⟩ := hE p.chart V p.finite (Compactness.stage_finite hr b) ⟨i⟩ p.right f
  refine ⟨⟨V,Compactness.stage_finite hr b,i,e⟩,?_,?_⟩
  · intro t a c h
    obtain ⟨z,hz,hc⟩ := h
    refine ⟨f.map t z,hz,?_⟩
    have h' := congrArg (fun (g : Emb p.chart M) => g.map t z) he
    exact h'.symm.trans hc
  · let z : I s := ⟨x,hb _ (by simp)⟩
    exact ⟨e.map s z,z,rfl,rfl⟩

theorem exists_back (hE : M.FiniteExtension) (rank : Sigma M.Point → Nat)
    (hr : Function.Injective rank) (p : Partial M) (s : S) (y : M.Point s) :
    ∃ q : Partial M, p.Extends q ∧ ∃ x, q.graph s x y := by
  obtain ⟨q,hq,x,hx⟩ := exists_forth hE rank hr p.swap s y
  refine ⟨q.swap,?_,x,(graph_swap q s x y).mpr hx⟩
  intro t a b h
  exact (graph_swap q t a b).mpr (hq t b a ((graph_swap p t b a).mpr h))

theorem exists_both (hE : M.FiniteExtension) (rank : Sigma M.Point → Nat)
    (hr : Function.Injective rank) (p : Partial M) (s : S) (x : M.Point s) :
    ∃ q : Partial M, p.Extends q ∧ (∃ y, q.graph s x y) ∧ (∃ y, q.graph s y x) := by
  obtain ⟨p',hp',y,hy⟩ := exists_forth hE rank hr p s x
  obtain ⟨q,hq,z,hz⟩ := exists_back hE rank hr p' s x
  exact ⟨q,fun t a b h => hq t a b (hp' t a b h),⟨y,hq s x y hy⟩,z,hz⟩

structure Advance (p : Partial M) (x : Sigma M.Point) where
  next : Partial M
  extends_graph : p.Extends next
  forth : ∃ y, next.graph x.1 x.2 y
  back : ∃ y, next.graph x.1 y x.2

noncomputable def advance (hE : M.FiniteExtension) (rank : Sigma M.Point → Nat)
    (hr : Function.Injective rank) (p : Partial M) (x : Sigma M.Point) : Advance p x := by
  let h := exists_both hE rank hr p x.1 x.2
  exact ⟨Classical.choose h,(Classical.choose_spec h).1,(Classical.choose_spec h).2.1,(Classical.choose_spec h).2.2⟩

noncomputable def stage (hE : M.FiniteExtension) (rank : Sigma M.Point → Nat)
    (hr : Function.Injective rank) (e : Nat → Sigma M.Point) (p : Partial M) : Nat → Partial M
  | 0 => p
  | n+1 => (advance hE rank hr (stage hE rank hr e p n) (e n)).next

section Chain
variable (hE : M.FiniteExtension) (rank : Sigma M.Point → Nat)
    (hr : Function.Injective rank) (e : Nat → Sigma M.Point) (p : Partial M)

local notation "P" => stage hE rank hr e p

theorem stage_step (n : Nat) : (P n).Extends (P (n+1)) :=
  (advance hE rank hr (P n) (e n)).extends_graph

theorem stage_mono {n m : Nat} (h : n ≤ m) : (P n).Extends (P m) := by
  induction m, h using Nat.le_induction with
  | base => exact fun _ _ _ h => h
  | succ m hm ih => exact fun s x y h => stage_step hE rank hr e p m s x y (ih s x y h)

def unionGraph (s : S) (x y : M.Point s) : Prop := ∃ n, (P n).graph s x y

theorem union_functional {s : S} {x y z : M.Point s}
    (hy : unionGraph hE rank hr e p s x y) (hz : unionGraph hE rank hr e p s x z) : y = z := by
  obtain ⟨n,hn⟩ := hy
  obtain ⟨m,hm⟩ := hz
  exact (P (max n m)).graph_functional
    (stage_mono hE rank hr e p (Nat.le_max_left _ _) s x y hn)
    (stage_mono hE rank hr e p (Nat.le_max_right _ _) s x z hm)

theorem union_injective {s : S} {x y z : M.Point s}
    (hx : unionGraph hE rank hr e p s x z) (hy : unionGraph hE rank hr e p s y z) : x = y := by
  obtain ⟨n,hn⟩ := hx
  obtain ⟨m,hm⟩ := hy
  exact (P (max n m)).graph_injective
    (stage_mono hE rank hr e p (Nat.le_max_left _ _) s x z hn)
    (stage_mono hE rank hr e p (Nat.le_max_right _ _) s y z hm)

theorem union_preserves {s t : S} {x x' : M.Point s} {y y' : M.Point t}
    (hx : unionGraph hE rank hr e p s x x') (hy : unionGraph hE rank hr e p t y y') :
    M.colour s t x' y' = M.colour s t x y := by
  obtain ⟨n,hn⟩ := hx
  obtain ⟨m,hm⟩ := hy
  exact (P (max n m)).graph_preserves
    (stage_mono hE rank hr e p (Nat.le_max_left _ _) s x x' hn)
    (stage_mono hE rank hr e p (Nat.le_max_right _ _) t y y' hm)

theorem union_forth (he : Function.Surjective e) (s : S) (x : M.Point s) :
    ∃ y, unionGraph hE rank hr e p s x y := by
  obtain ⟨n,hn⟩ := he ⟨s,x⟩
  have h := (advance hE rank hr (P n) (e n)).forth
  change ∃ y, (P (n+1)).graph (e n).1 (e n).2 y at h
  rw [hn] at h
  obtain ⟨y,hy⟩ := h
  exact ⟨y,n+1,hy⟩

theorem union_back (he : Function.Surjective e) (s : S) (y : M.Point s) :
    ∃ x, unionGraph hE rank hr e p s x y := by
  obtain ⟨n,hn⟩ := he ⟨s,y⟩
  have h := (advance hE rank hr (P n) (e n)).back
  change ∃ x, (P (n+1)).graph (e n).1 x (e n).2 at h
  rw [hn] at h
  obtain ⟨x,hx⟩ := h
  exact ⟨x,n+1,hx⟩

noncomputable def forward (he : Function.Surjective e) (s : S) (x : M.Point s) : M.Point s :=
  Classical.choose (union_forth hE rank hr e p he s x)

theorem forward_graph (he : Function.Surjective e) (s : S) (x : M.Point s) :
    unionGraph hE rank hr e p s x (forward hE rank hr e p he s x) :=
  Classical.choose_spec (union_forth hE rank hr e p he s x)

noncomputable def iso (he : Function.Surjective e) : Iso M M where
  emb := {
    map := forward hE rank hr e p he
    injective := by
      intro s x y h
      apply union_injective hE rank hr e p (forward_graph hE rank hr e p he s x)
      rw [h]
      exact forward_graph hE rank hr e p he s y
    preserves := fun s t x y => union_preserves hE rank hr e p
      (forward_graph hE rank hr e p he s x) (forward_graph hE rank hr e p he t y) }
  onto := by
    intro s y
    obtain ⟨x,hx⟩ := union_back hE rank hr e p he s y
    exact ⟨x,union_functional hE rank hr e p (forward_graph hE rank hr e p he s x) hx⟩

theorem iso_extends (he : Function.Surjective e) (s : S) (x y : M.Point s) (h : p.graph s x y) :
    (iso hE rank hr e p he).emb.map s x = y :=
  union_functional hE rank hr e p (forward_graph hE rank hr e p he s x) ⟨0,h⟩
end Chain

/-- Countability and finite extension suffice to extend any finite partial isomorphism. -/
theorem extends_iso [Countable (Sigma M.Point)] (hE : M.FiniteExtension) (p : Partial M) :
    ∃ e : Iso M M, ∀ s x y, p.graph s x y → e.emb.map s x = y := by
  classical
  by_cases hn : Nonempty (Sigma M.Point)
  · let := hn
    obtain ⟨rank,hr⟩ := Countable.exists_injective_nat (Sigma M.Point)
    obtain ⟨e,he⟩ := exists_enumeration (Sigma M.Point)
    exact ⟨iso hE rank hr e p he,iso_extends hE rank hr e p he⟩
  · refine ⟨⟨Emb.id M,fun _ x => ⟨x,rfl⟩⟩,?_⟩
    intro s x
    exact False.elim (hn ⟨⟨s,x⟩⟩)

end Partial

/-- The extension property of the constructed limit yields exactly the
    homogeneity interface used by the rest of the library. -/
theorem extendsFiniteIsomorphisms (M : Model.{u,v,w} L) [Countable (Sigma M.Point)]
    (hE : M.FiniteExtension) (J : S → Type v) : ExtendsFiniteIsomorphisms M.palette J := by
  intro hJ f g hf hg hfg
  let U := M.induced J f hf
  let i : Emb U M := M.inducedEmb J f hf
  let j : Emb U M := ⟨g,hg,fun s t x y => (hfg s t x y).symm⟩
  let p : Partial M := ⟨U,hJ,i,j⟩
  obtain ⟨e,he⟩ := p.extends_iso hE
  exact ⟨⟨e.emb.map,e.inverse.map,e.inverse_forward,e.forward_inverse,e.emb.preserves⟩,
    fun s x => he s (f s x) (g s x) ⟨x,rfl,rfl⟩⟩

theorem exists_homogeneous_limit {K : Type k} (A : Age.{u,v,w,k} L K) [Countable K]
    (hher : A.Hereditary) :
    ∃ M : Model.{u,v,w} L, Countable (Sigma M.Point) ∧ M.FiniteExtension ∧
      (∀ J : S → Type v, ExtendsFiniteIsomorphisms M.palette J) ∧
      ∀ B : Model.{u,v,w} L, FiniteFamily B.Point →
        (Nonempty (Emb B M) ↔ ∃ a, Nonempty (Iso B (A.model a))) := by
  obtain ⟨M,hc,hE,ha⟩ := A.exists_limit hher
  let := hc
  exact ⟨M,hc,hE,extendsFiniteIsomorphisms M hE,ha⟩

end NspFormalization.HomogeneousLimit
