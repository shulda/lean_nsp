import NspFormalization.FineTableSiggers
import NspFormalization.HierarchicalRankCoverage

namespace NspFormalization.FineTableSiggersObstruction

open BinaryExtraction BooleanTerms DirectedWalks FineTableWNUBridge
open FiniteTermTheorem TransversalRecurrence

universe u v w i
variable {S : Type u} {X : S → Type v} {A : Palette.{u,v,w} S X}
variable {s : S} {r : A.Colour s s}

private theorem reverse_colour {x y : X s} {p : A.Colour s s}
    (h : A.colour s s x y = p) : A.colour s s y x = A.converse s s p :=
  (A.colour_converse s s x y).trans (congrArg (A.converse s s) h)

/-- Encode the two realized colours on an acyclic monochromatic triangle. -/
def encode (h : Triangle A s s s r r r) : Bool → Colour A (s,s)
  | false => ⟨A.converse s s r, by
      obtain ⟨x,y,_,hxy,_,_⟩ := h
      exact ⟨(y,x),reverse_colour hxy⟩⟩
  | true => ⟨r, by
      obtain ⟨x,y,_,hxy,_,_⟩ := h
      exact ⟨(x,y),hxy⟩⟩

private theorem converse_twice (h : Triangle A s s s r r r) :
    A.converse s s (A.converse s s r) = r := by
  obtain ⟨x,y,_,hxy,_,_⟩ := h
  exact (reverse_colour (reverse_colour hxy)).symm.trans hxy

theorem encode_converse (h : Triangle A s s s r r r) (b : Bool) :
    A.converse s s (encode h b).val = (encode h (!b)).val := by
  cases b
  · exact converse_twice h
  · rfl

theorem encode_injective (h : Triangle A s s s r r r)
    (ha : ¬ Returns (fun x y : X s => A.colour s s x y = r)) :
    Function.Injective (encode h) := by
  have hne : A.converse s s r ≠ r := by
    intro he
    obtain ⟨x,y,_,hxy,_,_⟩ := h
    exact ha ⟨x,2,by decide,Directed.cons hxy (Directed.edge ((reverse_colour hxy).trans he))⟩
  intro a b hab
  cases a <;> cases b
  · rfl
  · exact (hne (congrArg Subtype.val hab)).elim
  · exact (hne (congrArg Subtype.val hab.symm)).elim
  · rfl

/-- The two-colour restriction is NAE when the three edges are read cyclically. -/
theorem cyclic_triangle_iff_nae (h : Triangle A s s s r r r)
    (ha : ¬ Returns (fun x y : X s => A.colour s s x y = r)) (a b c : Bool) :
    Triangle A s s s (encode h a).val (encode h b).val (encode h (!c)).val ↔ NAE a b c := by
  have htwo := converse_twice h
  obtain ⟨x,y,z,hxy,hyz,hxz⟩ := h
  have hyx := reverse_colour hxy
  have hzy := reverse_colour hyz
  have hzx := reverse_colour hxz
  cases a <;> cases b <;> cases c <;> simp [encode,NAE]
  · rintro ⟨a,b,c,hab,hbc,hac⟩
    exact ha ⟨a,3,by decide,Directed.cons hac
      (Directed.cons ((reverse_colour hbc).trans htwo) (Directed.edge ((reverse_colour hab).trans htwo)))⟩
  · exact ⟨z,y,x,hzy,hyx,hzx⟩
  · exact ⟨y,x,z,hyx,hxz,hyz⟩
  · exact ⟨z,x,y,hzx,hxy,hzy⟩
  · exact ⟨x,z,y,hxz,hzy,hxy⟩
  · exact ⟨y,z,x,hyz,hzx,hyx⟩
  · exact ⟨x,y,z,hxy,hyz,hxz⟩
  · rintro ⟨a,b,c,hab,hbc,hac⟩
    exact ha ⟨a,3,by decide,Directed.cons hab
      (Directed.cons hbc (Directed.edge ((reverse_colour hac).trans htwo)))⟩

/-- A conservative polymorphism of the fine table is a projection on the
    acyclic colour and its converse. -/
theorem projection_on_triangle (ht : Triangle A s s s r r r)
    (ha : ¬ Returns (fun x y : X s => A.colour s s x y = r))
    {I : Type i} [Fintype I] (g : (p : S × S) → (I → Colour A p) → Colour A p)
    (hc : ∀ p x, ∃ k, g p x = x k)
    (hp : ∀ rel (x : I → ∀ j : (table A).Position rel, Colour A ((table A).sort rel j)),
      (∀ k, (table A).holds rel (x k)) →
      (table A).holds rel (fun j => g ((table A).sort rel j) (fun k => x k j))) :
    ∃ k : I, ∀ x : I → Bool, g (s,s) (fun j => encode ht (x j)) = encode ht (x k) := by
  classical
  let f : Op I := fun x => if g (s,s) (fun j => encode ht (x j)) = encode ht true then true else false
  have hf (x : I → Bool) : encode ht (f x) = g (s,s) (fun j => encode ht (x j)) := by
    obtain ⟨k,hk⟩ := hc (s,s) (fun j => encode ht (x j))
    change encode ht (if g (s,s) (fun j => encode ht (x j)) = encode ht true then true else false) = _
    rw [hk]
    cases hx : x k
    · have hne : encode ht false ≠ encode ht true := fun he =>
        Bool.false_ne_true (encode_injective ht ha he)
      simp [hne]
    · simp
  have hi : Idempotent f := by
    intro b
    apply encode_injective ht ha
    rw [hf]
    obtain ⟨_,hk⟩ := hc (s,s) (fun _ => encode ht b)
    exact hk
  have hd : SelfDual f := by
    intro x
    let rel : Rel A := .conv s s
    let row (k : I) : (j : (table A).Position rel) → Colour A ((table A).sort rel j) :=
      Fin.cases (encode ht (x k)) (fun _ => encode ht (neg x k))
    have h := hp rel row (fun k => (encode_converse ht (x k)).symm)
    change (g (s,s) (fun k => encode ht (neg x k))).val =
      A.converse s s (g (s,s) (fun k => encode ht (x k))).val at h
    rw [← hf (neg x),← hf x,encode_converse] at h
    exact encode_injective ht ha (Subtype.ext h)
  have hn : PreservesNAE f := by
    intro x y z hz
    let rel : Rel A := .tri s s s
    let row (k : I) : (j : (table A).Position rel) → Colour A ((table A).sort rel j) :=
      Fin.cases (encode ht (x k)) (Fin.cases (encode ht (y k)) (fun _ => encode ht (neg z k)))
    have h := hp rel row (fun k => (cyclic_triangle_iff_nae ht ha _ _ _).mpr (hz k))
    change Triangle A s s s (g (s,s) (fun k => encode ht (x k))).val
      (g (s,s) (fun k => encode ht (y k))).val
      (g (s,s) (fun k => encode ht (neg z k))).val at h
    rw [← hf x,← hf y,← hf (neg z),hd z] at h
    exact (cyclic_triangle_iff_nae ht ha _ _ _).mp h
  obtain ⟨k,hk⟩ := projection_of_nae hi hn
  exact ⟨k,fun x => (hf x).symm.trans (congrArg (encode ht) (hk x))⟩

/-- A single acyclic monochromatic triangle excludes the exact Siggers
    polymorphism asserted by `FineTableSiggers.native_siggers`. -/
theorem no_siggers_of_triangle (ht : Triangle A s s s r r r)
    (ha : ¬ Returns (fun x y : X s => A.colour s s x y = r)) :
    ¬ ∃ g : (p : S × S) → (Fin 4 → Colour A p) → Colour A p,
      (∀ p, Siggers (g p)) ∧ (∀ p (x : Fin 4 → Colour A p), ∃ k, g p x = x k) ∧
      ∀ rel (x : Fin 4 → ∀ j : (table A).Position rel, Colour A ((table A).sort rel j)),
        (∀ k, (table A).holds rel (x k)) →
        (table A).holds rel (fun j => g ((table A).sort rel j) (fun k => x k j)) := by
  rintro ⟨g,hs,hc,hp⟩
  obtain ⟨k,hk⟩ := projection_on_triangle ht ha g hc hp
  have hsig (a b c : Bool) : (![a,b,c,b] : Fin 4 → Bool) k = ![b,c,a,a] k := by
    have h := (hs (s,s)).2 (encode ht a) (encode ht b) (encode ht c)
    have hmap (x y z : Bool) : (![encode ht x,encode ht y,encode ht z,encode ht y] : Fin 4 → Colour A (s,s)) =
        fun j => encode ht ((![x,y,z,y] : Fin 4 → Bool) j) := by
      funext j
      fin_cases j <;> rfl
    have hmap' : (![encode ht b,encode ht c,encode ht a,encode ht a] : Fin 4 → Colour A (s,s)) =
        fun j => encode ht ((![b,c,a,a] : Fin 4 → Bool) j) := by
      funext j
      fin_cases j <;> rfl
    rw [hmap a b c,hmap',hk,hk] at h
    exact encode_injective ht ha h
  fin_cases k
  · exact Bool.false_ne_true (hsig false true false)
  · exact Bool.false_ne_true (hsig false true false).symm
  · exact Bool.false_ne_true (hsig false false true).symm
  · exact Bool.false_ne_true (hsig false true false).symm

end NspFormalization.FineTableSiggersObstruction

namespace NspFormalization.FineTableSiggersObstruction

open Cslib.Complexity FineTableWNUBridge FiniteTermTheorem HierarchicalProjectionReadout
open RankOrdered SafeBandCharts TopSlice TransversalRecurrence

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}

/-- An ordered rank produces the monochromatic triangle on the original
    points, at an acyclic forward colour. -/
theorem selected_rank_triangle {Y : Type v} {C : Chart A Y} {q : Y}
    (hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F)
    (normal : ∀ F : S → Type v, TriangleNormal A F)
    (nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A))
    (R : SelectedRank C q) :
    ∃ r : A.Colour R.ref R.ref, Triangle A R.ref R.ref R.ref r r r ∧
      ¬ Returns (fun x y : X R.ref => A.colour R.ref R.ref x y = r) := by
  obtain ⟨D⟩ := ordered_rank normal hom nonhard R.adjacent R.anchor.val R.floor R.colour R.rank R.acyclic
  let : LinearOrder (D.M.Point ()) := D.order
  obtain ⟨x,y,hxy⟩ := (D.realized R.colour (rank_ne_id R.rank)).mp R.rank
  have hne : x ≠ y := by
    intro he
    exact rank_ne_id R.rank (hxy.symm.trans ((D.M.identity_iff () x y).mpr he))
  have hforward : ∃ r : A.Colour R.ref R.ref, D.Forward r := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨R.colour,x,y,hlt,hxy⟩
    · exact ⟨D.M.colour () () y x,y,x,hgt,rfl⟩
  obtain ⟨r,hr⟩ := hforward
  obtain ⟨a,b,c,hab,hbc,hac,_,_,_⟩ :=
    RankOrderReadout.free_triangle D.orderReads D.age D.free r r r hr hr hr
  exact ⟨r,⟨a.val,b.val,c.val,hab,hbc,hac⟩,D.acyclic r (D.forward_rank hr)⟩

/-- A selected rank at any level obstructs Siggers on the original
    fine table. In particular this applies to `allHierarchy`. -/
theorem no_siggers_of_nonempty_rank (H : Hierarchy hom normal nonhard) (hr : Nonempty H.Rank) :
    ¬ ∃ g : (p : S × S) → (Fin 4 → Colour A p) → Colour A p,
      (∀ p, Siggers (g p)) ∧ (∀ p (x : Fin 4 → Colour A p), ∃ k, g p x = x k) ∧
      ∀ rel (x : Fin 4 → ∀ j : (table A).Position rel, Colour A ((table A).sort rel j)),
        (∀ k, (table A).holds rel (x k)) →
        (table A).holds rel (fun j => g ((table A).sort rel j) (fun k => x k j)) := by
  obtain ⟨k⟩ := hr
  rcases k with k | ⟨p,k⟩
  · obtain ⟨r,ht,ha⟩ := selected_rank_triangle hom normal nonhard (H.rootRanks k)
    exact no_siggers_of_triangle ht ha
  · obtain ⟨r,ht,ha⟩ := selected_rank_triangle hom normal nonhard (H.properRanks p k)
    exact no_siggers_of_triangle ht ha

end NspFormalization.FineTableSiggersObstruction
