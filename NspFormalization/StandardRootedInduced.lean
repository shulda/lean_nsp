import NspFormalization.RootedInduced
import NspFormalization.StandardTopSlice

namespace NspFormalization.StandardRootedInduced
open RootedSquares RootedInduced
open Cslib.Logic.PL Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {J : S → Type v} (g : Assignment J X) {s : S} (o : X s)
variable {k : Nat} (e : Sigma J ≃ Fin k)

abbrev InC := Constraint (StandardNetwork.Rel (palette (A := A) g o)) Nat
abbrev OutC := Constraint (StandardNetwork.Rel A) Nat

def pin (i : Fin k) : Sigma X := ⟨(e.symm i).1,g (e.symm i).1 (e.symm i).2⟩

private noncomputable def singletonRel (a b : Sigma X) : StandardNetwork.Rel A := by
  classical
  exact .inr ⟨a.1,b.1,fun c => decide (c = A.colour a.1 b.1 a.2 b.2)⟩

noncomputable def frameEdge (i j : Fin k) : OutC (A := A) :=
  ⟨singletonRel (pin g e i) (pin g e j),[i.val,j.val]⟩

noncomputable def frame : List (OutC (A := A)) :=
  (List.finRange k).flatMap fun i => (List.finRange k).map (frameEdge (A := A) g e i)

noncomputable def spoke (i : Fin k) (n : Nat) : OutC (A := A) :=
  ⟨singletonRel (pin g e i) ⟨s,o⟩,[i.val,n+k]⟩

noncomputable def slots : List (StandardNetwork.Rel A × Nat) :=
  (List.finRange k).map fun i => (singletonRel (pin g e i) ⟨s,o⟩,i.val)

noncomputable def spokes (n : Nat) : List (OutC (A := A)) :=
  (slots (A := A) g o e).map fun p => ⟨p.1,[p.2,n+k]⟩

theorem spokes_eq (n : Nat) : spokes (A := A) g o e n = (List.finRange k).map (fun i => spoke (A := A) g o e i n) := by
  unfold spokes slots spoke
  rw [List.map_map]
  rfl

def shift (c : InC (A := A) g o) : OutC (A := A) :=
  ⟨StandardSortFactors.pullRel (B := palette (A := A) g o) s id c.rel,c.scope.map (·+k)⟩

noncomputable def extras (c : InC (A := A) g o) : List (OutC (A := A)) := c.scope.flatMap (spokes (A := A) g o e)

/-- The constant complete real frame and every original variable's exact
    spokes are imposed. Old names are shifted past the fixed frame. -/
noncomputable def compile (F : CSP (StandardNetwork.Rel (palette (A := A) g o)) Nat) : CSP (StandardNetwork.Rel A) Nat :=
  frame (A := A) g e ++ F.map (shift (A := A) (k := k) g o) ++ F.flatMap (extras (A := A) g o e)

private theorem frame_mem (F : CSP (StandardNetwork.Rel (palette (A := A) g o)) Nat) (i j : Fin k) :
    frameEdge (A := A) g e i j ∈ compile (A := A) g o e F := by
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨i,by simp,List.mem_map_of_mem (by simp)⟩

private theorem shift_mem (F : CSP (StandardNetwork.Rel (palette (A := A) g o)) Nat) (c : InC (A := A) g o) (hc : c ∈ F) :
    shift (A := A) (k := k) g o c ∈ compile (A := A) g o e F :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hc))

private theorem spoke_mem (F : CSP (StandardNetwork.Rel (palette (A := A) g o)) Nat) (c : InC (A := A) g o) (hc : c ∈ F)
    (i : Fin k) (n : Nat) (hn : n ∈ c.scope) : spoke (A := A) g o e i n ∈ compile (A := A) g o e F := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨c,hc,List.mem_flatMap.mpr ⟨n,hn,?_⟩⟩
  rw [spokes_eq]
  exact List.mem_map_of_mem (by simp)

theorem wellFormed (F : CSP (StandardNetwork.Rel (palette (A := A) g o)) Nat) :
    (compile (A := A) g o e F).WellFormed (StandardNetwork.arity A) ↔ F.WellFormed (StandardNetwork.arity (palette (A := A) g o)) := by
  constructor
  · intro h c hc
    have he := h _ (shift_mem (A := A) g o e F c hc)
    change (c.scope.map (·+k)).length = StandardNetwork.arity A (StandardSortFactors.pullRel s id c.rel) at he
    rw [List.length_map,StandardSortFactors.pullRel_arity] at he
    exact he
  · intro h c hc
    rcases List.mem_append.mp hc with hc|hc
    · rcases List.mem_append.mp hc with hc|hc
      · obtain ⟨i,_,hj⟩ := List.mem_flatMap.mp hc
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hj
        rfl
      · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
        change (d.scope.map (·+k)).length = StandardNetwork.arity A (StandardSortFactors.pullRel s id d.rel)
        rw [List.length_map,StandardSortFactors.pullRel_arity]
        exact h d hd
    · obtain ⟨d,_,hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨n,_,hc⟩ := List.mem_flatMap.mp hc
      rw [spokes_eq] at hc
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
      rfl

section Semantics
variable [DecidableEq S]

def embed (x : Sigma (fun _ : Unit => Root (A := A) g o)) : Sigma X := ⟨s,x.2.val⟩

private theorem embed_sem (r : StandardNetwork.Rel (palette (A := A) g o)) (xs : List (Sigma (fun _ : Unit => Root (A := A) g o))) :
    StandardNetwork.sem A (StandardSortFactors.pullRel s id r) (xs.map (embed (A := A) g o)) =
      StandardNetwork.sem (palette (A := A) g o) r xs := by
  rcases r with t|⟨t,u,L⟩
  · cases t
    rcases xs with _|⟨⟨a,x⟩,_|⟨y,ys⟩⟩ <;> simp [StandardSortFactors.pullRel,StandardNetwork.sem,embed]
  · cases t; cases u
    rcases xs with _|⟨x,_|⟨y,_|⟨z,zs⟩⟩⟩ <;> simp [StandardSortFactors.pullRel,StandardNetwork.sem,embed]

private theorem tag_of_sem (r : StandardNetwork.Rel (palette (A := A) g o)) (xs : List (Sigma X))
    (h : StandardNetwork.sem A (StandardSortFactors.pullRel s id r) xs = true) : ∀ x ∈ xs, x.1 = s := by
  rcases r with t|⟨t,u,L⟩
  · cases t
    rcases xs with _|⟨x,_|⟨y,ys⟩⟩
    · simp [StandardSortFactors.pullRel,StandardNetwork.sem] at h
    · have ht := (StandardNetwork.guard_iff A s x).mp h
      intro z hz; rw [List.mem_singleton.mp hz]; exact ht
    · simp [StandardSortFactors.pullRel,StandardNetwork.sem] at h
  · cases t; cases u
    rcases xs with _|⟨x,_|⟨y,_|⟨z,zs⟩⟩⟩
    · simp [StandardSortFactors.pullRel,StandardNetwork.sem] at h
    · simp [StandardSortFactors.pullRel,StandardNetwork.sem] at h
    · obtain ⟨a,b,rfl,rfl,_⟩ := (StandardNetwork.edge_iff A s s L x y).mp h
      intro z hz; simp at hz; rcases hz with rfl|rfl <;> rfl
    · simp [StandardSortFactors.pullRel,StandardNetwork.sem] at h

private theorem singleton_self (a b : Sigma X) : StandardNetwork.sem A (singletonRel a b) [a,b] = true := by
  classical
  rcases a with ⟨a,x⟩; rcases b with ⟨b,y⟩
  simp [singletonRel,StandardNetwork.sem]

private theorem singleton_read {a b : Sigma X} {x : X a.1} {y : X b.1}
    (h : StandardNetwork.sem A (singletonRel a b) [⟨a.1,x⟩,⟨b.1,y⟩] = true) :
    A.colour a.1 b.1 x y = A.colour a.1 b.1 a.2 b.2 := by
  classical
  rcases a with ⟨a,a'⟩; rcases b with ⟨b,b'⟩
  simpa [singletonRel,StandardNetwork.sem] using h

private theorem singleton_tag (a b x y : Sigma X)
    (h : StandardNetwork.sem A (singletonRel a b) [x,y] = true) : x.1 = a.1 ∧ y.1 = b.1 := by
  classical
  obtain ⟨c,d,rfl,rfl,_⟩ := (StandardNetwork.edge_iff A a.1 b.1 _ x y).mp h
  exact ⟨rfl,rfl⟩

omit [DecidableEq S] in
private theorem pin_read (t : S) (j : J t) : pin g e (e ⟨t,j⟩) = ⟨t,g t j⟩ := by
  unfold pin
  rw [e.symm_apply_apply]

private theorem spoke_eval (i : Fin k) (x : Root (A := A) g o) :
    StandardNetwork.sem A (singletonRel (pin g e i) ⟨s,o⟩) [pin g e i,⟨s,x.val⟩] = true := by
  classical
  have he := x.property (e.symm i).1 (e.symm i).2
  simp [singletonRel,StandardNetwork.sem,pin,he]

/-- Exact reduction for all native inputs. The frame is aligned as one
    complete real diagram; every occurring variable is in the prescribed type. -/
theorem correct (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (F : CSP (StandardNetwork.Rel (palette (A := A) g o)) Nat) :
    F ∈ StandardNetwork.problem (palette (A := A) g o) ↔ compile (A := A) g o e F ∈ StandardNetwork.problem A := by
  classical
  rw [StandardNetwork.problem,StandardNetwork.problem,ExactCSPSAT.mem_iff,ExactCSPSAT.mem_iff,wellFormed]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨f,hf⟩
    let m (n : Nat) : Sigma X := if h : n < k then pin g e ⟨n,h⟩ else embed (A := A) g o (f (n-k))
    have hp (i : Fin k) : m i.val = pin g e i := by simp [m,i.isLt]
    have hv (n : Nat) : m (n+k) = embed (A := A) g o (f n) := by simp [m]
    refine ⟨m,(StandardNetwork.eval_iff A _ _).mpr ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hc|hc
    · rcases List.mem_append.mp hc with hc|hc
      · obtain ⟨i,_,hc⟩ := List.mem_flatMap.mp hc
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
        change StandardNetwork.sem A (singletonRel (pin g e i) (pin g e j)) [m i.val,m j.val] = true
        rw [hp,hp]
        exact singleton_self _ _
      · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
        change StandardNetwork.sem A (StandardSortFactors.pullRel s id d.rel) ((d.scope.map (·+k)).map m) = true
        simp only [List.map_map,Function.comp_def,hv]
        have he := embed_sem (A := A) g o d.rel (d.scope.map f)
        simp only [List.map_map,Function.comp_def] at he
        exact he.trans ((StandardNetwork.eval_iff _ _ f).mp hf d hd)
    · obtain ⟨d,_,hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨n,_,hc⟩ := List.mem_flatMap.mp hc
      rw [spokes_eq] at hc
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
      change StandardNetwork.sem A (singletonRel (pin g e i) ⟨s,o⟩) [m i.val,m (n+k)] = true
      rw [hp,hv]
      exact spoke_eval (A := A) g o e i (f n).2
  · rintro ⟨f,hf⟩
    have hs := (StandardNetwork.eval_iff A _ f).mp hf
    have htag (t : S) (j : J t) : (f (e ⟨t,j⟩).val).1 = t := by
      have he := hs _ (frame_mem (A := A) g o e F (e ⟨t,j⟩) (e ⟨t,j⟩))
      have ht := (singleton_tag (pin g e _) (pin g e _) _ _ he).1
      rw [pin_read] at ht
      exact ht
    let b : Assignment J X := fun t j => htag t j ▸ (f (e ⟨t,j⟩).val).2
    have hb (t : S) (j : J t) : f (e ⟨t,j⟩).val = ⟨t,b t j⟩ :=
      StandardNetwork.tag_cast _ t (htag t j)
    have hc (t u : S) (i : J t) (j : J u) : A.colour t u (b t i) (b u j) = A.colour t u (g t i) (g u j) := by
      have he := hs _ (frame_mem (A := A) g o e F (e ⟨t,i⟩) (e ⟨u,j⟩))
      change StandardNetwork.sem A (singletonRel (pin g e (e ⟨t,i⟩)) (pin g e (e ⟨u,j⟩)))
        [f (e ⟨t,i⟩).val,f (e ⟨u,j⟩).val] = true at he
      rw [hb,hb,pin_read,pin_read] at he
      exact singleton_read (a := ⟨t,g t i⟩) (b := ⟨u,g u j⟩) he
    let : Finite (Sigma J) := Finite.of_injective e e.injective
    obtain ⟨a,ha⟩ := relocates_of_homogeneous (J := J) hh FiniteFamily.of_finite b g hc
    let m : Nat → Sigma X := fun n => StandardTopSlice.act a (f n)
    have hm (t : S) (j : J t) : m (e ⟨t,j⟩).val = ⟨t,g t j⟩ := by
      change StandardTopSlice.act a (f (e ⟨t,j⟩).val) = _
      rw [hb]
      exact congrArg (Sigma.mk t) (ha t j)
    have hsat (c : OutC (A := A)) (hc : c ∈ compile (A := A) g o e F) : StandardNetwork.sem A c.rel (c.scope.map m) = true := by
      change StandardNetwork.sem A c.rel (c.scope.map (StandardTopSlice.act a ∘ f)) = true
      rw [← List.map_map,StandardTopSlice.act_sem]
      exact hs c hc
    have hav (c : InC (A := A) g o) (hc : c ∈ F) (n : Nat) (hn : n ∈ c.scope) :
        ∃ x : Root (A := A) g o, m (n+k) = ⟨s,x.val⟩ := by
      have h := hsat _ (shift_mem (A := A) g o e F c hc)
      have ht := tag_of_sem (A := A) g o c.rel _ h (m (n+k))
        (List.mem_map.mpr ⟨n+k,List.mem_map_of_mem hn,rfl⟩)
      let x : X s := ht ▸ (m (n+k)).2
      have hx : m (n+k) = ⟨s,x⟩ := StandardNetwork.tag_cast _ s ht
      refine ⟨⟨x,?_⟩,hx⟩
      intro t j
      have he := hsat _ (spoke_mem (A := A) g o e F c hc (e ⟨t,j⟩) n hn)
      change StandardNetwork.sem A (singletonRel (pin g e (e ⟨t,j⟩)) ⟨s,o⟩)
        [m (e ⟨t,j⟩).val,m (n+k)] = true at he
      rw [hm,hx,pin_read] at he
      exact singleton_read (a := ⟨t,g t j⟩) (b := ⟨s,o⟩) he
    let q (n : Nat) : Root (A := A) g o := if h : ∃ x : Root (A := A) g o, m (n+k) = ⟨s,x.val⟩ then
      Classical.choose h else point (A := A) g o
    let z (n : Nat) : Sigma (fun _ : Unit => Root (A := A) g o) := ⟨(),q n⟩
    have hz (c : InC (A := A) g o) (hc : c ∈ F) (n : Nat) (hn : n ∈ c.scope) : embed (A := A) g o (z n) = m (n+k) := by
      have h := hav c hc n hn
      change (⟨s,(q n).val⟩ : Sigma X) = m (n+k)
      have hq : q n = Classical.choose h := by
        unfold q
        split
        · rfl
        · contradiction
      rw [hq]
      exact (Classical.choose_spec h).symm
    refine ⟨z,(StandardNetwork.eval_iff _ _ _).mpr ?_⟩
    intro c hc
    have hcopy := hsat _ (shift_mem (A := A) g o e F c hc)
    change StandardNetwork.sem A (StandardSortFactors.pullRel s id c.rel) ((c.scope.map (·+k)).map m) = true at hcopy
    have he := embed_sem (A := A) g o c.rel (c.scope.map z)
    have hm : (c.scope.map z).map (embed (A := A) g o) = (c.scope.map (·+k)).map m := by
      simp only [List.map_map,Function.comp_def]
      exact List.map_congr_left (fun n hn => hz c hc n hn)
    exact he.symm.trans ((congrArg (StandardNetwork.sem A (StandardSortFactors.pullRel s id c.rel)) hm).trans hcopy)

end Semantics

section Time
variable [Finite S] [∀ t u, Finite (A.Colour t u)]

private noncomputable def encInC := encConstraint (StandardNetwork.encRel (palette (A := A) g o)) encNat
private noncomputable def encOutC := encConstraint (StandardNetwork.encRel A) encNat
private noncomputable def encSlot := encProd (StandardNetwork.encRel A) encNat

private theorem add_time (k : Nat) : ComputableInPolyTime (fun n : Nat => n+k) encNat encNat := by fun_prop

private theorem shift_time : ComputableInPolyTime (shift (A := A) (k := k) g o) (encInC (A := A) g o) (encOutC (A := A)) := by
  unfold shift
  apply encConstraint_mk_polyTime
  · exact (of_finite (StandardSortFactors.pullRel (B := palette (A := A) g o) s id)).comp (encConstraint_rel_polyTime id')
  · exact (map (add_time k)).comp (encConstraint_scope_polyTime id')

private theorem spokes_time : ComputableInPolyTime (spokes (A := A) g o e) encNat (encList (encOutC (A := A))) := by
  unfold spokes
  apply mapWithInput (const (slots (A := A) g o e))
  change ComputableInPolyTime
    (fun p : Nat × (StandardNetwork.Rel A × Nat) => (⟨p.2.1,[p.2.2,p.1+k]⟩ : OutC (A := A)))
    (encProd encNat (encSlot (A := A))) (encOutC (A := A))
  have h₁ := fst encNat (encSlot (A := A))
  have h₂ := snd encNat (encSlot (A := A))
  apply encConstraint_mk_polyTime h₂.fst'
  exact (cons encNat).comp (h₂.snd'.prod ((cons encNat).comp (((add_time k).comp h₁).prod (const []))))

private theorem flatMap_time {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {f : α → List β} (hf : ComputableInPolyTime f ea (encList eb)) :
    ComputableInPolyTime (List.flatMap f) (encList ea) (encList eb) := by
  simpa only [Function.comp_def,List.flatten_eq_flatMap,List.flatMap_map,id_eq] using (flatten eb).comp (map hf)

private theorem extras_time : ComputableInPolyTime (extras (A := A) g o e) (encInC (A := A) g o) (encList (encOutC (A := A))) :=
  (flatMap_time (spokes_time (A := A) g o e)).comp (encConstraint_scope_polyTime id')

theorem compile_time : ComputableInPolyTime (compile (A := A) g o e)
    (StandardNetwork.encoding (palette (A := A) g o)) (StandardNetwork.encoding A) := by
  unfold compile
  exact listAppend' (listAppend' (const (frame (A := A) g e)) (map (shift_time (A := A) (k := k) g o))) (flatMap_time (extras_time (A := A) g o e))

variable [DecidableEq S]

theorem reducible (hJ : FiniteFamily J) (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I) :
    PolyTimeReducible (StandardNetwork.encoding (palette (A := A) g o)) (StandardNetwork.encoding A)
      (StandardNetwork.problem (palette (A := A) g o)) (StandardNetwork.problem A) := by
  classical
  let : Finite (Sigma J) := hJ.to_finite
  let : Fintype (Sigma J) := Fintype.ofFinite _
  let e := Fintype.equivFin (Sigma J)
  exact ⟨compile (A := A) g o e,compile_time (A := A) g o e,correct (A := A) g o e hh⟩

theorem nonhard (hJ : FiniteFamily J) (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms A I)
    (h : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)) :
    ¬ NPHard (StandardNetwork.encoding (palette (A := A) g o)) (StandardNetwork.problem (palette (A := A) g o)) :=
  fun hr => h (hr.trans (reducible (A := A) g o hJ hh))

end Time
end NspFormalization.StandardRootedInduced
