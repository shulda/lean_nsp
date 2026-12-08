import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin

namespace NspFormalization.MinorityProjectionClassification
noncomputable section

universe u
variable {I : Type u}

abbrev Letter := Fin 3
abbrev Row (R : Set (I → Letter)) := {r // r ∈ R}

/-- The ternary output on coordinates with a repeated letter is forced.
    At a single chosen coordinate with distinct letters it can be prescribed. -/
structure Flexible (R : Set (I → Letter)) : Prop where
  inhabited : Nonempty (Row R)
  surj : ∀ i c, ∃ r : Row R, r.val i = c
  combine : ∀ (r s t : Row R) (i : I) (c : Letter), ∃ z : Row R,
    (∀ j, (r.val j = s.val j → z.val j = t.val j) ∧
      (r.val j = t.val j → z.val j = s.val j) ∧
      (s.val j = t.val j → z.val j = r.val j)) ∧
    (r.val i ≠ s.val i → r.val i ≠ t.val i → s.val i ≠ t.val i → z.val i = c)

variable {R : Set (I → Letter)}

def Agree (K : Finset I) (r s : Row R) : Prop :=
  ∀ j ∈ K, r.val j = s.val j

def Full (R : Set (I → Letter)) (K : Finset I) : Prop :=
  ∀ v : I → Letter, ∃ r : Row R, ∀ j ∈ K, r.val j = v j

def PairFull (R : Set (I → Letter)) (i j : I) : Prop :=
  ∀ a b : Letter, ∃ r : Row R, r.val i = a ∧ r.val j = b

def Pairwise (R : Set (I → Letter)) (K : Finset I) (v : I → Letter) : Prop :=
  ∀ i ∈ K, ∀ j ∈ K, ∃ r : Row R, r.val i = v i ∧ r.val j = v j

theorem transfer_pair (h : Flexible R) {K : Finset I} {r s : Row R} {i : I}
    (hK : Agree K r s) (hne : r.val i ≠ s.val i) (t : Row R) :
    ∃ z : Row R, Agree K z t ∧ z.val i = r.val i := by
  by_cases ht : t.val i = r.val i
  · exact ⟨t, fun _ _ => rfl, ht⟩
  obtain ⟨z, hz, hi⟩ := h.combine r s t i (r.val i)
  refine ⟨z, fun j hj => (hz j).1 (hK j hj), ?_⟩
  by_cases hs : s.val i = t.val i
  · exact (hz i).2.2 hs
  · exact hi hne (Ne.symm ht) hs

theorem free_of_double (h : Flexible R) {K : Finset I} {r s : Row R} {i : I}
    (hK : Agree K r s) (hne : r.val i ≠ s.val i) (t : Row R) (c : Letter) :
    ∃ z : Row R, Agree K z t ∧ z.val i = c := by
  by_cases hc : c = r.val i
  · subst c; exact transfer_pair h hK hne t
  obtain ⟨u, hu⟩ := h.surj i c
  obtain ⟨v, hv, hvi⟩ := transfer_pair h hK hne u
  have huv : u.val i ≠ v.val i := by rw [hu, hvi]; exact hc
  obtain ⟨z, hz, hzi⟩ := transfer_pair h (fun j hj => (hv j hj).symm) huv t
  exact ⟨z, hz, hzi.trans hu⟩

variable [DecidableEq I]

theorem full_of_free (h : Flexible R) {K : Finset I} {i : I}
    (hrest : Full R (K.erase i)) {r s : Row R}
    (hK : Agree (K.erase i) r s) (hne : r.val i ≠ s.val i) : Full R K := by
  intro v
  obtain ⟨t, ht⟩ := hrest v
  obtain ⟨z, hz, hi⟩ := free_of_double h hK hne t (v i)
  refine ⟨z, fun j hj => ?_⟩
  by_cases he : j = i
  · subst j; exact hi
  · have hm : j ∈ K.erase i := Finset.mem_erase.mpr ⟨he,hj⟩
    exact (hz j hm).trans (ht j hm)

theorem determined (h : Flexible R) {K : Finset I} {i : I}
    (hrest : Full R (K.erase i)) (hnot : ¬ Full R K) {r s : Row R}
    (hK : Agree (K.erase i) r s) : r.val i = s.val i := by
  by_contra hn
  exact hnot (full_of_free h hrest hK hn)

omit [DecidableEq I] in
theorem pairFull_symm {i j : I} (h : PairFull R i j) : PairFull R j i := by
  intro a b
  obtain ⟨r, hr, hs⟩ := h b a
  exact ⟨r,hs,hr⟩

omit [DecidableEq I] in
theorem binary_functional (h : Flexible R) {i j : I} (hn : ¬ PairFull R i j)
    {r s : Row R} (hrs : r.val i = s.val i) : r.val j = s.val j := by
  by_contra hd
  have hk : Agree {i} r s := by
    intro k hk
    have he := Finset.mem_singleton.mp hk
    subst k; exact hrs
  apply hn
  intro a b
  obtain ⟨t,ht⟩ := h.surj i a
  obtain ⟨z,hz,hb⟩ := free_of_double h hk hd t b
  exact ⟨z,(hz i (Finset.mem_singleton_self i)).trans ht,hb⟩

omit [DecidableEq I] in
theorem binary_bijection (h : Flexible R) {i j : I} (hn : ¬ PairFull R i j) :
    ∃ e : Letter ≃ Letter, ∀ r : Row R, r.val j = e (r.val i) := by
  classical
  let r : Letter → Row R := fun a => Classical.choose (h.surj i a)
  have hr (a : Letter) : (r a).val i = a := Classical.choose_spec (h.surj i a)
  let f : Letter → Letter := fun a => (r a).val j
  have hf (s : Row R) : s.val j = f (s.val i) :=
    binary_functional h hn (hr (s.val i)).symm
  have hns : ¬ PairFull R j i := fun hp => hn (pairFull_symm hp)
  have hinj : Function.Injective f := by
    intro a b hab
    exact (hr a).symm.trans ((binary_functional h hns (r := r a) (s := r b) hab).trans (hr b))
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨s,hs⟩ := h.surj j b
    exact ⟨s.val i,(hf s).symm.trans hs⟩
  exact ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩,hf⟩


theorem fill_two {K : Finset I} {i j k : I} (h : Full R (K.erase k))
    (hi : i ∈ K) (hj : j ∈ K) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b : Letter) : ∃ r : Row R, r.val i = a ∧ r.val j = b ∧
      ∀ l ∈ K, l ≠ i → l ≠ j → l ≠ k → r.val l = 0 := by
  let v : I → Letter := fun l => if l = i then a else if l = j then b else 0
  obtain ⟨r,hr⟩ := h v
  refine ⟨r, ?_, ?_, ?_⟩
  · simpa [v] using hr i (Finset.mem_erase.mpr ⟨hik,hi⟩)
  · simpa [v,Ne.symm hij] using hr j (Finset.mem_erase.mpr ⟨hjk,hj⟩)
  · intro l hl hli hlj hlk
    simpa [v,hli,hlj] using hr l (Finset.mem_erase.mpr ⟨hlk,hl⟩)

omit [DecidableEq I] in
theorem third : ∀ a b : Letter, ∃ c : Letter, c ≠ a ∧ c ≠ b := by decide

/-- A nonfull projection with full deletions cannot contain three distinct
    coordinates. The three corners use only actual rows of the space. -/
theorem full_of_full_deletions (h : Flexible R) {K : Finset I} {i j k : I}
    (hi : i ∈ K) (hj : j ∈ K) (hk : k ∈ K)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hd : ∀ l ∈ K, Full R (K.erase l)) : Full R K := by
  by_contra hn
  have det {l : I} (hl : l ∈ K) {r s : Row R} (ha : Agree (K.erase l) r s) :
      r.val l = s.val l := determined h (hd l hl) hn ha
  obtain ⟨r,hri,hrj,hrB⟩ := fill_two (hd k hk) hi hj hij hik hjk 0 0
  obtain ⟨s,hsi,hsj,hsB⟩ := fill_two (hd k hk) hi hj hij hik hjk 0 1
  have hrs : r.val k ≠ s.val k := by
    intro he
    have hj' : r.val j = s.val j := det hj (by
      intro l hl
      obtain ⟨hlj,hlK⟩ := Finset.mem_erase.mp hl
      by_cases hli : l = i
      · subst l; exact hri.trans hsi.symm
      by_cases hlk : l = k
      · subst l; exact he
      exact (hrB l hlK hli hlj hlk).trans (hsB l hlK hli hlj hlk).symm)
    rw [hrj,hsj] at hj'
    exact (by decide : (0 : Letter) ≠ 1) hj'
  obtain ⟨c,hcr,hcs⟩ := third (r.val k) (s.val k)
  obtain ⟨t,htj,htk,htB⟩ := fill_two (hd i hi) hj hk hjk (Ne.symm hij) (Ne.symm hik) 0 c
  have hrt : r.val k ≠ t.val k := by rw [htk]; exact Ne.symm hcr
  have hst : s.val k ≠ t.val k := by rw [htk]; exact Ne.symm hcs
  obtain ⟨z,hz,hzk⟩ := h.combine r s t k (r.val k)
  obtain ⟨z',hz',hz'k⟩ := h.combine r s t k (s.val k)
  have hzz : z.val k = z'.val k := det hk (by
    intro l hl
    obtain ⟨hlk,hlK⟩ := Finset.mem_erase.mp hl
    by_cases hli : l = i
    · subst l
      exact ((hz i).1 (hri.trans hsi.symm)).trans ((hz' i).1 (hri.trans hsi.symm)).symm
    by_cases hlj : l = j
    · subst l
      exact ((hz j).2.1 (hrj.trans htj.symm)).trans ((hz' j).2.1 (hrj.trans htj.symm)).symm
    have he := (hrB l hlK hli hlj hlk).trans (hsB l hlK hli hlj hlk).symm
    exact ((hz l).1 he).trans ((hz' l).1 he).symm)
  exact hrs ((hzk hrs hrt hst).symm.trans (hzz.trans (hz'k hrs hrt hst)))

/-- Finite assignments compatible with every pairwise projection already
    extend to a row. A nonfull binary projection allows deletion of one
    coordinate; otherwise the full-deletion lemma applies. -/
theorem pairwise_realized (h : Flexible R) (K : Finset I) (v : I → Letter)
    (hv : Pairwise R K v) : ∃ r : Row R, ∀ j ∈ K, r.val j = v j := by
  classical
  induction K using Finset.strongInductionOn generalizing v with
  | _ K ih =>
    by_cases htie : ∃ i ∈ K, ∃ j ∈ K, i ≠ j ∧ ¬ PairFull R i j
    · obtain ⟨i,hi,j,hj,hij,hn⟩ := htie
      have sub := Finset.erase_subset j K
      obtain ⟨r,hr⟩ := ih (K.erase j) (Finset.erase_ssubset hj) v
        (fun a ha b hb => hv a (sub ha) b (sub hb))
      obtain ⟨s,hsi,hsj⟩ := hv i hi j hj
      have he : r.val i = s.val i := (hr i (Finset.mem_erase.mpr ⟨hij,hi⟩)).trans hsi.symm
      refine ⟨r,fun l hl => ?_⟩
      by_cases hl' : l = j
      · subst l; exact (binary_functional h hn he).trans hsj
      · exact hr l (Finset.mem_erase.mpr ⟨hl',hl⟩)
    have hp (i : I) (hi : i ∈ K) (j : I) (hj : j ∈ K) (hne : i ≠ j) : PairFull R i j :=
      Classical.byContradiction (fun hn => htie ⟨i,hi,j,hj,hne,hn⟩)
    by_cases h3 : ∃ i ∈ K, ∃ j ∈ K, ∃ k ∈ K, i ≠ j ∧ i ≠ k ∧ j ≠ k
    · obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := h3
      have hd (l : I) (hl : l ∈ K) : Full R (K.erase l) := by
        intro w
        apply ih (K.erase l) (Finset.erase_ssubset hl) w
        intro a ha b hb
        by_cases hab : a = b
        · subst b; obtain ⟨r,hr⟩ := h.surj a (w a); exact ⟨r,hr,hr⟩
        · exact hp a (Finset.erase_subset l K ha) b (Finset.erase_subset l K hb) hab (w a) (w b)
      exact full_of_full_deletions h hi hj hk hij hik hjk hd v
    by_cases h1 : ∃ i, i ∈ K
    · obtain ⟨i,hi⟩ := h1
      by_cases h2 : ∃ j ∈ K, j ≠ i
      · obtain ⟨j,hj,hji⟩ := h2
        obtain ⟨r,hri,hrj⟩ := hv i hi j hj
        refine ⟨r,fun l hl => ?_⟩
        by_cases hli : l = i
        · subst l; exact hri
        by_cases hlj : l = j
        · subst l; exact hrj
        exact False.elim (h3 ⟨i,hi,j,hj,l,hl,Ne.symm hji,Ne.symm hli,Ne.symm hlj⟩)
      · obtain ⟨r,hri⟩ := h.surj i (v i)
        refine ⟨r,fun l hl => ?_⟩
        have he : l = i := Classical.byContradiction (fun hn => h2 ⟨l,hl,hn⟩)
        subst l; exact hri
    · obtain ⟨r⟩ := h.inhabited
      exact ⟨r,fun l hl => False.elim (h1 ⟨l,hl⟩)⟩

end
end NspFormalization.MinorityProjectionClassification
