import NspFormalization.FiniteCSPDomainTests

namespace NspFormalization.FiniteCSPDomainTests

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open FiniteCSPPackedLists (DomainList encDomainList)

variable {A : Type} [DecidableEq A] (alphabet : List A) (hA : ∀ a, a ∈ alphabet)

private abbrev Signature (alphabet : List A) := {s : List A // s.Sublist alphabet}

private instance : Finite (Signature alphabet) :=
  Finite.of_injective
    (fun s : Signature alphabet => (⟨s.val, List.mem_toFinset.mpr (List.mem_sublists.mpr s.property)⟩ : alphabet.sublists.toFinset))
    (fun _ _ h => Subtype.ext (congrArg (fun s : alphabet.sublists.toFinset => s.val) h))

private def signature (alphabet domain : List A) : Signature alphabet :=
  ⟨alphabet.filter domain.contains, List.filter_sublist⟩

include hA in
private theorem signature_mem (domain : List A) (x : A) : x ∈ (signature alphabet domain).val ↔ x ∈ domain := by
  simp [signature,hA]

variable (eA : A ↪ List Bool)

private abbrev encSignature (alphabet : List A) : Signature alphabet ↪ List Bool :=
  ⟨fun s => encList eA s.val, fun _ _ h => Subtype.ext ((encList eA).injective h)⟩

private theorem signature_time : ComputableInPolyTime (signature alphabet) (encList eA) (encSignature eA alphabet) := by
  let eL := encList eA
  have h := filterWithInput (const alphabet : ComputableInPolyTime (fun _ : List A => alphabet) eL eL)
    (contains (fst eL eA) (snd eL eA))
  exact h.of_enc_eq (fun _ => rfl)

include hA in
/-- Read the domain membership bits once, then use the fixed table of all
    canonical sublists. The returned function may have an arbitrary codomain. -/
private theorem time_of_signature {X : Type} {eX : X ↪ List Bool} (f : List A → X)
    (hf : ∀ l r, (∀ a, a ∈ l ↔ a ∈ r) → f l = f r) :
    ComputableInPolyTime f (encList eA) eX := by
  let lookup (s : Signature alphabet) := f s.val
  have h := (of_finite (encIn := encSignature eA alphabet) (encOut := eX) lookup).comp (signature_time alphabet eA)
  exact h.of_enc_eq (fun l => congrArg eX (hf _ _ (fun a => (signature_mem alphabet hA l a).symm)))

private theorem contains_congr {l r : List A} (h : ∀ a, a ∈ l ↔ a ∈ r) (a : A) :
    l.contains a = r.contains a := Bool.eq_iff_iff.mpr (by simp only [List.contains_iff_mem, h])

private theorem reach_congr (w : A → A → A → A) {l r : List A} (h : ∀ a, a ∈ l ↔ a ∈ r) (a : A) :
    domainReach alphabet w l a = domainReach alphabet w r a := by
  have hedge : domainEdge w l = domainEdge w r := by
    funext x y
    apply Bool.eq_iff_iff.mpr
    simp only [domainEdge, decide_eq_true_eq, h]
  simp only [domainReach, hedge]

private theorem domainFree_congr (w : A → A → A → A) {l r : List A} (h : ∀ a, a ∈ l ↔ a ∈ r) :
    domainFree w l = domainFree w r := by
  apply Bool.eq_iff_iff.mpr
  simp only [domainFree, List.all_eq_true]
  simp only [h]

private theorem domainSize_congr {l r : List A} (h : ∀ a, a ∈ l ↔ a ∈ r) :
    domainSize alphabet l = domainSize alphabet r := by
  have he : l.contains = r.contains := funext (contains_congr h)
  simp only [domainSize, he]

private theorem localLevel_congr (w : A → A → A → A) {l r : List A} (h : ∀ a, a ∈ l ↔ a ∈ r) :
    localLevel alphabet w l = localLevel alphabet w r := by
  simp only [localLevel, domainFree_congr w h, domainSize_congr alphabet h]

include hA in
theorem domainFree_time (w : A → A → A → A) :
    ComputableInPolyTime (domainFree w) (encList eA) encBool :=
  time_of_signature alphabet hA eA _ (fun _ _ => domainFree_congr w)

include hA in
theorem domainSize_time : ComputableInPolyTime (domainSize alphabet) (encList eA) encUnary :=
  time_of_signature alphabet hA eA _ (fun _ _ => domainSize_congr alphabet)

include hA in
theorem connectedDomain_time (w : A → A → A → A) :
    ComputableInPolyTime (connectedDomain alphabet w) (encList eA) encBool := by
  apply time_of_signature alphabet hA eA
  intro l r h
  apply Bool.eq_iff_iff.mpr
  simp only [connectedDomain, List.all_eq_true, reach_congr alphabet w h, h]

include hA in
theorem terminalCandidates_time (w : A → A → A → A) :
    ComputableInPolyTime (terminalCandidates alphabet w) (encList eA) (encList (encList eA)) := by
  apply time_of_signature alphabet hA eA
  intro l r h
  simp only [terminalCandidates, contains_congr h, reach_congr alphabet w h]

include hA in
private theorem localLevel_time (w : A → A → A → A) :
    ComputableInPolyTime (localLevel alphabet w) (encList eA) encUnary :=
  time_of_signature alphabet hA eA _ (fun _ _ => localLevel_congr alphabet w)

private theorem fold_bound {xs : List Nat} {n k : Nat} (hn : n ≤ k)
    (hx : ∀ x ∈ xs, x ≤ k) : xs.foldl max n ≤ k := by
  induction xs generalizing n with
  | nil => exact hn
  | cons a xs ih => exact ih (max_le hn (hx a (by simp))) (fun b hb => hx b (by simp [hb]))

variable {V : Type} (eV : V ↪ List Bool)

include hA in
theorem listLevel_time (w : A → A → A → A) :
    ComputableInPolyTime (listLevel alphabet (V := V) w) (encDomainList eV eA) encUnary := by
  let eL := encList eA
  let eD := encProd eV eL
  let eDs := encDomainList eV eA
  have hvals : ComputableInPolyTime (fun ds : DomainList V A => ds.map fun p => localLevel alphabet w p.2)
      eDs (encList encUnary) :=
    mapWithInput id' ((localLevel_time alphabet hA eA w).comp (snd eDs eD).snd')
  have hstep : ComputableInPolyTime (fun p : (Unit × Nat) × Nat => max p.1.2 p.2)
      (encProd (encProd encUnit encUnary) encUnary) encUnary :=
    unary_max.comp ((fst (encProd encUnit encUnary) encUnary).snd'.prod (snd (encProd encUnit encUnary) encUnary))
  unfold listLevel
  apply foldlWith (step := fun (_ : Unit) => max) (const ()) hvals (const 0) hstep
    (B := fun _ => alphabet.dedup.length)
  · exact ⟨_, Cslib.PolynomiallyBounded.const _, fun _ => le_rfl⟩
  · intro ds i _
    rw [show ∀ n : Nat, (encUnary n).length = n from fun _ => List.length_replicate]
    apply fold_bound (by simp)
    intro n hn
    obtain ⟨⟨v,l⟩,_,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hn)
    unfold localLevel
    split
    · exact Nat.zero_le _
    · exact List.length_filter_le _ _

include hA in
theorem maximalConnected_time (w : A → A → A → A) :
    ComputableInPolyTime (maximalConnected alphabet (V := V) w) (encDomainList eV eA) encBool := by
  let eD := encProd eV (encList eA)
  let eDs := encDomainList eV eA
  unfold maximalConnected
  apply allWithInput id'
  have hdom := (snd eDs eD).snd'
  have hlevel := (listLevel_time alphabet hA eA eV w).comp (fst eDs eD)
  have hfree := (domainFree_time alphabet hA eA w).comp hdom
  have hcard := (domainSize_time alphabet hA eA).comp hdom
  have htest := bool_and.comp ((bool_not.comp hfree).prod (decide_eq' hcard hlevel))
  exact ComputableInPolyTime.ite htest ((connectedDomain_time alphabet hA eA w).comp hdom) (const true)

end NspFormalization.FiniteCSPDomainTests
