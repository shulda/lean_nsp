import NspFormalization.StandardParentStateSize

namespace NspFormalization.StandardParentOracle

open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open ComputableInPolyTime StandardIndexEncoding StandardParentQueries
open StandardParentPartitionState StandardParentStateSize
open Cslib.Logic.PL hiding occurrences

universe v p
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {P : Type p} (R : ParentSearch.Scope A P)

/-- Separation requests retain the provisional packet and both tagged endpoints. -/
abbrev Request (A : Palette.{0,v,0} S X) := Packet A × (Tag S × Tag S)

noncomputable def packetFailures (sep : Request A → Bool) (I : Packet A) : List (Name × Name) :=
  ((pairs R I).filter fun q => !(sep (I,q))).map fun q => (q.1.2,q.2.2)

noncomputable def packetNext (sep : Request A → Bool) (I : Packet A) : Packet A :=
  relabel (rename (packetFailures R sep I) (names R I)) I

noncomputable def packetStable (sep : Request A → Bool) (I : Packet A) : Bool :=
  let C := packetFailures R sep I
  let ns := names R I
  (pairs R I).all fun q =>
    decide (decide (block q.1.2 = block q.2.2) = decide (label C ns q.1.2 = label C ns q.2.2))

noncomputable def packetRun (base : Packet A → Bool) (sep : Request A → Bool) : Nat → Packet A → Bool
  | 0, _ => false
  | n+1, I => if base I then
      if packetStable R sep I then true else packetRun base sep n (packetNext R sep I)
    else false

variable [DecidableEq S] in
noncomputable def solvePacket (d : Nat) (base : Packet A → Bool) (sep : Request A → Bool)
    (J : Packet A) : Bool :=
  if valid d (J.1 ++ J.2) then packetRun R base sep ((selected R (initial J)).length+1) (initial J)
  else false

/-- Agreement is needed only for requests actually issued at this state. -/
theorem failures_agree (sep : Request A → Bool) (flat : Input A → Bool) (I : Packet A)
    (h : ∀ q ∈ pairs R I, sep (I,q) = flat (separated R I q.1 q.2)) :
    packetFailures R sep I = failures R flat I := by
  unfold packetFailures failures
  congr 1
  apply List.filter_congr
  intro q hq
  rw [h q hq]

theorem next_agree (sep : Request A → Bool) (flat : Input A → Bool) (I : Packet A)
    (h : ∀ q ∈ pairs R I, sep (I,q) = flat (separated R I q.1 q.2)) :
    packetNext R sep I = next R flat I := by
  simp only [packetNext,next,failures_agree R sep flat I h]

theorem stable_agree (sep : Request A → Bool) (flat : Input A → Bool) (I : Packet A)
    (h : ∀ q ∈ pairs R I, sep (I,q) = flat (separated R I q.1 q.2)) :
    packetStable R sep I = stable R flat I := by
  simp only [packetStable,stable,failures_agree R sep flat I h]

theorem packetNext_valid [DecidableEq S] (d : Nat) (sep : Request A → Bool) (I : Packet A)
    (h : valid (d+1) (I.1 ++ I.2) = true) :
    valid (d+1) ((packetNext R sep I).1 ++ (packetNext R sep I).2) = true := by
  apply relabel_valid (rename (packetFailures R sep I) (names R I)) (d+1) (d+1) I h (fun _ => rfl)
  intro a ha
  simp only [rename,List.length_cons,List.length_tail,((valid_iff _ _).mp h).2.1 a ha]
  omega

theorem original_packetNext (sep : Request A → Bool) (I : Packet A) :
    original (packetNext R sep I) = original I := by
  simp [original,packetNext,StandardParentPartitionState.relabel,stripC,Constraint.relabel,List.map_map,Function.comp_def]; rfl

section Semantics
variable [DecidableEq S] {d : Nat}
variable (base : Packet A → Bool) (sep : Request A → Bool) (flat : Input A → Bool)

def Agrees : Prop := ∀ I : Packet A, valid (d+1) (I.1 ++ I.2) = true →
  base I = flat (relaxed R I) ∧ ∀ q ∈ pairs R I, sep (I,q) = flat (separated R I q.1 q.2)

theorem run_agree (h : Agrees (d := d) R base sep flat) (n : Nat) (I : Packet A)
    (hv : valid (d+1) (I.1 ++ I.2) = true) :
    packetRun R base sep n I = run R flat n I := by
  induction n generalizing I with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hb,hs⟩ := h I hv
    simp only [packetRun,run,hb,stable_agree R sep flat I hs]
    split
    · split
      · rfl
      · rw [next_agree R sep flat I hs]
        exact ih _ (next_valid R d flat I hv)
    · rfl

theorem solve_agree (h : Agrees (d := d) R base sep flat) (J : Packet A) :
    solvePacket R d base sep J = solveParent R d flat J := by
  by_cases hv : valid d (J.1 ++ J.2) = true
  · simp only [solvePacket,solveParent,hv,ite_true]
    exact run_agree R base sep flat h _ _ (initial_valid d J hv)
  · simp [solvePacket,solveParent,hv]

variable [∀ s, Nonempty (X s)] (M : StandardIndexedCertificate.Mask A d)

/-- The oracles need only be correct on valid provisional packets and on
    selected endpoints. No reconstruction from a flattened query is required. -/
theorem solve_correct (hp : Nonempty (Sigma X))
    (hb : ∀ I : Packet A, valid (d+1) (I.1 ++ I.2) = true →
      (base I = true ↔ relaxed R I ∈ StandardIndexedCertificate.problem M))
    (hs : ∀ I : Packet A, valid (d+1) (I.1 ++ I.2) = true → ∀ q ∈ pairs R I,
      (sep (I,q) = true ↔ separated R I q.1 q.2 ∈ StandardIndexedCertificate.problem M))
    (hLeast : ∀ I : Packet A, valid (d+1) (I.1 ++ I.2) = true →
      relaxed R I ∈ StandardIndexedCertificate.problem M → ∃ g : Values X, Least R M I g)
    (J : Packet A) : solvePacket R d base sep J = true ↔ J.1 ++ J.2 ∈ StandardIndexedCertificate.problem M := by
  classical
  let f : Input A → Bool := fun F => decide (F ∈ StandardIndexedCertificate.problem M)
  have hf : ∀ F, f F = true ↔ F ∈ StandardIndexedCertificate.problem M := by
    intro F
    simp [f]
  have ha : Agrees (d := d) R base sep f := by
    intro I hv
    refine ⟨Bool.eq_iff_iff.mpr ((hb I hv).trans (hf _).symm),?_⟩
    intro q hq
    exact Bool.eq_iff_iff.mpr ((hs I hv q hq).trans (hf _).symm)
  rw [solve_agree R base sep f ha]
  exact solveParent_correct R M f hf hp hLeast J

end Semantics

/-- The same uniform encoding-size invariant applies to arbitrary answers,
    including malformed requests. -/
theorem packetNext_header (sep : Request A → Bool) (J I : Packet A)
    (h : HeaderState J I) : HeaderState J (packetNext R sep I) := by
  obtain ⟨f,rfl,_⟩ := h
  let I := headerRelabel f J
  let C := packetFailures R sep I
  let ns := names R I
  let g := fun a : Name => label C ns (withHeader (f a) a)
  refine ⟨g,?_,?_⟩
  · change relabel (rename C ns) (headerRelabel f J) = headerRelabel g J
    simp [StandardParentPartitionState.relabel,headerRelabel,Constraint.relabel,List.map_map,Function.comp_def,rename,withHeader,g]
  · intro a ha
    rcases label_source C ns (withHeader (f a) a) with h₁ | ⟨b,hb,h₁⟩
    · exact Or.inr ⟨a,ha,h₁⟩
    · obtain ⟨t,ht⟩ := (names_iff R I b).mp hb
      rcases header_tag_id_source f J (t,b) ((selected_iff R I _).mp ht).1 with hz | ⟨c,hc,he⟩
      · exact Or.inl (h₁.trans hz)
      · exact Or.inr ⟨c,hc,h₁.trans he⟩

noncomputable def packetStep (base : Packet A → Bool) (sep : Request A → Bool) (s : State A) : State A :=
  if s.1 then
    if base s.2.2 then
      if packetStable R sep s.2.2 then (false,true,s.2.2)
      else (true,false,packetNext R sep s.2.2)
    else (false,false,s.2.2)
  else s

theorem packetStep_header (base : Packet A → Bool) (sep : Request A → Bool) (J : Packet A) (s : State A)
    (h : HeaderState J s.2.2) : HeaderState J (packetStep R base sep s).2.2 := by
  unfold packetStep
  split
  · split
    · split
      · exact h
      · exact packetNext_header R sep J _ h
    · exact h
  · exact h

theorem packetIterate_inactive (base : Packet A → Bool) (sep : Request A → Bool) (b : Bool) (I : Packet A) (n : Nat) :
    (packetStep R base sep)^[n] (false,b,I) = (false,b,I) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih]; rfl

theorem packetIterate_run (base : Packet A → Bool) (sep : Request A → Bool) (n : Nat) (I : Packet A) :
    ((packetStep R base sep)^[n] (true,false,I)).2.1 = packetRun R base sep n I := by
  induction n generalizing I with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    by_cases h : base I = true
    · by_cases ht : packetStable R sep I = true
      · rw [show packetStep R base sep (true,false,I) = (false,true,I) by simp [packetStep,h,ht],packetIterate_inactive]
        simp [packetRun,h,ht]
      · rw [show packetStep R base sep (true,false,I) = (true,false,packetNext R sep I) by simp [packetStep,h,ht],ih]
        simp [packetRun,h,ht]
    · rw [show packetStep R base sep (true,false,I) = (false,false,I) by simp [packetStep,h],packetIterate_inactive]
      simp [packetRun,h]

section Time
variable [Finite S] [∀ s t, Finite (A.Colour s t)]

noncomputable def encRequest : Request A ↪ List Bool := encProd encPacket (encTagPair A)

theorem packetFailures_time (sep : Request A → Bool) (hs : ComputableInPolyTime sep encRequest encBool) :
    ComputableInPolyTime (packetFailures R sep) (encPacket (A := A)) encCache := by
  have hf : ComputableInPolyTime (fun I : Packet A => (pairs R I).filter fun q => !(sep (I,q)))
      (encPacket (A := A)) (encList (encTagPair A)) := by
    apply filterWithInput (pairs_poly R)
    exact bool_not.comp hs
  have hm : ComputableInPolyTime (fun q : Tag S × Tag S => (q.1.2,q.2.2)) (encTagPair A) encNamePair :=
    (fst (encTag A) (encTag A)).snd'.prod (snd (encTag A) (encTag A)).snd'
  exact (map hm).comp hf

theorem packetNext_time (sep : Request A → Bool) (hs : ComputableInPolyTime sep encRequest encBool) :
    ComputableInPolyTime (packetNext R sep) (encPacket (A := A)) (encPacket (A := A)) := by
  have hp : ComputableInPolyTime (fun I : Packet A => (packetFailures R sep I,names R I)) (encPacket (A := A)) encRows :=
    (packetFailures_time R sep hs).prod (names_time R)
  have h₁ := mapWith renameC_time hp (fst (encInput A) (encInput A))
  have h₂ := mapWith renameC_time hp (snd (encInput A) (encInput A))
  exact h₁.prod h₂

theorem packetStable_time (sep : Request A → Bool) (hs : ComputableInPolyTime sep encRequest encBool) :
    ComputableInPolyTime (packetStable R sep) (encPacket (A := A)) encBool := by
  have hp := fst (encPacket (A := A)) (encTagPair A)
  have hq := snd (encPacket (A := A)) (encTagPair A)
  have hr := ((packetFailures_time R sep hs).prod (names_time R)).comp hp
  have hl := decide_eq' (label_time.comp (hr.prod hq.fst'.snd')) (label_time.comp (hr.prod hq.snd'.snd'))
  have hb := decide_eq' (block_time.comp hq.fst'.snd') (block_time.comp hq.snd'.snd')
  unfold packetStable
  apply allWithInput (pairs_poly R)
  exact decide_eq' hb hl

theorem packetStep_time (base : Packet A → Bool) (sep : Request A → Bool)
    (hb : ComputableInPolyTime base encPacket encBool) (hs : ComputableInPolyTime sep encRequest encBool) :
    ComputableInPolyTime (packetStep R base sep) encState encState := by
  let e := encPacket (A := A)
  let p := snd encBool (encProd encBool e)
  have hI := p.snd'
  have ha := fst encBool (encProd encBool e)
  have hsol := hb.comp hI
  have hst := (packetStable_time R sep hs).comp hI
  have hn := (packetNext_time R sep hs).comp hI
  have mk (b c : Bool) {f : State A → Packet A}
      (hf : ComputableInPolyTime f encState e) :
      ComputableInPolyTime (fun x => (b,c,f x)) encState encState :=
    (const b).prod ((const c).prod hf)
  exact ite ha (ite hsol (ite hst (mk false true hI) (mk true false hn))
    (mk false false hI)) id'

theorem packetRun_time (base : Packet A → Bool) (sep : Request A → Bool)
    (hb : ComputableInPolyTime base encPacket encBool) (hs : ComputableInPolyTime sep encRequest encBool) :
    ComputableInPolyTime (fun J : Packet A => packetRun R base sep ((selected R (initial J)).length+1) (initial J)) encPacket encBool := by
  have hi := (iterate_spec (fuel_time R) start_time (packetStep_time R base sep hb hs)
    (fun J _ (s : State A) => HeaderState J s.2.2)
    (fun J => initial_header J)
    (fun J _ s _ h => packetStep_header R base sep J s h)
    state_bound_poly (fun J _ s _ h => state_bound J s h)).1
  have hout := (snd encBool (encProd encBool (encPacket (A := A)))).fst'.comp hi
  apply hout.of_enc_eq
  intro J
  change _ = encBool (((packetStep R base sep)^[(selected R (initial J)).length+1] (true,false,initial J)).2.1)
  rw [packetIterate_run]

variable [DecidableEq S]
theorem solvePacket_time (d : Nat) (base : Packet A → Bool) (sep : Request A → Bool)
    (hb : ComputableInPolyTime base encPacket encBool) (hs : ComputableInPolyTime sep encRequest encBool) :
    ComputableInPolyTime (solvePacket R d base sep) encPacket encBool := by
  have ha := listAppend' (fst (encInput A) (encInput A)) (snd (encInput A) (encInput A))
  have hv := (valid_time d).comp ha
  exact ite hv (packetRun_time R base sep hb hs) (const false)

end Time

end NspFormalization.StandardParentOracle
