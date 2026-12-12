import NspFormalization.DalmauDenseUpdate
import NspFormalization.DalmauDenseSearchTime

namespace NspFormalization.DalmauDenseUpdate

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open FiniteGMM.DalmauNonempty (denseCombine denseCombine_time denseSearch denseSearch_time)

variable {A : Type} [Inhabited A] [DecidableEq A] (eA : A ↪ List Bool)

local notation "er" => encList eA
local notation "ers" => encList (encList eA)
local notation "escope" => encList encNat
local notation "eopt" => Turing.MultiTapeTM.encOption
local notation "epair" => encProd er er
local notation "efork" => encProd encUnary (encProd encUnary (encProd eA eA))

/-- Read a witness for an exact projected value, with binary scope indices. -/
theorem denseFindExact_time [Finite A] (w : A → A → A → A) (fuel : Nat) : ComputableInPolyTime
    (fun p : (List A × List Nat) × List (List A) => denseFindExact (denseSearch w fuel) p.2 p.1.2 p.1.1)
    (encProd (encProd er escope) ers) (eopt er) :=
  denseSearch_time eA w fuel (accept := fun values row => decide (row = values))
    (decide_eq' (snd er er) (fst er er))

omit [DecidableEq A] [Inhabited A] in
private theorem pairRows_time : ComputableInPolyTime (fun U : List (List A) => U.product U) ers (encList epair) := by
  unfold List.product
  apply flatMapWithInput id'
  apply mapWithInput (fst ers er)
  exact (fst (encProd ers er) er).snd'.prod (snd (encProd ers er) er)

/-- The scan uses the actual unary width and compares prefixes position by position. -/
theorem denseForkTest_time : ComputableInPolyTime
    (fun p : (Nat × (Nat × (A × A))) × (List A × List A) =>
      denseForkTest p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
    (encProd efork epair) encBool := by
  let e := encProd efork epair
  have hinput := fst efork epair
  have hr := snd efork epair
  have hi := hinput.snd'.fst'
  have hx := listGetDWithInput hr.fst' hi default
  have hy := listGetDWithInput hr.snd' hi default
  have he := bool_and.comp ((decide_eq' hx hinput.snd'.snd'.fst').prod (decide_eq' hy hinput.snd'.snd'.snd'))
  have hp := fst e encUnary
  have hj := snd e encUnary
  have hxj := listGetDWithInput hp.snd'.fst' hj default
  have hyj := listGetDWithInput hp.snd'.snd' hj default
  let test (p : (Nat × (Nat × (A × A))) × (List A × List A)) (j : Nat) :=
    decide (j < p.1.2.1 → p.2.1.getD j default = p.2.2.getD j default)
  have htest : ComputableInPolyTime (fun p => test p.1 p.2) (encProd e encUnary) encBool := by
    apply (ComputableInPolyTime.ite (unary_lt' hj hp.fst'.snd'.fst') (decide_eq' hxj hyj) (const true)).of_enc_eq
    intro p
    by_cases h : p.2 < p.1.1.2.1 <;> simp [test,h]
  have hall := allWithInput (test := test) (unary_range' hinput.fst') htest
  apply (bool_and.comp (he.prod hall)).of_enc_eq
  intro p
  simp [denseForkTest,test,Function.comp_apply]

/-- Search the explicit list of pairs of current witnesses for a fork. -/
theorem denseFindFork_time : ComputableInPolyTime
    (fun p : (Nat × (Nat × (A × A))) × List (List A) =>
      denseFindFork p.1.1 p.2 p.1.2.1 p.1.2.2.1 p.1.2.2.2)
    (encProd efork ers) (eopt epair) := by
  unfold denseFindFork
  apply findWithInput ((pairRows_time eA).comp (snd efork ers))
  exact (denseForkTest_time eA).comp ((fst (encProd efork ers) epair).fst'.prod (snd (encProd efork ers) epair))

omit [DecidableEq A] in
theorem denseMinorityPatch_time [Finite A] (w : A → A → A → A) : ComputableInPolyTime
    (fun p : List A × (List A × List A) => denseMinorityPatch w p.1 p.2.1 p.2.2)
    (encProd er (encProd er er)) er := by
  let hcombine := denseCombine_time eA w
  have hx := fst er (encProd er er)
  have hyz := snd er (encProd er er)
  have hm := hcombine.comp (hx.prod (hyz.snd'.prod hyz.fst'))
  exact hcombine.comp (hx.prod (hx.prod hm))

abbrev FixInput (A : Type) := Nat × (List (List A) × (Nat × A))

abbrev FixKey (A : Type) := Nat × (A × A)

def encFixInput : FixInput A ↪ List Bool := encProd encUnary (encProd ers (encProd encUnary eA))

def encFixKey : FixKey A ↪ List Bool := encProd encUnary (encProd eA eA)

omit [Inhabited A] [DecidableEq A] in
theorem singleton_list_time {Input T : Type} {eInput : Input ↪ List Bool} {eT : T ↪ List Bool}
    {f : Input → T} (hf : ComputableInPolyTime f eInput eT) :
    ComputableInPolyTime (fun x => [f x]) eInput (encList eT) :=
  (cons eT).comp (hf.prod (const []))

omit [Inhabited A] [DecidableEq A] in
theorem pair_list_time {Input T : Type} {eInput : Input ↪ List Bool} {eT : T ↪ List Bool}
    {f g : Input → T} (hf : ComputableInPolyTime f eInput eT) (hg : ComputableInPolyTime g eInput eT) :
    ComputableInPolyTime (fun x => [f x,g x]) eInput (encList eT) :=
  (cons eT).comp (hf.prod (singleton_list_time hg))

/-- One repair key uses the literal fork search and a fixed-fuel query on two coordinates. -/
theorem denseFixFork_time [Finite A] (w : A → A → A → A) (fuel : Nat) : ComputableInPolyTime
    (fun p : FixInput A × FixKey A => denseFixFork p.1.1 w (denseSearch w fuel) p.1.2.1
      p.1.2.2.1 p.1.2.2.2 p.2)
    (encProd (encFixInput eA) (encFixKey eA)) ers := by
  let e := encProd (encFixInput eA) (encFixKey eA)
  have hs := fst (encFixInput eA) (encFixKey eA)
  have hk := snd (encFixInput eA) (encFixKey eA)
  have hU := hs.snd'.fst'
  have hn := hs.fst'
  have hpos := hs.snd'.snd'.fst'
  have hc := hs.snd'.snd'.snd'
  have hi := hk.fst'
  have ha := hk.snd'.fst'
  have hb := hk.snd'.snd'
  have hlt := unary_lt' hpos hi
  have hne := bool_not.comp (decide_eq' ha hb)
  have hop : ComputableInPolyTime (fun p : A × A => w p.1 p.1 p.2) (encProd eA eA) eA := of_finite _
  have hminor := decide_eq' (hop.comp (ha.prod hb)) hb
  have hguard := bool_and.comp (hlt.prod (bool_and.comp (hne.prod hminor)))
  have hfork := (denseFindFork_time eA).comp ((hn.prod hk).prod hU)
  have hscope := pair_list_time (unary_to_binary.comp hpos) (unary_to_binary.comp hi)
  have hvals := pair_list_time hc ha
  have hex := (denseFindExact_time eA w fuel).comp ((hvals.prod hscope).prod hU)
  let body (p : FixInput A × FixKey A) (fork : List A × List A) : List (List A) :=
    (denseFindExact (denseSearch w fuel) p.1.2.1 [p.1.2.2.1,p.2.1] [p.1.2.2.2,p.2.2.1]).elim []
      (fun t => [t,denseMinorityPatch w t fork.2 fork.1])
  have hbody : ComputableInPolyTime (fun p : (FixInput A × FixKey A) × (List A × List A) => body p.1 p.2)
      (encProd e epair) ers := by
    let eb := encProd e epair
    have ht := snd eb er
    have hpair := (fst eb er).snd'
    have hp := (denseMinorityPatch_time eA w).comp (ht.prod (hpair.snd'.prod hpair.fst'))
    exact optionElimWithInput (body := fun (x : (FixInput A × FixKey A) × (List A × List A)) t =>
      [t,denseMinorityPatch w t x.2.2 x.2.1]) (hex.comp (fst e epair)) (const []) (pair_list_time ht hp)
  have hboth := optionElimWithInput (body := body) hfork (const []) hbody
  apply (ComputableInPolyTime.ite hguard hboth (const [])).of_enc_eq
  rintro ⟨⟨n,U,k,c⟩,i,a,b⟩
  by_cases hg : k < i ∧ a ≠ b ∧ w a a b = b
  · cases h : denseFindFork n U i a b <;> cases hx : denseFindExact (denseSearch w fuel) U [k,i] [c,a] <;>
      simp [denseFixFork,body,hg,h,hx,Function.comp_apply]
  · simp [denseFixFork,hg,Function.comp_apply]

omit [Inhabited A] [DecidableEq A] in
theorem signatureQueries_time (alphabet : List A) : ComputableInPolyTime
    (fun n => (List.range n).flatMap (fun i => alphabet.flatMap (fun a => alphabet.map (fun b => (i,a,b)))))
    encUnary (encList (encFixKey eA)) := by
  let e1 := encProd encUnary encUnary
  let e2 := encProd e1 eA
  apply flatMapWithInput ComputableInPolyTime.range
  have hlist : ComputableInPolyTime (fun _ : Nat × Nat => alphabet) e1 er := const alphabet
  apply flatMapWithInput hlist
  have hlist' : ComputableInPolyTime (fun _ : (Nat × Nat) × A => alphabet) e2 er := const alphabet
  apply mapWithInput hlist'
  have hp := fst e2 eA
  exact hp.fst'.snd'.prod (hp.snd'.prod (snd e2 eA))

omit [Inhabited A] [DecidableEq A] in
theorem scopeQueries_time (alphabet : List A) : ComputableInPolyTime
    (fun n => (([],[]) : List Nat × List A) :: (List.range n).flatMap (fun i => alphabet.flatMap (fun a =>
      ([i],[a]) :: (List.range n).flatMap (fun j => alphabet.map (fun b => ([i,j],[a,b]))))))
    encUnary (encList (encProd escope er)) := by
  let es := encProd escope er
  let e1 := encProd encUnary encUnary
  let e2 := encProd e1 eA
  let e3 := encProd e2 encUnary
  have htail : ComputableInPolyTime (fun n => (List.range n).flatMap (fun i => alphabet.flatMap (fun a =>
      ([i],[a]) :: (List.range n).flatMap (fun j => alphabet.map (fun b => ([i,j],[a,b]))))))
      encUnary (encList es) := by
    apply flatMapWithInput ComputableInPolyTime.range
    have hlist : ComputableInPolyTime (fun _ : Nat × Nat => alphabet) e1 er := const alphabet
    apply flatMapWithInput hlist
    have hi := unary_to_binary.comp (fst e1 eA).snd'
    have ha := snd e1 eA
    have hrest : ComputableInPolyTime (fun p : (Nat × Nat) × A => (List.range p.1.1).flatMap
        (fun j => alphabet.map (fun b => ([p.1.2,j],[p.2,b])))) e2 (encList es) := by
      apply flatMapWithInput (unary_range' (fst e1 eA).fst')
      have hlist' : ComputableInPolyTime (fun _ : ((Nat × Nat) × A) × Nat => alphabet) e3 er := const alphabet
      apply mapWithInput hlist'
      have hp := fst e3 eA
      have hi' := hi.comp hp.fst'
      have hj' := unary_to_binary.comp hp.snd'
      have ha' := ha.comp hp.fst'
      exact (pair_list_time hi' hj').prod (pair_list_time ha' (snd e3 eA))
    exact (cons es).comp (((singleton_list_time hi).prod (singleton_list_time ha)).prod hrest)
  exact (cons es).comp ((const ([],[])).prod htail)

theorem option_filterMap_time {Input J T : Type}
    {eInput : Input ↪ List Bool} {eJ : J ↪ List Bool} {eT : T ↪ List Bool}
    {items : Input → List J} {visit : Input → J → Option T}
    (hitems : ComputableInPolyTime items eInput (encList eJ))
    (hvisit : ComputableInPolyTime (fun p : Input × J => visit p.1 p.2) (encProd eInput eJ) (eopt eT)) :
    ComputableInPolyTime (fun p => (items p).filterMap (visit p)) eInput (encList eT) := by
  let es := encProd eInput eJ
  have hsingle : ComputableInPolyTime (fun p : Input × J => (visit p.1 p.2).toList) es (encList eT) := by
    apply (optionElimWithInput (body := fun (_ : Input × J) x => [x]) hvisit (const [])
      (singleton_list_time (snd es eT))).of_enc_eq
    intro p
    cases visit p.1 p.2 <;> rfl
  apply (flatMapWithInput (f := fun p j => (visit p j).toList) hitems hsingle).of_enc_eq
  intro p
  apply congrArg (encList eT)
  induction items p with
  | nil => rfl
  | cons j js ih => cases e : visit p j <;> simp [e,ih]

/-- One complete prefix repair is polynomial jointly in the unary width, rows,
    repair coordinate and replacement value for a fixed alphabet and fuel. -/
theorem denseFixStep_time [Finite A] (w : A → A → A → A) (fuel : Nat) (alphabet : List A) :
    ComputableInPolyTime (fun p : FixInput A => denseFixStep p.1 w (denseSearch w fuel) alphabet
      p.2.1 p.2.2.1 p.2.2.2) (encFixInput eA) ers := by
  let X := FixInput A
  let E := encFixInput eA
  let ES := encProd escope er
  let Q := List Nat × List A
  have hwidth := fst encUnary (encProd ers (encProd encUnary eA))
  have hsig := (signatureQueries_time eA alphabet).comp hwidth
  have hfork := flatMapWithInput
    (f := fun (p : X) q => denseFixFork p.1 w (denseSearch w fuel) p.2.1 p.2.2.1 p.2.2.2 q)
    hsig (denseFixFork_time eA w fuel)
  have hsmall := (scopeQueries_time eA alphabet).comp hwidth
  have hsrc := fst E ES
  have hq := snd E ES
  have hscope := (cons encNat).comp ((unary_to_binary.comp hsrc.snd'.snd'.fst').prod hq.fst')
  have hvals := (cons eA).comp (hsrc.snd'.snd'.snd'.prod hq.snd')
  let visit (p : X) (q : Q) := denseFindExact (denseSearch w fuel) p.2.1 (p.2.2.1 :: q.1) (p.2.2.2 :: q.2)
  have hv : ComputableInPolyTime (fun p : X × Q => visit p.1 p.2) (encProd E ES) (eopt er) :=
    (denseFindExact_time eA w fuel).comp ((hvals.prod hscope).prod hsrc.snd'.fst')
  exact listAppend' hfork (option_filterMap_time (visit := visit) hsmall hv)

end NspFormalization.DalmauDenseUpdate
