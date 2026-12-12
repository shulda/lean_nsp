import NspFormalization.DalmauDenseFixValuesTime

namespace NspFormalization.DalmauDenseUpdate

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open FiniteGMM.DalmauNonempty (denseSearch denseSearch_time)
open DalmauNextBeta (extensionTest)

abbrev ExtensionInput (A Params : Type) := Params × (List (List A) × (List Nat × (List Nat × List A)))

abbrev NextInput (A Params : Type) := (Nat × List (List A)) × (Params × List Nat)

variable {A Params : Type} (eA : A ↪ List Bool) (eParams : Params ↪ List Bool)

local notation "er" => encList eA
local notation "ers" => encList (encList eA)
local notation "escope" => encList encNat
local notation "eopt" => Turing.MultiTapeTM.encOption

def encExtensionInput : ExtensionInput A Params ↪ List Bool :=
  encProd eParams (encProd ers (encProd escope (encProd escope er)))

def encNextInput : NextInput A Params ↪ List Bool := encProd (encProd encUnary ers) (encProd eParams escope)

variable [Finite A] [Inhabited A] [DecidableEq A]
variable {accept : Params → List A → Bool}
variable (haccept : ComputableInPolyTime (fun p : Params × List A => accept p.1 p.2)
  (encProd eParams (encList eA)) encBool)

include haccept in
/-- The extension query evaluates the original test on its projection and
    compares the remaining projected entries with the requested values. -/
theorem denseFindExtension_time (w : A → A → A → A) (fuel : Nat) : ComputableInPolyTime
    (fun p : ExtensionInput A Params => denseFindExtension (denseSearch w fuel) p.2.1 p.2.2.1
      (accept p.1) p.2.2.2.1 p.2.2.2.2) (encExtensionInput eA eParams) (eopt er) := by
  let eTail := encProd ers (encProd escope (encProd escope er))
  let eTest := encProd eParams (encProd encUnary er)
  have hap := fst eParams eTail
  have hz := snd eParams eTail
  have hU := hz.fst'
  have hsc := hz.snd'.fst'
  have hext := hz.snd'.snd'.fst'
  have hvals := hz.snd'.snd'.snd'
  have hwidth := length_list' hsc
  let test (p : Params × (Nat × List A)) (row : List A) := extensionTest p.2.1 (accept p.1) p.2.2 row
  have htest : ComputableInPolyTime (fun p => test p.1 p.2) (encProd eTest er) encBool := by
    have hl := fst eTest er
    have hr := snd eTest er
    have hlen := hl.snd'.fst'
    have htake := listTakeWithInput hr hlen
    have hdrop := listDropWithInput hr hlen
    exact bool_and.comp ((haccept.comp (hl.fst'.prod htake)).prod (decide_eq' hdrop hl.snd'.snd'))
  have hsearch := denseSearch_time eA w fuel (eParams := eTest) (accept := test) htest
  exact hsearch.comp (((hap.prod (hwidth.prod hvals)).prod (listAppend' hsc hext)).prod hU)

include haccept in
/-- The minority branch invokes the actual dense repair loop between its two queries. -/
theorem denseNextFork_time (w : A → A → A → A) (fuel : Nat) (alphabet : List A) : ComputableInPolyTime
    (fun p : NextInput A Params × FixKey A => denseNextFork p.1.1.1 w (denseSearch w fuel) alphabet
      p.1.1.2 p.1.2.2 (accept p.1.2.1) p.2)
    (encProd (encNextInput eA eParams) (encFixKey eA)) ers := by
  let X := NextInput A Params × FixKey A
  let e := encProd (encNextInput eA eParams) (encFixKey eA)
  have hstate := fst (encNextInput eA eParams) (encFixKey eA)
  have hkey := snd (encNextInput eA eParams) (encFixKey eA)
  have hn := hstate.fst'.fst'
  have hU := hstate.fst'.snd'
  have hp := hstate.snd'.fst'
  have hs := hstate.snd'.snd'
  have hi := hkey.fst'
  have ha := hkey.snd'.fst'
  have hb := hkey.snd'.snd'
  have hminor : ComputableInPolyTime (fun p : A × A => decide (p.1 ≠ p.2 ∧ w p.1 p.1 p.2 = p.2))
      (encProd eA eA) encBool := of_finite _
  have hquery := denseFindExtension_time eA eParams haccept w fuel
  have hextra := singleton_list_time (unary_to_binary.comp hi)
  have hfirst := hquery.comp (hp.prod (hU.prod (hs.prod (hextra.prod (singleton_list_time ha)))))
  let body (p : X) (x : List A) :=
    let fixed := denseFixValues p.1.1.1 w (denseSearch w fuel) alphabet x p.1.1.2 p.2.1
    (denseFindExtension (denseSearch w fuel) fixed p.1.2.2 (accept p.1.2.1) [p.2.1] [p.2.2.2]).elim []
      (fun y => [x,y])
  have hbody : ComputableInPolyTime (fun p : X × List A => body p.1 p.2) (encProd e er) ers := by
    let eb := encProd e er
    have hl := fst e er
    have hx := snd e er
    have hfixed := (denseFixValues_time eA w fuel alphabet).comp
      (((hn.comp hl).prod (hx.prod ((hi.comp hl).prod (hU.comp hl)))))
    have hvalues := singleton_list_time (hb.comp hl)
    have hsecond := hquery.comp ((hp.comp hl).prod (hfixed.prod ((hs.comp hl).prod ((hextra.comp hl).prod hvalues))))
    exact optionElimWithInput (body := fun (q : X × List A) y => [q.2,y]) hsecond (const [])
      (pair_list_time (fst eb er).snd' (snd eb er))
  have hrun := optionElimWithInput (body := body) hfirst (const []) hbody
  apply (ComputableInPolyTime.ite (hminor.comp (ha.prod hb)) hrun (const [])).of_enc_eq
  rintro ⟨⟨⟨n,U⟩,p,scope⟩,i,a,b⟩
  by_cases hg : a ≠ b ∧ w a a b = b
  · cases h : denseFindExtension (denseSearch w fuel) U scope (accept p) [i] [a] <;>
      simp [denseNextFork,hg,h,body,Function.comp_apply]
    rename_i x
    cases hx : denseFindExtension (denseSearch w fuel)
        (denseFixValues n w (denseSearch w fuel) alphabet x U i) scope (accept p) [i] [b] <;> simp
  · simp [denseNextFork,hg,Function.comp_apply]

include haccept in
/-- Refresh the representation for one actual input constraint in polynomial time. -/
theorem denseNextBeta_time (w : A → A → A → A) (fuel : Nat) (alphabet : List A) : ComputableInPolyTime
    (fun p : NextInput A Params => denseNextBeta p.1.1 w (denseSearch w fuel) alphabet p.1.2 p.2.2 (accept p.2.1))
    (encNextInput eA eParams) ers := by
  let X := NextInput A Params
  let e := encNextInput eA eParams
  let Q := List Nat × List A
  let eq := encProd escope er
  let eHead := encProd encUnary ers
  let eTail := encProd eParams escope
  have hwidth := (fst eHead eTail).fst'
  have hsig := (signatureQueries_time eA alphabet).comp hwidth
  have hfork := flatMapWithInput
    (f := fun (p : X) q => denseNextFork p.1.1 w (denseSearch w fuel) alphabet p.1.2 p.2.2 (accept p.2.1) q)
    hsig (denseNextFork_time eA eParams haccept w fuel alphabet)
  have hsmall := (scopeQueries_time eA alphabet).comp hwidth
  have hsrc := fst e eq
  have hq := snd e eq
  let visit (p : X) (q : Q) := denseFindExtension (denseSearch w fuel) p.1.2 p.2.2 (accept p.2.1) q.1 q.2
  have hv : ComputableInPolyTime (fun p : X × Q => visit p.1 p.2) (encProd e eq) (eopt er) :=
    (denseFindExtension_time eA eParams haccept w fuel).comp
      (hsrc.snd'.fst'.prod (hsrc.fst'.snd'.prod (hsrc.snd'.snd'.prod hq)))
  exact listAppend' hfork (option_filterMap_time (visit := visit) hsmall hv)

end NspFormalization.DalmauDenseUpdate
