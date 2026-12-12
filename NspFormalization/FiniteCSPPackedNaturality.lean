import NspFormalization.FiniteCSPPackedRelabel
import NspFormalization.FiniteCSPPackedComponents
import NspFormalization.FiniteCSPPackedListsRestrict

namespace NspFormalization.FiniteCSPPackedLists

open FiniteCSPThreeMinimal (SmallIndex)

universe u v w
variable {A : Type u} {V : Type v} {W : Type w}
variable {f : V → W} (hf : Function.Injective f)

private abbrev renameRow (f : V → W) (r : Row V A) : Row W A :=
  r.map (Prod.map f id)

private abbrev renameBank (f : V → W) (bank : Bank V A) : Bank W A :=
  bank.map (relabelEntry f)

private abbrev renameDomains (f : V → W) (domains : DomainList V A) : DomainList W A :=
  domains.map (Prod.map f id)

variable [DecidableEq A] [DecidableEq V] [DecidableEq W]

include hf in
private theorem compatible_relabel (x y : V × A) :
    compatible (Prod.map f id x) (Prod.map f id y) = compatible x y := by
  simp [compatible,hf.eq_iff]

include hf in
/-- The agreement test inspects the same common variables after an injective relabel. -/
theorem agree_relabel (r s : Row V A) :
    agree (renameRow f r) (renameRow f s) = agree r s := by
  simp [agree,List.all_map,Function.comp_def,compatible_relabel hf]

include hf in
private theorem supported_relabel (bank : Bank V A) (r : Row V A) :
    supported (renameBank f bank) (renameRow f r) = supported bank r := by
  simp [supported,relabelEntry,List.all_map,List.any_map,Function.comp_def,agree_relabel hf]

include hf in
private theorem pass_relabel (bank : Bank V A) :
    pass (renameBank f bank) = renameBank f (pass bank) := by
  simp [pass,relabelEntry,List.map_map,List.filter_map,Function.comp_def,supported_relabel hf]

omit [DecidableEq A] [DecidableEq V] [DecidableEq W] in
private theorem mass_relabel (bank : Bank V A) : mass (renameBank f bank) = mass bank := by
  simp [mass,relabelEntry,List.length_flatMap,List.map_map,Function.comp_def]

include hf in
private theorem run_relabel (fuel : Nat) (bank : Bank V A) :
    run fuel (renameBank f bank) = renameBank f (run fuel bank) := by
  induction fuel generalizing bank with
  | zero => rfl
  | succ n ih =>
    unfold run
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,pass_relabel hf]
    exact ih _

include hf in
private theorem normalize_relabel (bank : Bank V A) :
    normalize (renameBank f bank) = renameBank f (normalize bank) := by
  simpa only [normalize,mass_relabel] using run_relabel hf (mass bank) bank

private abbrev renameIndex (f : V → W) (i : SmallIndex V) : SmallIndex W :=
  (i.1.map f,i.2.1.map f,i.2.2.map f)

omit [DecidableEq A] [DecidableEq V] [DecidableEq W] in
private theorem product_relabel {X Y S T : Type*} (p : X → Y) (q : S → T) (xs : List X) (ys : List S) :
    (xs.map p).product (ys.map q) = (xs.product ys).map (Prod.map p q) := by
  simp [List.product,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]

omit [DecidableEq A] [DecidableEq V] [DecidableEq W] in
private theorem indices_relabel (vars : List V) :
    indices (vars.map f) = (indices vars).map (renameIndex f) := by
  have h : optionVars (vars.map f) = (optionVars vars).map (Option.map f) := by
    simp [optionVars,List.map_map,Function.comp_def]
  rw [indices, h, product_relabel,product_relabel]
  rfl

omit [DecidableEq A] [DecidableEq V] [DecidableEq W] in
private theorem smallVars_relabel (i : SmallIndex V) :
    smallVars (renameIndex f i) = (smallVars i).map f := by
  simp [smallVars,Option.toList_map]

omit [DecidableEq A] [DecidableEq V] [DecidableEq W] in
private theorem tagged_relabel (x : Option V) (a : A) :
    tagged (x.map f) a = renameRow f (tagged x a) := by
  cases x <;> rfl

omit [DecidableEq A] [DecidableEq V] [DecidableEq W] in
private theorem smallRow_relabel (i : SmallIndex V) (a : A × A × A) :
    smallRow (renameIndex f i) a = renameRow f (smallRow i a) := by
  simp [smallRow,tagged_relabel]

include hf in
private theorem smallEntry_relabel (alphabet : List A) (i : SmallIndex V) :
    smallEntry alphabet (renameIndex f i) = relabelEntry f (smallEntry alphabet i) := by
  simp [smallEntry,relabelEntry,smallVars_relabel,smallRow_relabel,List.filter_map,List.map_map,
    Function.comp_def,agree_relabel hf]

include hf in
private theorem augment_relabel (alphabet : List A) (vars : List V) (bank : Bank V A) :
    augment alphabet (vars.map f) (renameBank f bank) = renameBank f (augment alphabet vars bank) := by
  simp [augment,indices_relabel,List.map_map,Function.comp_def,smallEntry_relabel hf]

omit [DecidableEq A] [DecidableEq V] [DecidableEq W] in
private theorem attachDomains_relabel (domains : DomainList V A) (bank : Bank V A) :
    attachDomains (renameDomains f domains) (renameBank f bank) =
      renameBank f (attachDomains domains bank) := by
  simp [attachDomains,relabelEntry,unaryEntry,List.map_map,Function.comp_def]

include hf in
/-- Unary insertion, small-scope augmentation and every propagation pass
    commute with an injective relabel of the entire packed state. -/
theorem prepareDomains_relabel (alphabet : List A) (s : State V A) :
    prepareDomains alphabet (relabelState f s).1 (relabelState f s).2 =
      renameBank f (prepareDomains alphabet s.1 s.2) := by
  have hvars : (renameDomains f s.1).map Prod.fst = (s.1.map Prod.fst).map f := by
    simp [List.map_map,Function.comp_def]
  unfold prepareDomains normalizeWithSmall relabelState
  rw [hvars,attachDomains_relabel,augment_relabel hf,normalize_relabel hf]

include hf in
private theorem readDomain_relabel (alphabet : List A) (bank : Bank V A) (x : V) :
    readDomain alphabet (renameBank f bank) (f x) = readDomain alphabet bank x := by
  simp [readDomain,relabelEntry,List.any_map,Function.comp_def,Prod.ext_iff,hf.eq_iff]

include hf in
/-- The packed live domain lists preserve their order and value entries. -/
theorem readDomains_relabel (alphabet : List A) (vars : List V) (bank : Bank V A) :
    readDomains alphabet (vars.map f) (renameBank f bank) =
      renameDomains f (readDomains alphabet vars bank) := by
  simp [readDomains,List.map_map,Function.comp_def,readDomain_relabel hf]

include hf in
private theorem fitsChoice_relabel (p : V × A) (d : V × List A) :
    fitsChoice (Prod.map f id p) (Prod.map f id d) = fitsChoice p d := by
  simp [fitsChoice,hf.eq_iff]

include hf in
private theorem fitsChoices_relabel (choices : DomainList V A) (r : Row V A) :
    fitsChoices (renameDomains f choices) (renameRow f r) = fitsChoices choices r := by
  simp [fitsChoices,List.all_map,Function.comp_def,fitsChoice_relabel hf]

include hf in
private theorem supportsChoices_relabel (bank : Bank V A) (choices : DomainList V A) :
    supportsChoices (renameBank f bank) (renameDomains f choices) = supportsChoices bank choices := by
  simp [supportsChoices,relabelEntry,List.all_map,List.any_map,Function.comp_def,fitsChoices_relabel hf]

omit [DecidableEq A] in
include hf in
private theorem hasChoice_relabel (choices : DomainList V A) (x : V) :
    hasChoice (renameDomains f choices) (f x) = hasChoice choices x := by
  simp [hasChoice,List.any_map,Function.comp_def,hf.eq_iff]

include hf in
/-- Greedy selection commutes with relabeling, including failure and the
    order in which the already chosen variables are retained. -/
theorem selectComponents_relabel (components : List A → List (List A)) (bank : Bank V A)
    (domains chosen : DomainList V A) :
    selectComponents components (renameBank f bank) (renameDomains f domains) (renameDomains f chosen) =
      (selectComponents components bank domains chosen).map (renameDomains f) := by
  induction domains generalizing chosen with
  | nil =>
    simp only [List.map_nil,selectComponents,supportsChoices_relabel hf]
    cases supportsChoices bank chosen <;> rfl
  | cons d rest ih =>
    obtain ⟨x,l⟩ := d
    have htest (c : List A) :
        supportsChoices (renameBank f bank) ((f x,c) :: renameDomains f chosen) =
          supportsChoices bank ((x,c) :: chosen) :=
      supportsChoices_relabel hf bank ((x,c) :: chosen)
    simp only [List.map_cons,Prod.map_fst,Prod.map_snd,id_eq,selectComponents,
      hasChoice_relabel hf,htest]
    by_cases h : hasChoice chosen x = true
    · simpa only [h,ite_true] using ih chosen
    cases hc : (components l).find? (fun c => supportsChoices bank ((x,c) :: chosen)) with
    | none => simp [h]
    | some c =>
      simp [h]
      exact ih ((x,c) :: chosen)

include hf in
theorem allows_relabel (domains : DomainList V A) (p : V × A) :
    allows (renameDomains f domains) (Prod.map f id p) = allows domains p := by
  simp [allows,List.any_map,Function.comp_def,hf.eq_iff]

include hf in
theorem restrictBank_relabel (domains : DomainList V A) (bank : Bank V A) :
    restrictBank (renameDomains f domains) (renameBank f bank) =
      renameBank f (restrictBank domains bank) := by
  simp [restrictBank,relabelEntry,List.map_map,List.filter_map,List.all_map,Function.comp_def,allows_relabel hf]

omit [DecidableEq A] in
include hf in
private theorem keeps_relabel (keep : List V) (x : V) : keeps (keep.map f) (f x) = keeps keep x := by
  simp [keeps,List.any_map,Function.comp_def,hf.eq_iff]

omit [DecidableEq A] in
include hf in
theorem projectBank_relabel (keep : List V) (bank : Bank V A) :
    projectBank (keep.map f) (renameBank f bank) = renameBank f (projectBank keep bank) := by
  simp [projectBank,relabelEntry,List.map_map,List.filter_map,Function.comp_def,keeps_relabel hf]

end NspFormalization.FiniteCSPPackedLists
