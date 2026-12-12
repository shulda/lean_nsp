import NspFormalization.FiniteCSPPackedMaroti
import NspFormalization.FiniteCSPPackedNaturality

namespace NspFormalization.FiniteCSPPackedMaroti

open FiniteCSPPackedLists

variable {A V W : Type} [DecidableEq V] [DecidableEq W] [DecidableEq A]
variable {g : V → W} (hg : Function.Injective g) (f : A → A → A)

private abbrev renameRow (g : V → W) (r : Row V A) : Row W A :=
  r.map (Prod.map g id)

private abbrev renameDomains (g : V → W) (domains : DomainList V A) : DomainList W A :=
  domains.map (Prod.map g id)

omit [DecidableEq A] in
include hg in
private theorem translatedRow_relabel (anchor row : Row V A) :
    translatedRow f (renameRow g anchor) (renameRow g row) =
      renameRow (Prod.map g id) (translatedRow f anchor row) := by
  simp [translatedRow,List.flatMap_map,List.map_flatMap,List.filter_map,List.map_map,Function.comp_def,hg.eq_iff]

omit [DecidableEq A] in
include hg in
private theorem anchoredScope_relabel (xs : List V) (anchor : Row V A) :
    anchoredScope (xs.map g) (renameRow g anchor) = (anchoredScope xs anchor).map (Prod.map g id) := by
  simp [anchoredScope,List.filterMap_map,List.map_filterMap,List.find?_map,hg.eq_iff]

omit [DecidableEq A] in
include hg in
private theorem rowEntry_relabel (e : Entry V A) (anchor : Row V A) :
    rowEntry f (relabelEntry g e) (renameRow g anchor) = relabelEntry (Prod.map g id) (rowEntry f e anchor) := by
  simp [rowEntry,relabelEntry,List.map_map,Function.comp_def,anchoredScope_relabel hg,translatedRow_relabel hg]

include hg in
private theorem rowEntries_relabel (domains : DomainList V A) (bank : Bank V A) :
    rowEntries f (renameDomains g domains) (bank.map (relabelEntry g)) =
      (rowEntries f domains bank).map (relabelEntry (Prod.map g id)) := by
  simp [rowEntries,List.flatMap_map,List.map_flatMap,Function.comp_def]
  apply congrArg (fun body => bank.flatMap body)
  funext e
  have he : (relabelEntry g e).2.filter (fun r => r.all (allows (renameDomains g domains))) =
      (e.2.filter fun r => r.all (allows domains)).map (renameRow g) := by
    simp [relabelEntry,List.filter_map,List.all_map,Function.comp_def,allows_relabel hg]
  simp [he,List.map_map,Function.comp_def,rowEntry_relabel hg]

omit [DecidableEq A] in
include hg in
private theorem pinEntries_relabel (domains : DomainList V A) (pin : Label V A) :
    pinEntries f (renameDomains g domains) (Prod.map g id pin) =
      (pinEntries f domains pin).map (relabelEntry (Prod.map g id)) := by
  simp [pinEntries,unaryEntry,relabelEntry,List.filter_map,List.flatMap_map,List.map_flatMap,
    List.map_map,Function.comp_def,hg.eq_iff]

include hg in
/-- The executable bank compiler commutes with every injective relabelling. -/
theorem pinnedBank_relabel (domains : DomainList V A) (bank : Bank V A) (pin : Label V A) :
    pinnedBank f (renameDomains g domains) (bank.map (relabelEntry g)) (Prod.map g id pin) =
      (pinnedBank f domains bank pin).map (relabelEntry (Prod.map g id)) := by
  simp only [pinnedBank,rowEntries_relabel hg,pinEntries_relabel hg,List.map_append]

omit [DecidableEq V] [DecidableEq W] in
/-- Padding and domain images use only values, so every label map commutes with them. -/
theorem paddedDomainList_relabel (alphabet : List A) (fallback : A) (domains : DomainList V A) :
    paddedDomainList f alphabet fallback (renameDomains g domains) =
      renameDomains (Prod.map g id) (paddedDomainList f alphabet fallback domains) := by
  simp [paddedDomainList,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]

include hg in
/-- The complete pinned test transports along the product of the label map and the identity on values. -/
theorem pinnedState_relabel (alphabet : List A) (fallback : A) (s : State V A) (pin : V × A) :
    (paddedDomainList f alphabet fallback (relabelState g s).1,
      pinnedBank f (relabelState g s).1 (relabelState g s).2 (Prod.map g id pin)) =
    relabelState (Prod.map g id) (paddedDomainList f alphabet fallback s.1, pinnedBank f s.1 s.2 pin) := by
  exact Prod.ext (paddedDomainList_relabel (g := g) f alphabet fallback s.1)
    (pinnedBank_relabel hg f s.1 s.2 pin)

end NspFormalization.FiniteCSPPackedMaroti
