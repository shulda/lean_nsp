import NspFormalization.FiniteCSPPackedListsRestrict

namespace NspFormalization.FiniteCSPPackedLists

abbrev State (V A : Type*) := DomainList V A × Bank V A

variable {V W A : Type*}

def relabelEntry (f : V → W) (e : Entry V A) : Entry W A :=
  (e.1.map f, e.2.map (List.map (Prod.map f id)))

/-- Rename only the variable coordinates, including each graph entry of each row. -/
def relabelState (f : V → W) (s : State V A) : State W A :=
  (s.1.map (Prod.map f id), s.2.map (relabelEntry f))

section Composition

variable {A U V W : Type*}

@[simp] theorem relabelEntry_comp (g : V → W) (f : U → V) (e : Entry U A) :
    relabelEntry g (relabelEntry f e) = relabelEntry (g ∘ f) e := by
  simp [relabelEntry, List.map_map, Function.comp_def]

@[simp] theorem relabelState_comp (g : V → W) (f : U → V) (s : State U A) :
    relabelState g (relabelState f s) = relabelState (g ∘ f) s := by
  simp [relabelState, List.map_map, Function.comp_def]

theorem relabel_attachDomains (f : V → W) (domains : DomainList V A) (bank : Bank V A) :
    (attachDomains domains bank).map (relabelEntry f) =
      attachDomains (domains.map (Prod.map f id)) (bank.map (relabelEntry f)) := by
  simp [attachDomains, List.map_append, List.map_map, relabelEntry, unaryEntry, Function.comp_def]

end Composition

section RelabelRestrictions

variable [DecidableEq A] [DecidableEq V] [DecidableEq W]
variable {f : V → W} (hf : Function.Injective f)

include hf in
theorem allows_relabel (domains : DomainList V A) (p : V × A) :
    allows (domains.map (Prod.map f id)) (Prod.map f id p) = allows domains p := by
  simp [allows, List.any_map, Function.comp_def, hf.eq_iff]

include hf in
theorem restrictBank_relabel (domains : DomainList V A) (bank : Bank V A) :
    restrictBank (domains.map (Prod.map f id)) (bank.map (relabelEntry f)) =
      (restrictBank domains bank).map (relabelEntry f) := by
  simp [restrictBank, relabelEntry, List.map_map, List.filter_map, List.all_map, Function.comp_def,
    allows_relabel hf]

end RelabelRestrictions

section RelabelEmbeddings

variable {A V W : Type} [DecidableEq A] [DecidableEq V] [DecidableEq W]

theorem relabel_allows (f : V ↪ W) (domains : DomainList V A) (p : V × A) :
    allows (domains.map (Prod.map f id)) (Prod.map f id p) = allows domains p :=
  allows_relabel f.injective domains p

theorem relabel_restrictBank (f : V ↪ W) (domains : DomainList V A) (bank : Bank V A) :
    (restrictBank domains bank).map (relabelEntry f) =
      restrictBank (domains.map (Prod.map f id)) (bank.map (relabelEntry f)) :=
  (restrictBank_relabel f.injective domains bank).symm

end RelabelEmbeddings

section Runtime

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime

variable {V W A : Type} (eV : V ↪ List Bool) (eW : W ↪ List Bool) (eA : A ↪ List Bool)

abbrev encState (eV : V ↪ List Bool) (eA : A ↪ List Bool) : State V A ↪ List Bool :=
  encProd (encDomainList eV eA) (encBank eV eA)

private theorem map_time {X Y : Type} (eX : X ↪ List Bool) (eY : Y ↪ List Bool) {f : X → Y}
    (hf : ComputableInPolyTime f eX eY) : ComputableInPolyTime (List.map f) (encList eX) (encList eY) :=
  mapWithInput id' (hf.comp (snd (encList eX) eX))

theorem relabelEntry_time {f : V → W} (hf : ComputableInPolyTime f eV eW) :
    ComputableInPolyTime (relabelEntry (A := A) f) (encEntry eV eA) (encEntry eW eA) := by
  let erV := encRow eV eA
  let erW := encRow eW eA
  have hpair : ComputableInPolyTime (Prod.map f (id : A → A)) (encProd eV eA) (encProd eW eA) :=
    (hf.comp (fst eV eA)).prod (snd eV eA)
  have hrows := map_time erV erW (map_time (encProd eV eA) (encProd eW eA) hpair)
  exact ((map_time eV eW hf).comp (fst (encList eV) (encList erV))).prod
    (hrows.comp (snd (encList eV) (encList erV)))

theorem relabelState_time {f : V → W} (hf : ComputableInPolyTime f eV eW) :
    ComputableInPolyTime (relabelState (A := A) f) (encState eV eA) (encState eW eA) := by
  let ed := encDomainList eV eA
  let eb := encBank eV eA
  have hd : ComputableInPolyTime (Prod.map f (id : List A → List A))
      (encProd eV (encList eA)) (encProd eW (encList eA)) :=
    (hf.comp (fst eV (encList eA))).prod (snd eV (encList eA))
  exact ((map_time _ _ hd).comp (fst ed eb)).prod
    ((map_time _ _ (relabelEntry_time eV eW eA hf)).comp (snd ed eb))

end Runtime

end NspFormalization.FiniteCSPPackedLists
