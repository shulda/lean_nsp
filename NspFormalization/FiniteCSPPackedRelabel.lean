import NspFormalization.FiniteCSPPackedListsDomains

namespace NspFormalization.FiniteCSPPackedLists

abbrev State (V A : Type*) := DomainList V A × Bank V A

variable {V W A : Type*}

def relabelEntry (f : V → W) (e : Entry V A) : Entry W A :=
  (e.1.map f, e.2.map (List.map (Prod.map f id)))

/-- Rename only the variable coordinates, including each graph entry of each row. -/
def relabelState (f : V → W) (s : State V A) : State W A :=
  (s.1.map (Prod.map f id), s.2.map (relabelEntry f))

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
