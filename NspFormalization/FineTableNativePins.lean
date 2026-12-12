import NspFormalization.StandardCertificate
import NspFormalization.FiniteCSPWitnessSearch

namespace NspFormalization.FineTableNativePins

open Cslib.Complexity Cslib.Logic.PL
open FiniteCSPWitnessSearch (Respects search search_complete search_sound assignment)
open StandardNetwork (Atom atoms tags)
open StandardCertificate (Domain RawVar tag Passes raw)

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X}

abbrev Input (A : Palette.{0, v, 0} S X) := CSP (StandardNetwork.Rel A) Nat

/-- The occurrence records are taken from the input, so every pair pin
    uses already declared numerical names and their prescribed sorts. -/
abbrev Name (F : Input A) := {a : S × Nat // a ∈ tags (atoms F)}
abbrev Pair (F : Input A) := Name F × Name F
abbrev Pins (F : Input A) := FiniteCSPWitnessSearch.Pins (Pair F) (Domain A)

def pairs (F : Input A) : List (Pair F) :=
  (tags (atoms F)).attach.product (tags (atoms F)).attach

theorem mem_pairs (F : Input A) (p : Pair F) : p ∈ pairs F :=
  List.mem_product.mpr ⟨List.mem_attach _ _,List.mem_attach _ _⟩

abbrev RawPair (S : Type) := (S × Nat) × (S × Nat)
abbrev RawPins (A : Palette.{0, v, 0} S X) := FiniteCSPWitnessSearch.Pins (RawPair S) (Domain A)

def rawPair {F : Input A} (p : Pair F) : RawPair S := Prod.map Subtype.val Subtype.val p

def rawPairs (F : Input A) : List (RawPair S) := (tags (atoms F)).product (tags (atoms F))

theorem map_pairs (F : Input A) : (pairs F).map rawPair = rawPairs F := by
  let names := tags (atoms F)
  have he : (names.attach.map Subtype.val).product (names.attach.map Subtype.val) =
      (names.attach.product names.attach).map (Prod.map Subtype.val Subtype.val) := by
    simp [List.product,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]
  have hnames : names.attach.map Subtype.val = names := by
    simpa using (List.attach_map_val (l := names) (f := id))
  rw [hnames] at he
  exact he.symm

def rawKey (p : RawPair S) : RawVar := (p.1.2,p.2.2)
def key {F : Input A} (p : Pair F) : RawVar := rawKey (rawPair p)

def erasePins {F : Input A} (pins : Pins F) : RawPins A := pins.map (Prod.map rawPair id)

variable [DecidableEq S] [∀ s t, DecidableEq (A.Colour s t)]

/-- An attempted certificate value is a singleton list when it has the
    right tags. A dummy or a value with other tags gives an empty list. -/
def pinAtomRaw (p : RawPair S) (value : Domain A) : Atom A :=
  .edge p.1.1 p.2.1 (fun c => decide (tag A p.1.1 p.2.1 c = value)) p.1.2 p.2.2

def pinAtom {F : Input A} (p : Pair F) (value : Domain A) : Atom A := pinAtomRaw (rawPair p) value

def pinInputRaw (F : Input A) (pins : RawPins A) : Input A :=
  F ++ pins.map (fun p => (pinAtomRaw p.1 p.2).toConstraint)

def pinInput (F : Input A) (pins : Pins F) : Input A :=
  F ++ pins.map (fun p => (pinAtom p.1 p.2).toConstraint)

theorem pinInput_erase (F : Input A) (pins : Pins F) : pinInputRaw F (erasePins pins) = pinInput F pins := by
  simp [pinInputRaw,pinInput,erasePins,pinAtom,List.map_map,Function.comp_def]

theorem atoms_pinInput (F : Input A) (pins : Pins F) :
    atoms (pinInput F pins) = atoms F ++ pins.map (fun p => pinAtom p.1 p.2) := by
  simp [atoms,pinInput,List.filterMap_append,List.filterMap_map]

theorem mem_tags_pinInput (F : Input A) (pins : Pins F) (q : S × Nat) :
    q ∈ tags (atoms (pinInput F pins)) ↔ q ∈ tags (atoms F) := by
  rw [atoms_pinInput]
  change q ∈ (atoms F ++ pins.map (fun p => pinAtom p.1 p.2)).flatMap Atom.tags ↔ _
  rw [List.flatMap_append,List.mem_append]
  refine ⟨fun h => h.elim id (fun h => ?_),Or.inl⟩
  obtain ⟨a,ha,hq⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨p,value⟩,_,rfl⟩ := List.mem_map.mp ha
  have h : q = p.1.val ∨ q = p.2.val := by simpa [pinAtom,pinAtomRaw,rawPair,Atom.tags] using hq
  rcases h with rfl|rfl
  · exact p.1.property
  · exact p.2.property

theorem pinInput_valid (F : Input A) (pins : Pins F) (hv : StandardNetwork.valid F = true) :
    StandardNetwork.valid (pinInput F pins) = true := by
  obtain ⟨hw,hc⟩ := (StandardNetwork.valid_iff F).mp hv
  apply (StandardNetwork.valid_iff (pinInput F pins)).mpr
  constructor
  · intro c h
    rcases List.mem_append.mp h with h | h
    · exact hw c h
    · obtain ⟨⟨p,value⟩,_,rfl⟩ := List.mem_map.mp h
      rfl
  · intro s t n hs ht
    exact hc s t n ((mem_tags_pinInput F pins _).mp hs) ((mem_tags_pinInput F pins _).mp ht)

private def atomHolds (f : RawVar → Domain A) (a : Atom A) : Prop :=
  match a with
  | .guard _ _ => True
  | .edge s t L n m => ∃ c, f (n,m) = tag A s t c ∧ L c = true

theorem passes_pinInput (F : Input A) (pins : Pins F) (f : RawVar → Domain A) :
    Passes (atoms (pinInput F pins)) f ↔ Passes (atoms F) f ∧ ∀ p ∈ pins, f (key p.1) = p.2 := by
  let ht := mem_tags_pinInput F pins
  constructor
  · intro h
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
    · intro p hp q hq
      exact h.typed p ((ht p).mpr hp) q ((ht q).mpr hq)
    · intro p hp
      exact h.diagonal p ((ht p).mpr hp)
    · intro p hp q hq
      exact h.converse p ((ht p).mpr hp) q ((ht q).mpr hq)
    · intro p hp q hq r hr
      exact h.triangles p ((ht p).mpr hp) q ((ht q).mpr hq) r ((ht r).mpr hr)
    · intro s t L n m ha
      exact h.inputs s t L n m (by rw [atoms_pinInput]; exact List.mem_append_left _ ha)
    · rintro ⟨p,value⟩ hp
      have hm : pinAtom p value ∈ atoms (pinInput F pins) := by
        rw [atoms_pinInput]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨(p,value),hp,rfl⟩)
      obtain ⟨c,hc,hval⟩ := h.inputs p.1.val.1 p.2.val.1
        (fun c => decide (tag A p.1.val.1 p.2.val.1 c = value)) p.1.val.2 p.2.val.2 hm
      exact hc.trans (of_decide_eq_true hval)
  · rintro ⟨h,hpins⟩
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro p hp q hq
      exact h.typed p ((ht p).mp hp) q ((ht q).mp hq)
    · intro p hp
      exact h.diagonal p ((ht p).mp hp)
    · intro p hp q hq
      exact h.converse p ((ht p).mp hp) q ((ht q).mp hq)
    · intro p hp q hq r hr
      exact h.triangles p ((ht p).mp hp) q ((ht q).mp hq) r ((ht r).mp hr)
    · intro s t L n m ha
      rw [atoms_pinInput,List.mem_append] at ha
      rcases ha with ha | ha
      · exact h.inputs s t L n m ha
      · obtain ⟨⟨p,value⟩,hp,he⟩ := List.mem_map.mp ha
        change atomHolds f (.edge s t L n m)
        rw [← he]
        obtain ⟨c,hc⟩ := h.typed p.1.val p.1.property p.2.val p.2.property
        exact ⟨c,hc,decide_eq_true (hc.symm.trans (hpins (p,value) hp))⟩

/-- Querying the pinned native network is exactly asking for a certificate
    that extends those pair values. No relabeling identities are assumed. -/
theorem pin_query_iff (F : Input A) (pins : Pins F) [Nonempty (Sigma X)]
    (hv : StandardNetwork.valid F = true)
    (hn : ∀ J : S → Type v, TriangleNormal A J) :
    pinInput F pins ∈ StandardNetwork.problem A ↔
      ∃ f : RawVar → Domain A, (raw (atoms F)).eval (StandardCertificate.sem A) f = true ∧
        ∀ p ∈ pins, f (key p.1) = p.2 := by
  have hp := pinInput_valid F pins hv
  rw [StandardNetwork.problem_iff_valid,and_iff_right hp]
  rw [← StandardCertificate.raw_correct _ ((StandardNetwork.valid_iff _).mp hp).2 hn]
  change (∃ f : RawVar → Domain A,
    (raw (atoms (pinInput F pins))).eval (StandardCertificate.sem A) f = true) ↔ _
  simp only [StandardCertificate.raw_eval_iff,passes_pinInput]

end NspFormalization.FineTableNativePins
