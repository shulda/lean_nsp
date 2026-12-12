import NspFormalization.StandardFiniteBatchLeaf

namespace NspFormalization.StandardFiniteBatchLeafTime

open Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Logic.PL (CSP Constraint)
open BinaryExtraction StandardIndexEncoding
open StandardParentQueries (Packet encPacket)

universe v

variable {S : Type} {X : S → Type v} {A : Palette.{0, v, 0} S X}
variable {d m : Nat}

private theorem expandLabels_time (slot : Fin m → Fin d) :
    ComputableInPolyTime (fun a : List Nat => List.ofFn fun i : Fin m => a.getD (slot i).val 0)
      (encList encNat) (encList encNat) := by
  let el := encList encNat
  have hk : ComputableInPolyTime (fun k : Fin m => (slot k).val) (encFin m) encUnary := of_finite _
  have h := mapWithInput (encA := encFin m) (encIn := el)
    (f := fun a k => a.getD (slot k).val 0)
    (const (List.finRange m))
    (listGetDWithInput (fst el (encFin m)) (hk.comp (snd el (encFin m))) 0)
  simpa only [List.ofFn_eq_map] using h

private theorem expandName_time (slot : Fin m → Fin d) :
    ComputableInPolyTime (fun a : Name => (a.1, List.ofFn fun i : Fin m => a.2.getD (slot i).val 0))
      encName encName :=
  (fst encNat (encList encNat)).prod ((expandLabels_time slot).comp (snd encNat (encList encNat)))

variable [Finite S] [DecidableEq S] [∀ s t, Finite (A.Colour s t)]

/-- Once a candidate and its leaf oracle are fixed, forming the finite query
    takes polynomial bit-time in the input packet. -/
theorem leaf_time (slot : Fin m → Fin d) (query : CSP (StandardIndexedCertificate.Rel A m) Nat → Bool)
    (hquery : ComputableInPolyTime query (StandardIndexedCertificate.encoding A m) encBool) :
    ComputableInPolyTime (StandardFiniteBatchLeaf.leaf slot query) encPacket encBool := by
  let expand (a : Name) : Name := (a.1, List.ofFn fun i : Fin m => a.2.getD (slot i).val 0)
  have hname : ComputableInPolyTime expand encName encName := expandName_time slot
  have hF := StandardSearchRecursion.flat_time (A := A)
  have hexpand : ComputableInPolyTime (fun F : Input A => F.map (Constraint.relabel expand))
      (encInput A) (encInput A) := by
    apply ComputableInPolyTime.map
    exact encConstraint_mk_polyTime (encConstraint_rel_polyTime id')
      ((ComputableInPolyTime.map hname).comp (encConstraint_scope_polyTime id'))
  have hcompiled := (StandardIndexedCertificate.compile_time (A := A) m true).comp (hexpand.comp hF)
  have hvalid := (valid_time (A := A) d).comp hF
  exact (ite hvalid (hquery.comp hcompiled) (const false)).of_enc_eq (fun _ => rfl)

end NspFormalization.StandardFiniteBatchLeafTime
