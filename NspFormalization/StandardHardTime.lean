import NspFormalization.StandardHardSource
import NspFormalization.StandardCertificateTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

namespace NspFormalization.StandardHardTime

open Cslib.Logic.PL Cslib.Complexity Cslib.Encoding Turing.MultiTapeTM
open ComputableInPolyTime StandardHardSource

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable [Finite S] [∀ s t, Finite (A.Colour s t)]

private theorem succ_time : ComputableInPolyTime (fun n : Nat => n+1) encNat encNat := by
  fun_prop

private theorem graphPairs_time : ComputableInPolyTime graphPairs encGraph
    (encList (encProd encNat encNat)) := by
  unfold graphPairs
  apply flatMapWithInput (encGraph_vertices_polyTime (id' (encIn := encGraph)))
  have hG := fst encGraph encNat
  have hu := snd encGraph encNat
  have hv := encGraph_vertices_polyTime hG
  have hf : ComputableInPolyTime (fun p : Graph × Nat => p.1.vertices.filter (p.1.adjBool p.2))
      (encProd encGraph encNat) (encList encNat) := by
    apply filterWithInput hv
    have h := fst (encProd encGraph encNat) encNat
    exact Graph.computableInPolyTime_adjBool_comp h.fst' h.snd' (snd _ _)
  exact mapWith id' hu hf

private noncomputable def encC := encConstraint (StandardNetwork.encRel A) encNat

private theorem domainEdge_time (s t : S) (L : A.Colour s t → Bool) :
    ComputableInPolyTime (fun n : Nat => (⟨.inr ⟨s,t,L⟩,[0,n+1]⟩ : Constraint (StandardNetwork.Rel A) Nat))
      encNat (encC (A := A)) := by
  unfold encC
  apply encConstraint_mk_polyTime (encRel := StandardNetwork.encRel A) (encV := encNat)
    (r := fun _ : Nat => (.inr ⟨s,t,L⟩ : StandardNetwork.Rel A)) (const _)
  exact (cons encNat).comp ((const 0).prod ((cons encNat).comp (succ_time.prod (const []))))

private theorem diffEdge_time (t : S) (M : A.Colour t t → Bool) :
    ComputableInPolyTime (fun e : Nat × Nat => (⟨.inr ⟨t,t,M⟩,[e.1+1,e.2+1]⟩ : Constraint (StandardNetwork.Rel A) Nat))
      (encProd encNat encNat) (encC (A := A)) := by
  unfold encC
  apply encConstraint_mk_polyTime (encRel := StandardNetwork.encRel A) (encV := encNat)
    (r := fun _ : Nat × Nat => (.inr ⟨t,t,M⟩ : StandardNetwork.Rel A)) (const _)
  exact (cons encNat).comp ((succ_time.comp (fst encNat encNat)).prod
    ((cons encNat).comp ((succ_time.comp (snd encNat encNat)).prod (const []))))

theorem graphCompile_time (s t : S) (L : A.Colour s t → Bool) (M : A.Colour t t → Bool) :
    ComputableInPolyTime (graphCompile s t L M) encGraph (StandardNetwork.encoding A) := by
  unfold graphCompile
  exact (cons (encC (A := A))).comp ((const ⟨.inl s,[0]⟩).prod
    (listAppend' ((map (domainEdge_time s t L)).comp (encGraph_vertices_polyTime (id' (encIn := encGraph))))
      ((map (diffEdge_time t M)).comp graphPairs_time)))

variable [DecidableEq S]

theorem graph_reducible {s t : S} {q : Nat} (D : MixedFiniteFibres.Section A s t q)
    (hh : (BinaryExtraction.full A).EdgeTransitive) :
    PolyTimeReducible encGraph (StandardNetwork.encoding A) (KColoring q) (StandardNetwork.problem A) := by
  classical
  let L : A.Colour s t → Bool := fun c => decide (D.domainList c)
  let M : A.Colour t t → Bool := fun c => decide (D.diffList c)
  exact ⟨graphCompile s t L M, graphCompile_time s t L M,
    fun G => (graphCompile_correct D hh L M (by simp [L]) (by simp [M]) G)⟩

theorem colouring_hard (h : MixedFiniteFibres.HasColouringObstruction A)
    (hh : (BinaryExtraction.full A).EdgeTransitive) :
    NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A) := by
  obtain ⟨s,t,q,hq,⟨D⟩⟩ := h
  exact (KColoring_npHard hq).trans (graph_reducible D hh)

theorem colouring_complete (h : MixedFiniteFibres.HasColouringObstruction A)
    (hh : (BinaryExtraction.full A).EdgeTransitive)
    (hn : ∀ J : S → Type v, TriangleNormal A J) :
    NPComplete (StandardNetwork.encoding A) (StandardNetwork.problem A) :=
  ⟨StandardCertificateTime.mem_NP A hn, colouring_hard h hh⟩

end NspFormalization.StandardHardTime
