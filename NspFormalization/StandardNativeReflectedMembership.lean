import NspFormalization.StandardHierarchyPrefix
import NspFormalization.StandardNativeOrientedQueries

namespace NspFormalization.StandardNativeReflectedMembership

open StandardIndexEncoding
open StandardParentQueries (Values All Annotated native_iff)
open StandardHierarchyPrefix (all_relabel recover_relabel)
open StandardIndexedCertificate (Mask problem)
open Cslib.Logic.PL (Constraint)

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}
variable {d : Nat}

/-- Read the annotations of renamed occurrences on the original assigned values. -/
def MappedAnnotations (M : Mask A d) (f : Name → Name) (ts : List (Tag S)) (g : Values X) : Prop :=
  ∀ a ∈ ts, ∀ b ∈ ts, M a.1 b.1 (compareIndices d (f a.2).2 (f b.2).2)
    (A.colour a.1 b.1 (g a.1 a.2) (g b.1 b.2))

theorem annotation_exact (M : Mask A d) (f : Name → Name) (ts : List (Tag S)) (G : Input A)
    (htags : tags G = ts.map (fun a => (a.1,f a.2)))
    (g h : Values X) (hf : ∀ a ∈ ts, h a.1 (f a.2) = g a.1 a.2) :
    Annotated M h G ↔ MappedAnnotations M f ts g := by
  constructor
  · intro hm a ha b hb
    have H := hm (a.1,f a.2) (htags.symm ▸ List.mem_map.mpr ⟨a,ha,rfl⟩)
      (b.1,f b.2) (htags.symm ▸ List.mem_map.mpr ⟨b,hb,rfl⟩)
    simpa only [hf a ha,hf b hb] using H
  · intro hm a ha b hb
    rw [htags] at ha hb
    obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
    obtain ⟨b',hb',rfl⟩ := List.mem_map.mp hb
    simpa only [hf a' ha',hf b' hb'] using hm a' ha' b' hb'

variable [DecidableEq S] [∀ s, Nonempty (X s)]

/-- Identifier-preserving reindexing keeps the underlying assignment space.
    Its only effect on the mask is through the new pair annotations. -/
theorem relabel_exact (M : Mask A d) (F : Input A) (f : Name → Name)
    (hf : ∀ a, (f a).1 = a.1) {k : Nat} (hv : valid k F = true)
    (hv' : valid d (F.map (Constraint.relabel f)) = true) :
    F.map (Constraint.relabel f) ∈ problem M ↔
      Nonempty (Sigma X) ∧ ∃ g : Values X, MappedAnnotations M f (tags F) g ∧ All g F := by
  rw [native_iff M _ hv']
  have ht := StandardParentPartitionState.tags_relabel f F ((valid_iff _ _).mp hv).1
  constructor
  · rintro ⟨hn,h,hm,hl⟩
    let g : Values X := fun s a => h s (f a)
    exact ⟨hn,g,(annotation_exact M f (tags F) _ ht g h (fun _ _ => rfl)).mp hm,
      (all_relabel f g h F (fun _ _ => rfl)).mp hl⟩
  · rintro ⟨hn,g,hm,hl⟩
    let h : Values X := fun s a => g s (StandardHierarchyPrefix.recover F a)
    have he (a : Tag S) (ha : a ∈ tags F) : h a.1 (f a.2) = g a.1 a.2 := by
      change g a.1 (StandardHierarchyPrefix.recover F (f a.2)) = _
      rw [recover_relabel f hf F hv a ha]
    exact ⟨hn,h,(annotation_exact M f (tags F) _ ht g h he).mpr hm,(all_relabel f g h F he).mpr hl⟩

theorem relabel_congr (M : Mask A d) (F : Input A) (f e : Name → Name)
    (hf : ∀ a, (f a).1 = a.1) (he : ∀ a, (e a).1 = a.1)
    {k : Nat} (hv : valid k F = true)
    (hvf : valid d (F.map (Constraint.relabel f)) = true)
    (hve : valid d (F.map (Constraint.relabel e)) = true)
    (h : ∀ a ∈ tags F, ∀ b ∈ tags F,
      compareIndices d (f a.2).2 (f b.2).2 = compareIndices d (e a.2).2 (e b.2).2) :
    F.map (Constraint.relabel f) ∈ problem M ↔ F.map (Constraint.relabel e) ∈ problem M := by
  rw [relabel_exact M F f hf hv hvf,relabel_exact M F e he hv hve]
  have H (g : Values X) : MappedAnnotations M f (tags F) g ↔ MappedAnnotations M e (tags F) g := by
    constructor <;> intro hm a ha b hb
    · simpa only [h a ha b hb] using hm a ha b hb
    · simpa only [h a ha b hb] using hm a ha b hb
  simp only [H]

end NspFormalization.StandardNativeReflectedMembership
