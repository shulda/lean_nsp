import NspFormalization.StandardNativeAssemblyJ
import NspFormalization.FiniteProductCorner

namespace NspFormalization.StandardNativeProductCorner

open StandardIndexEncoding StandardRowQueries StandardHierarchyPrefix
open StandardNativeRowReadout StandardNativeRowSemantics StandardNativeRowFamily
open StandardParentQueries (Values)
open StandardIndexedCertificate (varOf var_finite)
open StandardRowStateSize (ChildState)
open HierarchicalProjectionReadout BinaryExtraction Cslib.Complexity
open RowSearch

universe v
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X}

abbrev Comparison (I : Packet A) := Sigma (RowVar I) × Sigma (RowVar I)

def factor {I : Packet A} (c : Comparison I) : Nat := display (tag I c.1).2

/-- All demanded comparisons are between actual occurrences, so retained
    comparisons can be compiled as binary lists over the same variables. -/
noncomputable def demands (I : Packet A) (o : Nat → List Nat) : List (Comparison I) := by
  classical
  let vs := Classical.choose (var_finite (I.1 ++ I.2))
  exact (vs.flatMap fun i => vs.map (i,·)).filter fun c =>
    decide (factor c ∈ displays I ∧ factor c = display (tag I c.2).2 ∧
      RowSearch.Before (o (factor c)) (child (tag I c.1).2) (child (tag I c.2).2))

theorem mem_demands {I : Packet A} {o : Nat → List Nat} (c : Comparison I) :
    c ∈ demands I o ↔ factor c ∈ displays I ∧ factor c = display (tag I c.2).2 ∧
      RowSearch.Before (o (factor c)) (child (tag I c.1).2) (child (tag I c.2).2) := by
  classical
  have covers (i : Sigma (RowVar I)) := Classical.choose_spec (var_finite (I.1 ++ I.2)) i
  have hm : c ∈ (Classical.choose (var_finite (I.1 ++ I.2))).flatMap
      (fun i => (Classical.choose (var_finite (I.1 ++ I.2))).map (i,·)) :=
    List.mem_flatMap.mpr ⟨c.1,covers _,List.mem_map.mpr ⟨c.2,covers _,rfl⟩⟩
  simp [demands,hm]

variable [DecidableEq S] [Finite S] [∀ s t, Finite (A.Colour s t)] [∀ s, Countable (X s)]
variable {hom : ∀ F : S → Type v, ExtendsFiniteIsomorphisms A F}
variable {normal : ∀ F : S → Type v, TriangleNormal A F}
variable {nonhard : ¬ NPHard (StandardNetwork.encoding A) (StandardNetwork.problem A)}
variable (H : Hierarchy hom normal nonhard) (p : Level (A := A))
variable {n : Nat} (ls : Fin n → Level (A := A)) (I : Packet A)

noncomputable def holds (g : Values X) (c : Comparison I) : Prop :=
  signAt H p I g (factor c) (child (tag I c.1).2) (child (tag I c.2).2) = .lt

theorem realizes_iff (o : Nat → List Nat) (ho : (assembly H p ls I).Valid o) (g : Values X) :
    (assembly H p ls I).Realizes g o ↔ ∀ c ∈ demands I o, holds H p I g c := by
  constructor
  · intro h c hc
    obtain ⟨hd,_,hxy⟩ := (mem_demands c).mp hc
    exact h _ hd _ _ hxy
  · intro h d hd x y hxy
    have hx := ((ho d hd).2 x).mp hxy.members.1
    have hy := ((ho d hd).2 y).mp hxy.members.2
    obtain ⟨_,a,ha,had,hax⟩ := (active_iff I d x).mp hx
    obtain ⟨_,b,hb,hbd,hby⟩ := (active_iff I d y).mp hy
    let c : Comparison I := (⟨a.1,varOf _ a.1 a.2 ha⟩,⟨b.1,varOf _ b.1 b.2 hb⟩)
    have hc : c ∈ demands I o := (mem_demands c).mpr (by
      change display a.2 ∈ displays I ∧ display a.2 = display b.2 ∧
        RowSearch.Before (o (display a.2)) (child a.2) (child b.2)
      rw [had,hbd,hax,hby]
      exact ⟨hd,rfl,hxy⟩)
    have h' := h c hc
    change signAt H p I g (display a.2) (child a.2) (child b.2) = .lt at h'
    change signAt H p I g d x y = .lt
    simpa only [had,hax,hby] using h'

/-- The extra comparison, as a literal list on the existing child variables. -/
def comparisonList (c : Comparison I) : BinaryConstraint A (RowVar I) where
  s := c.1.1
  t := c.2.1
  left := c.1.2
  right := c.2.2
  allowed b := ∃ x : X c.1.1, ∃ y : X c.2.1,
    A.colour c.1.1 c.2.1 x y = b ∧ ∃ k : Component H p, H.Oriented (atRank H p k) x y

variable [Finite H.RootType] [∀ k, Finite (H.ProperType k)]
variable (P : Packet A) (hp : valid (n+1) (P.1 ++ P.2) = true) (extra : Input A)
variable (hc : valid n (StandardParentQueries.relaxed (levelScope H p) P ++ extra) = true)
variable (he : ∀ a ∈ tags extra, a ∈ tags (StandardParentQueries.original P))
variable (hs : ChildState (StandardDisplayPacket.compile (levelScope H p) (levelComponent H p) P extra) I)

include hp hc he hs in
theorem comparisonList_exact (o : Nat → List Nat) (ho : (assembly H p ls I).Valid o)
    (g : Values X) (hg : Base H p ls I g) (c : Comparison I) (hdem : c ∈ demands I o) :
    (comparisonList H p I c).Holds (values I g) ↔ holds H p I g c := by
  obtain ⟨hd,hab,hxy⟩ := (mem_demands c).mp hdem
  let a := tag I c.1
  let b := tag I c.2
  have hx : child a.2 ∈ active I (factor c) := ((ho _ hd).2 _).mp hxy.members.1
  obtain ⟨R,hR⟩ := base_read H p ls I P hp extra hc he hs g hg _ _ hx
  have hs' := signAt_lt H p I g (factor c) R hR a b (tag_mem I c.1) (tag_mem I c.2) rfl hab.symm
  have ha := R.domain a (tag_mem I c.1) rfl
  have hb := R.domain b (tag_mem I c.2) hab.symm
  constructor
  · rintro ⟨x,y,hcol,k,hk⟩
    have hreal := (H.oriented_fine hcol).mp hk
    have hke := ((chart_oriented_iff H p ha hb).mp hreal).1
    exact hs'.mpr (hke ▸ hreal)
  · intro h
    exact ⟨g a.1 a.2,g b.1 b.2,rfl,R.k,hs'.mp h⟩

include hp hc he hs in
theorem augmented_network_exact (o : Nat → List Nat) (ho : (assembly H p ls I).Valid o)
    (hv : valid (n+2) (I.1 ++ I.2) = true)
    (pre : List (Comparison I)) (hpre : pre ⊆ demands I o) (g : Values X) :
    (∀ b ∈ StandardNativeAssemblyJ.constraints H p ls I o ++ pre.map (comparisonList H p I),
      b.Holds (values I g)) ↔ (assembly H p ls I).J o g ∧ ∀ c ∈ pre, holds H p I g c := by
  constructor
  · intro h
    have hg := (StandardNativeAssemblyJ.exact H p ls I P hp extra hc he hs o hv g).mp
      (fun b hb => h b (List.mem_append_left _ hb))
    exact ⟨hg,fun c hcm => (comparisonList_exact H p ls I P hp extra hc he hs o ho g hg.1 c (hpre hcm)).mp
      (h _ (List.mem_append_right _ (List.mem_map.mpr ⟨c,hcm,rfl⟩)))⟩
  · rintro ⟨hg,hpre'⟩ b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact (StandardNativeAssemblyJ.exact H p ls I P hp extra hc he hs o hv g).mpr hg b hb
    · obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb
      exact (comparisonList_exact H p ls I P hp extra hc he hs o ho g hg.1 c (hpre hcm)).mpr (hpre' c hcm)

include hp hc he hs in
/-- A failed native product isolates incompatible strict comparisons in
    two actual displays, retaining the other comparisons of the minimal failed set. -/
theorem failure (o : Nat → List Nat) (ho : (assembly H p ls I).Valid o)
    (hv : valid (n+2) (I.1 ++ I.2) = true)
    (hbase : ∃ g, (assembly H p ls I).base g)
    (hbad : ¬ (assembly H p ls I).ProductRule o) :
    ∃ pre : List (Comparison I), ∃ c ∈ demands I o, ∃ d ∈ demands I o,
      pre ⊆ demands I o ∧ factor c ≠ factor d ∧
      let F := StandardNativeAssemblyJ.constraints H p ls I o ++ pre.map (comparisonList H p I)
      let Sat := fun g : Values X => ∀ b ∈ F, b.Holds (values I g)
      (∃ g, Sat g ∧ holds H p I g c) ∧ (∃ g, Sat g ∧ holds H p I g d) ∧
      ¬ ∃ g, Sat g ∧ holds H p I g c ∧ holds H p I g d := by
  classical
  rw [Assembly.ProductRule,not_imp] at hbad
  have hj : ∃ g, (assembly H p ls I).J o g := by
    cases e : displays I with
    | nil =>
      obtain ⟨g,hg⟩ := hbase
      exact ⟨g,hg,fun d hd => by simp [assembly,e] at hd,
        fun d hd => by simp [assembly,e] at hd⟩
    | cons d ds =>
      have hd : d ∈ displays I := by rw [e]; exact List.mem_cons_self
      obtain ⟨g,hg,_⟩ := hbad.1 d hd
      exact ⟨g,hg⟩
  have hfactor (c : Comparison I) (hcm : c ∈ demands I o) :
      ∃ g, (assembly H p ls I).J o g ∧
        ∀ d ∈ demands I o, factor d = factor c → holds H p I g d := by
    obtain ⟨g,hg,hr⟩ := hbad.1 (factor c) ((mem_demands c).mp hcm).1
    refine ⟨g,hg,?_⟩
    intro d hdm hdc
    have hb := ((mem_demands d).mp hdm).2.2
    rw [hdc] at hb
    have hh := hr _ _ hb
    change signAt H p I g (factor c) (child (tag I d.1).2) (child (tag I d.2).2) = .lt at hh
    simpa only [holds,hdc] using hh
  obtain ⟨pre,c,hcm,d,hdm,hpre,hne,hleft,hright,hno⟩ :=
    failed_product_corner factor ((assembly H p ls I).J o) (holds H p I)
      (demands I o) hj hfactor (fun ⟨g,hg,hh⟩ => hbad.2 ⟨g,hg,(realizes_iff H p ls I o ho g).mpr hh⟩)
  let eqv := augmented_network_exact H p ls I P hp extra hc he hs o ho hv pre hpre
  refine ⟨pre,c,hcm,d,hdm,hpre,hne,?_,?_,?_⟩
  · obtain ⟨g,hg,hp',h⟩ := hleft
    exact ⟨g,(eqv g).mpr ⟨hg,hp'⟩,h⟩
  · obtain ⟨g,hg,hp',h⟩ := hright
    exact ⟨g,(eqv g).mpr ⟨hg,hp'⟩,h⟩
  · rintro ⟨g,hg,h₁,h₂⟩
    obtain ⟨hj,hp'⟩ := (eqv g).mp hg
    exact hno ⟨g,hj,hp',h₁,h₂⟩

end NspFormalization.StandardNativeProductCorner
