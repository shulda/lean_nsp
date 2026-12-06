import NspFormalization.OrderedRankActions

namespace NspFormalization.CutSynchronization
open CutRigidity
universe u v w z k

variable {D : Type u} {A : Type v} {B : Type w} {G : Type z}
variable [LinearOrder D] [LinearOrder A] [LinearOrder B]
variable (act : Action G D) (tar : Action G A)

/-- A synchronization on the completed orders, with either orientation. -/
structure Transport where
  equiv : OpenCut D ≃ OpenCut A
  signed : StrictMono equiv ∨ StrictAnti equiv
  commutes : ∀ g L, equiv (OpenCut.map (act g) L) = OpenCut.map (tar g) (equiv L)

namespace Transport
variable {act tar}

def refl (act : Action G D) : Transport act act :=
  ⟨Equiv.refl _, Or.inl (fun _ _ h => h), fun _ _ => rfl⟩

/-- Reversal of the direction of a synchronization retains its orientation. -/
def symm (F : Transport act tar) : Transport tar act where
  equiv := F.equiv.symm
  signed := by
    rcases F.signed with h | h
    · left
      intro x y hxy
      by_contra hn
      have he := h.monotone (le_of_not_gt hn)
      simpa only [Equiv.apply_symm_apply] using (not_le_of_gt hxy) (by simpa only [Equiv.apply_symm_apply] using he)
    · right
      intro x y hxy
      by_contra hn
      have he := h.antitone (le_of_not_gt hn)
      exact (not_le_of_gt hxy) (by simpa only [Equiv.apply_symm_apply] using he)
  commutes := by
    intro g L
    apply F.equiv.injective
    rw [Equiv.apply_symm_apply, F.commutes, Equiv.apply_symm_apply]

/-- Synchronizations compose on their complete orders, not on the original
    point sets, which need not have identical images. -/
def trans {t : Action G B} (F : Transport act tar) (H : Transport tar t) : Transport act t where
  equiv := F.equiv.trans H.equiv
  signed := by
    rcases F.signed with h | h <;> rcases H.signed with j | j
    · exact Or.inl (fun _ _ a => j (h a))
    · exact Or.inr (fun _ _ a => j (h a))
    · exact Or.inr (fun _ _ a => j (h a))
    · exact Or.inl (fun _ _ a => j (h a))
  commutes := by
    intro g L
    change H.equiv (F.equiv (OpenCut.map (act g) L)) = _
    rw [F.commutes, H.commutes]
    rfl

section Points
variable [DenselyOrdered D] [NoMinOrder D]

/-- Restrict a completed synchronization to principal source cuts. -/
def pointMap (F : Transport act tar) (x : D) : OpenCut A := F.equiv (OpenCut.principal x)

theorem point_equivariant (F : Transport act tar) :
    Equivariant act (cutAction tar) F.pointMap := by
  intro g x
  change F.equiv (OpenCut.principal (act g x)) = OpenCut.map (tar g) (F.equiv (OpenCut.principal x))
  rw [← OpenCut.map_principal (act g) x, F.commutes]

theorem point_injective (F : Transport act tar) : Function.Injective F.pointMap :=
  F.equiv.injective.comp OpenCut.principal_strictMono.injective

theorem point_dense (F : Transport act tar) : DenseImage F.pointMap := by
  intro L U h
  rcases F.symm.signed with hm | hm
  · obtain ⟨x,hx,hy⟩ := OpenCut.principal_dense (hm h)
    -- An increasing inverse reflects strict inequalities through the forward map.
    have cmp (p q : OpenCut D) (hpq : p < q) : F.equiv p < F.equiv q := by
      by_contra hn
      have ht := hm.monotone (le_of_not_gt hn)
      exact (not_le_of_gt hpq) (by simpa only [symm, Equiv.symm_apply_apply] using ht)
    exact ⟨x, by simpa only [pointMap, symm, Equiv.apply_symm_apply] using cmp _ _ hx,
      by simpa only [pointMap, symm, Equiv.apply_symm_apply] using cmp _ _ hy⟩
  · obtain ⟨x,hx,hy⟩ := OpenCut.principal_dense (hm h)
    have cmp (p q : OpenCut D) (hpq : p < q) : F.equiv q < F.equiv p := by
      by_contra hn
      have ht := hm.antitone (le_of_not_gt hn)
      exact (not_le_of_gt hpq) (by simpa only [symm, Equiv.symm_apply_apply] using ht)
    exact ⟨x, by simpa only [pointMap, symm, Equiv.apply_symm_apply] using cmp _ _ hy,
      by simpa only [pointMap, symm, Equiv.apply_symm_apply] using cmp _ _ hx⟩

end Points
end Transport

section Extend
variable [DenselyOrdered D] [NoMinOrder D] [NoMaxOrder D]
variable [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A]

/-- Every dense signed point map extends, equivariantly and with its exact
    principal readout. The decreasing case uses the open-cut duality. -/
theorem extend (f : D → OpenCut A) (he : Equivariant act (cutAction tar) f)
    (hd : DenseImage f) (hs : StrictMono f ∨ StrictAnti f) :
    ∃ F : Transport act tar, F.pointMap = f := by
  rcases hs with hm | hm
  · let e : DenseCutEmbedding D A := ⟨f,hm,hd⟩
    let F : Transport act tar := {
      equiv := e.completionIso.toEquiv
      signed := Or.inl e.completionIso.strictMono
      commutes := fun g L => e.extend_equivariant (act g) (tar g) (he g) L }
    exact ⟨F,funext (fun x => e.extend_principal x)⟩
  · let e : DenseCutEmbedding Dᵒᵈ A := {
      toFun := fun d => f (OrderDual.ofDual d)
      strictMono := fun _ _ h => hm h
      dense := fun L U h => by
        obtain ⟨x,hx,hy⟩ := hd L U h
        exact ⟨OrderDual.toDual x,hx,hy⟩ }
    let F : Transport act tar := {
      equiv := (DenseCutEmbedding.antiCompletionIso f hm hd).toEquiv
      signed := Or.inr (DenseCutEmbedding.antiCompletionIso f hm hd).strictMono
      commutes := by
        intro g L
        change e.extend (OpenCut.reverse (OpenCut.map (act g) L)) = OpenCut.map (tar g) (e.extend (OpenCut.reverse L))
        rw [OpenCut.reverse_map]
        exact e.extend_equivariant (act g).dual (tar g) (he g) (OpenCut.reverse L) }
    exact ⟨F,funext (fun x => DenseCutEmbedding.antiCompletionIso_principal f hm hd x)⟩

/-- Synchronization can be defined without choosing an orientation. -/
def Synchronized : Prop := ∃ f : D → OpenCut A, Equivariant act (cutAction tar) f

/-- Existence of an equivariant point map and of a completed transport
    coincide for the primitive transitive coordinate actions. -/
theorem synchronized_iff_transport [Nonempty D]
    (hp : Primitive act) (hu : UniqueOrder act) (tt : Transitive tar) (tp : Primitive tar) :
    Synchronized act tar ↔ Nonempty (Transport act tar) := by
  constructor
  · rintro ⟨f,he⟩
    have hi := injective_cut_of_primitive act tar hp tt f he
    have hd := dense_cut_of_primitive act tar tp f he
    obtain ⟨F,_⟩ := extend act tar f he hd (monotone_or_antitone act (cutAction tar) hu f hi he)
    exact ⟨F⟩
  · rintro ⟨F⟩
    exact ⟨F.pointMap,F.point_equivariant⟩

end Extend

/-- A completed transport is determined by its readout on the principal cuts. -/
theorem transport_ext [DenselyOrdered D] [NoMinOrder D]
    (F H : Transport act tar) (h : F.pointMap = H.pointMap) : F.equiv = H.equiv := by
  classical
  have agree (x : D) : F.equiv (OpenCut.principal x) = H.equiv (OpenCut.principal x) := congrFun h x
  have mono_unique (F H : Transport act tar) (mf : StrictMono F.equiv) (mh : StrictMono H.equiv)
      (agree : ∀ x : D, F.equiv (OpenCut.principal x) = H.equiv (OpenCut.principal x))
      (L : OpenCut D) : ¬ F.equiv L < H.equiv L := by
    intro hlt
    obtain ⟨M,hM⟩ := F.equiv.surjective (H.equiv L)
    have hLM := mf.lt_iff_lt.mp (hlt.trans_eq hM.symm)
    obtain ⟨x,hx,hy⟩ := OpenCut.principal_dense hLM
    exact lt_asymm (mh hx) (by rw [← agree x, ← hM]; exact mf hy)
  have anti_unique (F H : Transport act tar) (mf : StrictAnti F.equiv) (mh : StrictAnti H.equiv)
      (agree : ∀ x : D, F.equiv (OpenCut.principal x) = H.equiv (OpenCut.principal x))
      (L : OpenCut D) : ¬ F.equiv L < H.equiv L := by
    intro hlt
    obtain ⟨M,hM⟩ := F.equiv.surjective (H.equiv L)
    have hML : M < L := by
      by_contra hn
      exact (not_le_of_gt hlt) (by rw [← hM]; exact mf.antitone (le_of_not_gt hn))
    obtain ⟨x,hx,hy⟩ := OpenCut.principal_dense hML
    exact lt_asymm (mh hy) (by rw [← agree x, ← hM]; exact mf hx)
  have opp (F H : Transport act tar) (mf : StrictMono F.equiv) (mh : StrictAnti H.equiv)
      (agree : ∀ x : D, F.equiv (OpenCut.principal x) = H.equiv (OpenCut.principal x))
      (L : OpenCut D) : False := by
    obtain ⟨x,hx⟩ := L.nonempty
    obtain ⟨y,hy⟩ := L.proper
    have hxy := OpenCut.lt_of_mem_notMem hx hy
    have h₁ := mf (OpenCut.principal_strictMono hxy)
    rw [agree x,agree y] at h₁
    exact lt_asymm h₁ (mh (OpenCut.principal_strictMono hxy))
  apply Equiv.ext
  intro L
  rcases F.signed with mf | mf <;> rcases H.signed with mh | mh
  · exact le_antisymm (le_of_not_gt (mono_unique H F mh mf (fun x => (agree x).symm) L))
      (le_of_not_gt (mono_unique F H mf mh agree L))
  · exact (opp F H mf mh agree L).elim
  · exact (opp H F mh mf (fun x => (agree x).symm) L).elim
  · exact le_antisymm (le_of_not_gt (anti_unique H F mh mf (fun x => (agree x).symm) L))
      (le_of_not_gt (anti_unique F H mf mh agree L))

/-- Rigidity on principal cuts makes the whole completed transport unique. -/
theorem unique_transport [DenselyOrdered D] [NoMinOrder D]
    [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A]
    (ht : Transitive act) (hp : Primitive act) (hf : FinitePairs act) (hu : UniqueOrder act)
    (F H : Transport act tar) : F.equiv = H.equiv :=
  transport_ext act tar F H (rigid_cut act tar ht hp hf hu F.pointMap H.pointMap
    F.point_injective H.point_injective F.point_equivariant H.point_equivariant F.point_dense H.point_dense)

/-- In a common reference completion, intersecting transitive equivariant
    images coincide. No order on their union or mixed homogeneity is assumed. -/
theorem range_eq_or_disjoint {T : Type k} [LinearOrder T]
    (ref : Action G T) (ht : Transitive act) (tt : Transitive tar)
    (f : D → T) (g : A → T) (ef : Equivariant act ref f) (eg : Equivariant tar ref g) :
    Set.range f = Set.range g ∨ Disjoint (Set.range f) (Set.range g) := by
  classical
  by_cases h : ∃ a b, f a = g b
  · obtain ⟨a,b,hab⟩ := h
    left
    ext x
    constructor
    · rintro ⟨c,rfl⟩
      obtain ⟨t,ht⟩ := ht a c
      exact ⟨tar t b, by rw [eg,← hab,← ef,ht]⟩
    · rintro ⟨c,rfl⟩
      obtain ⟨t,ht⟩ := tt b c
      exact ⟨act t a, by rw [ef,hab,← eg,ht]⟩
  · right
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨a,rfl⟩ ⟨b,hb⟩
    exact h ⟨a,b,hb.symm⟩

section Components
variable [DenselyOrdered D] [NoMinOrder D] [NoMaxOrder D]
variable [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A]
variable [DenselyOrdered B] [NoMinOrder B] [NoMaxOrder B]

/-- The properties of the actual coordinate actions used for synchronization. -/
structure CoordinateInputs {C : Type u} [LinearOrder C] (a : Action G C) : Prop where
  transitive : Transitive a
  primitive : Primitive a
  finitePairs : FinitePairs a
  uniqueOrder : UniqueOrder a

omit [NoMaxOrder D] in
theorem synchronized_refl : Synchronized act act :=
  ⟨(Transport.refl act).pointMap,(Transport.refl act).point_equivariant⟩

theorem synchronized_symm [Nonempty D] (h : CoordinateInputs act) (k : CoordinateInputs tar)
    (hs : Synchronized act tar) : Synchronized tar act := by
  obtain ⟨F⟩ := (synchronized_iff_transport act tar h.primitive h.uniqueOrder k.transitive k.primitive).mp hs
  exact ⟨F.symm.pointMap,F.symm.point_equivariant⟩

theorem synchronized_trans [Nonempty D] [Nonempty A] {t : Action G B}
    (h : CoordinateInputs act) (k : CoordinateInputs tar) (j : CoordinateInputs t)
    (hs : Synchronized act tar) (ht : Synchronized tar t) : Synchronized act t := by
  obtain ⟨F⟩ := (synchronized_iff_transport act tar h.primitive h.uniqueOrder k.transitive k.primitive).mp hs
  obtain ⟨H⟩ := (synchronized_iff_transport tar t k.primitive k.uniqueOrder j.transitive j.primitive).mp ht
  exact ⟨(F.trans H).pointMap,(F.trans H).point_equivariant⟩

omit [DenselyOrdered D] [NoMinOrder D] [NoMaxOrder D] in
/-- Point-to-cut maps and their completed transports are unique, even when
    the two original orders are oriented oppositely. -/
theorem unique_point [Nonempty D] (h : CoordinateInputs act) (k : CoordinateInputs tar)
    (f g : D → OpenCut A) (ef : Equivariant act (cutAction tar) f)
    (eg : Equivariant act (cutAction tar) g) : f = g :=
  rigid_primitive_cut act tar h.transitive h.primitive k.transitive k.primitive h.finitePairs h.uniqueOrder f g ef eg

/-- One reference coordinate gives unique dense point maps from every member
    of its synchronization component. -/
theorem common_reference {I : Type k} (T : I → Type u) [∀ i, LinearOrder (T i)]
    [∀ i, DenselyOrdered (T i)] [∀ i, NoMinOrder (T i)] [∀ i, NoMaxOrder (T i)] [∀ i, Nonempty (T i)]
    (actions : ∀ i, Action G (T i)) (inputs : ∀ i, CoordinateInputs (actions i))
    (href : CoordinateInputs tar) (sync : ∀ i, Synchronized (actions i) tar) :
    ∃ f : ∀ i, T i → OpenCut A,
      (∀ i, Equivariant (actions i) (cutAction tar) (f i) ∧ Function.Injective (f i) ∧ DenseImage (f i)) ∧
      (∀ i (g : T i → OpenCut A), Equivariant (actions i) (cutAction tar) g → g = f i) ∧
      (∀ i j, Set.range (f i) = Set.range (f j) ∨ Disjoint (Set.range (f i)) (Set.range (f j))) := by
  classical
  let f (i : I) := Classical.choose (sync i)
  have he (i : I) := Classical.choose_spec (sync i)
  refine ⟨f,?_,?_,?_⟩
  · intro i
    exact ⟨he i,injective_cut_of_primitive (actions i) tar (inputs i).primitive href.transitive (f i) (he i),
      dense_cut_of_primitive (actions i) tar href.primitive (f i) (he i)⟩
  · intro i g hg
    exact unique_point (actions i) tar (inputs i) href g (f i) hg (he i)
  · intro i j
    exact range_eq_or_disjoint (actions i) (actions j) (cutAction tar)
      (inputs i).transitive (inputs j).transitive (f i) (f j) (he i) (he j)

end Components

section Native
open CutGeometry RankTransversal RankOrdered BinaryExtraction
variable {S : Type} {X : S → Type v} {P : Palette.{0,v,0} S X}

/-- The common action on an actual top ordered owner quotient has all the
    synchronization inputs, by ordinary real homogeneity. -/
theorem top_inputs {s : S} {E F : Setoid (X s)} {h : Adjacent (A := P) E F}
    {o : X s} (D : Data h o) [Finite (P.Colour s s)]
    (hh : ∀ I : S → Type v, ExtendsFiniteIsomorphisms P I) (hall : ∀ x y, F.r x y) :
    let _ := D.ownerOrder
    CoordinateInputs (OrderedRankActions.globalAction D hall) := by
  let _ := D.ownerOrder
  obtain ⟨ht,hp,hf,hu⟩ := OrderedRankActions.global_inputs D hh hall
  exact ⟨ht,hp,hf,hu⟩

/-- Comparing two equivariant readings of real points in one reference order
    is invariant on exact fine cross colours. This includes equality, even
    when the owner images coincide without the real sorts coinciding. -/
theorem cross_reads {s t : S} {R : Type k} [LinearOrder R]
    (ref : Action (Relabelling P) R) (f : X s → R) (g : X t → R)
    (ef : ∀ h x, f (h.forward s x) = ref h (f x))
    (eg : ∀ h x, g (h.forward t x) = ref h (g x))
    (hh : (full P).EdgeTransitive)
    {a c : X s} {b d : X t} (hc : P.colour s t a b = P.colour s t c d) :
    (f a < g b ↔ f c < g d) ∧ (f a = g b ↔ f c = g d) := by
  obtain ⟨h,_,hr⟩ := hh s t (a,b) (c,d) hc
  have ha : h.forward s a = c := congrArg Prod.fst hr
  have hb : h.forward t b = d := congrArg Prod.snd hr
  rw [← ha,← hb,ef,eg]
  exact ⟨(ref h).strictMono.lt_iff_lt.symm,(ref h).injective.eq_iff.symm⟩

end Native
end NspFormalization.CutSynchronization
