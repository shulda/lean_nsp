import NspFormalization.OrbitalRecurrenceTransfer

namespace NspFormalization.TransportReturns
open DirectedWalks AlternatingWalks
universe u v w
variable {D : Type u} {G : Type v}

abbrev OpFamily (D : Type u) := ∀ n : Nat, ((Fin n → D) → D) → Prop

def Invariant (act : G → D → D) (R : D → D → Prop) : Prop :=
  ∀ g x y, R x y → R (act g x) (act g y)

def Preserved (ops : OpFamily D) (R : D → D → Prop) : Prop :=
  ∀ n f, ops n f → ∀ x y : Fin n → D, (∀ i, R (x i) (y i)) → R (f x) (f y)

def No01 (state : D → Bool) (R : D → D → Prop) : Prop :=
  ∀ x y, R x y → state x = false → state y = false

def Straight (state : D → Bool) (R : D → D → Prop) (x y : D) : Prop :=
  R x y ∧ state x = state y

def Reach (R : D → D → Prop) (x y : D) : Prop := ∃ n, Directed R x n y

variable {R : D → D → Prop} {act : G → D → D} {ops : OpFamily D} {state : D → Bool}

theorem power_invariant (hinv : Invariant act R) (n : Nat) : Invariant act (fun x y => Directed R x n y) :=
  fun g _ _ h => h.map (act g) (hinv g)

/-- Apply the same finitary operation along paths of equal length. -/
theorem power_preserved (hp : Preserved ops R) (n : Nat) : Preserved ops (fun x y => Directed R x n y) := by
  intro k f hf x y h
  induction n generalizing x y with
  | zero =>
    have he : x = y := funext fun i => (h i).nil_eq
    subst y
    exact .nil _
  | succ n ih =>
    have step (i : Fin k) : ∃ z, R (x i) z ∧ Directed R z n (y i) := by
      cases h i with | cons a b => exact ⟨_,a,b⟩
    classical
    let z (i : Fin k) := Classical.choose (step i)
    have hz (i : Fin k) := Classical.choose_spec (step i)
    exact .cons (hp k f hf x z (fun i => (hz i).1)) (ih z y (fun i => (hz i).2))

theorem power_no01 (h : No01 state R) (n : Nat) : No01 state (fun x y => Directed R x n y) := by
  intro x y he hx
  induction he with
  | nil => exact hx
  | cons e _ ih => exact ih (h _ _ e hx)

theorem reach_invariant (h : Invariant act R) : Invariant act (Reach R) := by
  rintro g x y ⟨n,hn⟩
  exact ⟨n,power_invariant h n g x y hn⟩

theorem reach_no01 (h : No01 state R) : No01 state (Reach R) := by
  rintro x y ⟨n,hn⟩ hx
  exact power_no01 h n x y hn hx

theorem reach_refl (x : D) : Reach R x x := ⟨0,.nil _⟩

theorem reach_trans {x y z : D} (h : Reach R x y) (g : Reach R y z) : Reach R x z := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := g
  exact ⟨n+m,hn.append hm⟩

theorem loop_walk (href : ∀ x, R x x) (x : D) (n : Nat) : Directed R x n x := by
  induction n with
  | zero => exact .nil _
  | succ n ih => exact .cons (href x) ih

/-- Reflexive reachability is preserved by finitary operations. Pad each
    finite input family of paths to a common length; no global bound on
    invariant relations is needed. -/
theorem reach_preserved (href : ∀ x, R x x) (hp : Preserved ops R) : Preserved ops (Reach R) := by
  classical
  intro k f hf x y h
  let len (i : Fin k) := Classical.choose (h i)
  have walk (i : Fin k) := Classical.choose_spec (h i)
  obtain ⟨m,hm,hd⟩ := OrbitalRecurrenceTransfer.common_multiple (fun i => len i+1) (fun _ => Nat.zero_lt_succ _)
  have pad (i : Fin k) : Directed R (x i) m (y i) := by
    have hl : len i ≤ m := Nat.le_trans (Nat.le_succ _) (Nat.le_of_dvd hm (hd i))
    have w := (walk i).append (loop_walk href (y i) (m-len i))
    rwa [Nat.add_sub_of_le hl] at w
  exact ⟨m,power_preserved hp m k f hf x y pad⟩

/-- Symmetric kernel of the reachable preorder. -/
def kernel (R : D → D → Prop) : Setoid D where
  r x y := Reach R x y ∧ Reach R y x
  iseqv := ⟨fun x => ⟨reach_refl x,reach_refl x⟩,fun h => ⟨h.2,h.1⟩,
    fun h g => ⟨reach_trans h.1 g.1,reach_trans g.2 h.2⟩⟩

theorem kernel_invariant (h : Invariant act R) : Invariant act (kernel R).r :=
  fun g x y e => ⟨reach_invariant h g x y e.1,reach_invariant h g y x e.2⟩

theorem kernel_preserved (href : ∀ x, R x x) (h : Preserved ops R) : Preserved ops (kernel R).r :=
  fun n f hf x y e => ⟨reach_preserved href h n f hf x y (fun i => (e i).1),
    reach_preserved href h n f hf y x (fun i => (e i).2)⟩

theorem kernel_same_state (h : No01 state R) (x y : D) (he : (kernel R).r x y) : state x = state y := by
  cases hx : state x <;> cases hy : state y
  · rfl
  · exact (Bool.noConfusion (hy.symm.trans (reach_no01 h x y he.1 hx)))
  · exact (Bool.noConfusion (hx.symm.trans (reach_no01 h y x he.2 hy)))
  · rfl

/-- A return length at one point of each state gives a positive common
    return length at all points of both states. -/
theorem common_return (hinv : Invariant act R)
    (trans : ∀ x y : D, state x = state y → ∃ g, act g x = y)
    (recur : ∀ x y : D, state x = state y → ∃ n, Directed (PairOrbit act x y) y n x)
    (serial : ∀ x, ∃ y, Straight state R x y)
    (rep : Bool → D) (hrep : ∀ b, state (rep b) = b) :
    ∃ m : Nat, 0 < m ∧ ∀ x, Directed R x m x := by
  classical
  have loop (b : Bool) : ∃ n : Nat, 0 < n ∧ Directed R (rep b) n (rep b) := by
    obtain ⟨y,hxy,hstate⟩ := serial (rep b)
    obtain ⟨n,hn⟩ := recur (rep b) y hstate
    have back : Directed R y n (rep b) := hn.map id (by
      rintro x z ⟨g,hx,hz⟩
      rw [← hx,← hz]
      exact hinv g _ _ hxy)
    exact ⟨n+1,Nat.zero_lt_succ _,.cons hxy back⟩
  let len (b : Bool) := Classical.choose (loop b)
  have hl (b : Bool) := Classical.choose_spec (loop b)
  obtain ⟨m,hm,hd⟩ := OrbitalRecurrenceTransfer.common_multiple len (fun b => (hl b).1)
  refine ⟨m,hm,fun x => ?_⟩
  let b := state x
  obtain ⟨g,hg⟩ := trans (rep b) x (hrep b)
  obtain ⟨k,hk⟩ := hd b
  have w : Directed R (rep b) m (rep b) := by
    rw [hk,Nat.mul_comm]
    exact (hl b).2.multiple k
  have wx := w.map (act g) (hinv g)
  rwa [hg] at wx

/-- In a quotient with no nontrivial invariant preserved same-state
    equivalence, the return power is identity on each straight branch. -/
theorem power_straight_identity (hinv : Invariant act R) (hp : Preserved ops R) (hno : No01 state R)
    (recur : ∀ x y : D, state x = state y → ∃ n, Directed (PairOrbit act x y) y n x)
    (maximal : ∀ K : Setoid D, Invariant act K.r → Preserved ops K.r →
      (∀ x y, K.r x y → state x = state y) → ∀ x y, K.r x y → x = y)
    {m : Nat} (loops : ∀ x, Directed R x m x) (x y : D)
    (hxy : Directed R x m y) (hs : state x = state y) : x = y := by
  let P (a b : D) := Directed R a m b
  have inv : Invariant act P := power_invariant hinv m
  have pres : Preserved ops P := power_preserved hp m
  have no : No01 state P := power_no01 hno m
  apply maximal (kernel P) (kernel_invariant inv) (kernel_preserved loops pres) (kernel_same_state no) x y
  refine ⟨⟨1,Directed.edge hxy⟩,?_⟩
  obtain ⟨n,hn⟩ := recur x y hs
  refine ⟨n,hn.map id ?_⟩
  rintro a b ⟨g,ha,hb⟩
  rw [← ha,← hb]
  exact inv g x y hxy

theorem straight_state {x y : D} {n : Nat} (h : Directed (Straight state R) x n y) : state x = state y := by
  induction h with
  | nil => rfl
  | cons h _ ih => exact h.2.trans ih

/-- Serial and surjective relations admit arbitrary finite successor and
    predecessor paths. -/
theorem predecessors (surj : ∀ y, ∃ x, R x y) (n : Nat) (y : D) : ∃ x, Directed R x n y := by
  induction n with
  | zero => exact ⟨y,.nil _⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨z,hz⟩ := surj x
    exact ⟨z,.cons hz hx⟩

theorem successors (ser : ∀ x, ∃ y, R x y) (n : Nat) (x : D) : ∃ y, Directed R x n y := by
  induction n with
  | zero => exact ⟨x,.nil _⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨z,hz⟩ := ser y
    exact ⟨z,hy.append (Directed.edge hz)⟩

/-- A serial, surjective relation whose positive power is identity is the
    graph of a bijection. -/
theorem bijection_of_power (ser : ∀ x, ∃ y, R x y) (surj : ∀ y, ∃ x, R x y)
    {m : Nat} (hm : 0 < m) (power : ∀ x y, Directed R x m y → x = y) :
    ∃ e : D ≃ D, ∀ x y, R x y ↔ e x = y := by
  classical
  have hlen : m-1+1 = m := by omega
  have functional (x y z : D) (hy : R x y) (hz : R x z) : y = z := by
    obtain ⟨p,hp⟩ := predecessors surj (m-1) x
    have a := hp.append (Directed.edge hy)
    have b := hp.append (Directed.edge hz)
    rw [hlen] at a b
    exact (power p y a).symm.trans (power p z b)
  have injective (x y z : D) (hx : R x z) (hy : R y z) : x = y := by
    obtain ⟨q,hq⟩ := successors ser (m-1) z
    have a := Directed.cons hx hq
    have b := Directed.cons hy hq
    rw [hlen] at a b
    exact (power x q a).trans (power y q b).symm
  let f (x : D) := Classical.choose (ser x)
  have hf (x : D) := Classical.choose_spec (ser x)
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      exact injective x y (f y) (h ▸ hf x) (hf y)
    · intro y
      obtain ⟨x,hx⟩ := surj y
      exact ⟨x,functional x (f x) y (hf x) hx⟩
  refine ⟨Equiv.ofBijective f bij,fun x y => ?_⟩
  change R x y ↔ f x = y
  exact ⟨fun h => functional x (f x) y (hf x) h,fun h => h ▸ hf x⟩

/-- The straight part of the composed witness is a bijection. This proof
    only needs finitary preservation, not stabilization of relational powers. -/
theorem straight_bijection (hinv : Invariant act R) (hp : Preserved ops R) (hno : No01 state R)
    (trans : ∀ x y : D, state x = state y → ∃ g, act g x = y)
    (recur : ∀ x y : D, state x = state y → ∃ n, Directed (PairOrbit act x y) y n x)
    (serial : ∀ x, ∃ y, Straight state R x y) (surj : ∀ y, ∃ x, Straight state R x y)
    (rep : Bool → D) (hrep : ∀ b, state (rep b) = b)
    (maximal : ∀ K : Setoid D, Invariant act K.r → Preserved ops K.r →
      (∀ x y, K.r x y → state x = state y) → ∀ x y, K.r x y → x = y) :
    ∃ e : D ≃ D, ∀ x y, Straight state R x y ↔ e x = y := by
  obtain ⟨m,hm,loops⟩ := common_return hinv trans recur serial rep hrep
  apply bijection_of_power serial surj hm
  intro x y h
  exact power_straight_identity hinv hp hno recur maximal loops x y
    (h.map id (fun _ _ h => h.1)) (straight_state h)

section Composition
variable {E : Type w}

def Comp (P : D → E → Prop) (Q : E → D → Prop) (x y : D) : Prop :=
  ∃ z, P x z ∧ Q z y

def LeftOps (ops : ∀ n : Nat, ((Fin n → D) → D) → ((Fin n → E) → E) → Prop) : OpFamily D :=
  fun n f => ∃ g, ops n f g

def RightOps (ops : ∀ n : Nat, ((Fin n → D) → D) → ((Fin n → E) → E) → Prop) : OpFamily E :=
  fun n g => ∃ f, ops n f g

def CrossPreserved (ops : ∀ n : Nat, ((Fin n → D) → D) → ((Fin n → E) → E) → Prop)
    (P : D → E → Prop) : Prop :=
  ∀ n f g, ops n f g → ∀ (x : Fin n → D) (y : Fin n → E), (∀ i, P (x i) (y i)) → P (f x) (g y)

def CrossStraight (s : D → Bool) (t : E → Bool) (P : D → E → Prop) (x : D) (y : E) : Prop :=
  P x y ∧ s x = t y

/-- The state-preserving part of the composed witness uses only straight
    edges: both witnesses forbid the same 01 transition. -/
theorem comp_straight {s : D → Bool} {t : E → Bool} {P : D → E → Prop} {Q : E → D → Prop}
    (hp : ∀ x y, P x y → s x = false → t y = false)
    (hq : ∀ x y, Q x y → t x = false → s y = false) (x y : D) :
    Straight s (Comp P Q) x y ↔ Comp (CrossStraight s t P) (CrossStraight t s Q) x y := by
  constructor
  · rintro ⟨⟨z,hxz,hzy⟩,he⟩
    have ht : s x = t z := by
      cases hx : s x <;> cases hz : t z
      · rfl
      · exact (Bool.noConfusion (hz.symm.trans (hp x z hxz hx)))
      · exact (Bool.noConfusion (hx.symm.trans (he.trans (hq z y hzy hz))))
      · rfl
    exact ⟨z,⟨hxz,ht⟩,⟨hzy,ht.symm.trans he⟩⟩
  · rintro ⟨z,⟨hp',hx⟩,⟨hq',hy⟩⟩
    exact ⟨⟨z,hp',hq'⟩,hx.trans hy⟩

theorem comp_invariant {actD : G → D → D} {actE : G → E → E} {P : D → E → Prop} {Q : E → D → Prop}
    (hp : ∀ g x y, P x y → P (actD g x) (actE g y))
    (hq : ∀ g x y, Q x y → Q (actE g x) (actD g y)) : Invariant actD (Comp P Q) := by
  rintro g x y ⟨z,hxz,hzy⟩
  exact ⟨actE g z,hp g x z hxz,hq g z y hzy⟩

theorem comp_preserved {ops : ∀ n : Nat, ((Fin n → D) → D) → ((Fin n → E) → E) → Prop}
    {P : D → E → Prop} {Q : E → D → Prop}
    (hp : CrossPreserved ops P) (hq : CrossPreserved (fun n g f => ops n f g) Q) :
    Preserved (LeftOps ops) (Comp P Q) := by
  classical
  rintro n f ⟨g,hg⟩ x y h
  let z (i : Fin n) := Classical.choose (h i)
  have hz (i : Fin n) := Classical.choose_spec (h i)
  exact ⟨g z,hp n f g hg x z (fun i => (hz i).1),hq n g f hg z y (fun i => (hz i).2)⟩

theorem comp_no01 {s : D → Bool} {t : E → Bool} {P : D → E → Prop} {Q : E → D → Prop}
    (hp : ∀ x y, P x y → s x = false → t y = false)
    (hq : ∀ x y, Q x y → t x = false → s y = false) : No01 s (Comp P Q) := by
  rintro x y ⟨z,hxz,hzy⟩ hx
  exact hq z y hzy (hp x z hxz hx)

/-- If both straight compositions are bijections, each factor is a
    bijection. Seriality and surjectivity refer to the actual relations. -/
theorem factor_bijection {P : D → E → Prop} {Q : E → D → Prop}
    (serP : ∀ x, ∃ y, P x y) (surjP : ∀ y, ∃ x, P x y) (serQ : ∀ y, ∃ x, Q y x)
    (d : D ≃ D) (e : E ≃ E)
    (hd : ∀ x y, Comp P Q x y ↔ d x = y) (he : ∀ x y, Comp Q P x y ↔ e x = y) :
    ∃ k : D ≃ E, ∀ x y, P x y ↔ k x = y := by
  classical
  have functional (x : D) (y z : E) (hy : P x y) (hz : P x z) : y = z := by
    obtain ⟨a,ha⟩ := serQ y
    obtain ⟨b,hb⟩ := serQ z
    have hab : a = b := ((hd x a).mp ⟨y,hy,ha⟩).symm.trans ((hd x b).mp ⟨z,hz,hb⟩)
    obtain ⟨c,hc⟩ := serP a
    apply e.injective
    exact ((he y c).mp ⟨a,ha,hc⟩).trans ((he z c).mp ⟨b,hb,hab ▸ hc⟩).symm
  have injective (x z : D) (y : E) (hx : P x y) (hz : P z y) : x = z := by
    obtain ⟨a,ha⟩ := serQ y
    exact d.injective (((hd x a).mp ⟨y,hx,ha⟩).trans ((hd z a).mp ⟨y,hz,ha⟩).symm)
  let f (x : D) := Classical.choose (serP x)
  have hf (x : D) := Classical.choose_spec (serP x)
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      exact injective x y (f y) (h ▸ hf x) (hf y)
    · intro y
      obtain ⟨x,hx⟩ := surjP y
      exact ⟨x,functional x (f x) y (hf x) hx⟩
  refine ⟨Equiv.ofBijective f bij,fun x y => ?_⟩
  change P x y ↔ f x = y
  exact ⟨fun h => functional x (f x) y (hf x) h,fun h => h ▸ hf x⟩

theorem graph_equivariant {P : D → E → Prop} {actD : G → D → D} {actE : G → E → E}
    (hP : ∀ g x y, P x y → P (actD g x) (actE g y)) (k : D ≃ E)
    (hk : ∀ x y, P x y ↔ k x = y) : ∀ g x, k (actD g x) = actE g (k x) :=
  fun g x => (hk _ _).mp (hP g x (k x) ((hk _ _).mpr rfl))

theorem graph_stabilizers {P : D → E → Prop} {actD : G → D → D} {actE : G → E → E}
    (hP : ∀ g x y, P x y → P (actD g x) (actE g y)) (k : D ≃ E)
    (hk : ∀ x y, P x y ↔ k x = y) {x : D} {y : E} (hxy : P x y) (g : G) :
    actD g x = x ↔ actE g y = y := by
  have he := (hk _ _).mp hxy
  subst y
  rw [← graph_equivariant hP k hk g x]
  exact ⟨congrArg k,fun h => k.injective h⟩

/-- The state-wise action and maximality inputs on one quotient. -/
structure ReturnInputs (act : G → D → D) (ops : OpFamily D) (s : D → Bool) : Prop where
  state_move : ∀ g x, s (act g x) = s x
  trans : ∀ x y, s x = s y → ∃ g, act g x = y
  recur : ∀ x y, s x = s y → ∃ n, Directed (PairOrbit act x y) y n x
  onto : Function.Surjective s
  maximal : ∀ K : Setoid D, Invariant act K.r → Preserved ops K.r →
    (∀ x y, K.r x y → s x = s y) → ∀ x y, K.r x y → x = y

theorem cross_total {s : D → Bool} {t : E → Bool} {P : D → E → Prop}
    {actD : G → D → D} {actE : G → E → E}
    (hD : ∀ g x, s (actD g x) = s x) (hE : ∀ g x, t (actE g x) = t x)
    (transD : ∀ x y, s x = s y → ∃ g, actD g x = y)
    (transE : ∀ x y, t x = t y → ∃ g, actE g x = y)
    (inv : ∀ g x y, P x y → P (actD g x) (actE g y))
    (branches : ∀ b : Bool, ∃ x y, P x y ∧ s x = b ∧ t y = b) :
    (∀ x, ∃ y, CrossStraight s t P x y) ∧ (∀ y, ∃ x, CrossStraight s t P x y) := by
  constructor
  · intro x
    obtain ⟨u,v,huv,hu,hv⟩ := branches (s x)
    obtain ⟨g,hg⟩ := transD u x hu
    refine ⟨actE g v,?_⟩
    constructor
    · rw [← hg]; exact inv g u v huv
    · rw [hE,hv]
  · intro y
    obtain ⟨u,v,huv,hu,hv⟩ := branches (t y)
    obtain ⟨g,hg⟩ := transE v y hv
    refine ⟨actD g u,?_⟩
    constructor
    · rw [← hg]; exact inv g u v huv
    · rw [hD,hu]

/-- The actual transport conclusion: each straight witness is an
    equivariant bijection on its quotient. No converse corner or
    finite invariant relation count is used in the return argument. -/
theorem transport {s : D → Bool} {t : E → Bool} {P : D → E → Prop} {Q : E → D → Prop}
    {actD : G → D → D} {actE : G → E → E}
    {ops : ∀ n : Nat, ((Fin n → D) → D) → ((Fin n → E) → E) → Prop}
    (d : ReturnInputs actD (LeftOps ops) s) (e : ReturnInputs actE (RightOps ops) t)
    (hpInv : ∀ g x y, P x y → P (actD g x) (actE g y))
    (hqInv : ∀ g x y, Q x y → Q (actE g x) (actD g y))
    (hpPres : CrossPreserved ops P) (hqPres : CrossPreserved (fun n g f => ops n f g) Q)
    (hpNo : ∀ x y, P x y → s x = false → t y = false)
    (hqNo : ∀ x y, Q x y → t x = false → s y = false)
    (hpBranches : ∀ b : Bool, ∃ x y, P x y ∧ s x = b ∧ t y = b)
    (hqBranches : ∀ b : Bool, ∃ x y, Q x y ∧ t x = b ∧ s y = b) :
    ∃ (p : D ≃ E) (q : E ≃ D),
      (∀ x y, CrossStraight s t P x y ↔ p x = y) ∧
      (∀ x y, CrossStraight t s Q x y ↔ q x = y) ∧
      (∀ g x, p (actD g x) = actE g (p x)) ∧ (∀ g x, q (actE g x) = actD g (q x)) := by
  classical
  obtain ⟨sp,tp⟩ := cross_total d.state_move e.state_move d.trans e.trans hpInv hpBranches
  obtain ⟨sq,tq⟩ := cross_total e.state_move d.state_move e.trans d.trans hqInv hqBranches
  let rD (b : Bool) : D := Classical.choose (d.onto b)
  let rE (b : Bool) : E := Classical.choose (e.onto b)
  have hrD (b : Bool) := Classical.choose_spec (d.onto b)
  have hrE (b : Bool) := Classical.choose_spec (e.onto b)
  have sD (x : D) : ∃ y, Straight s (Comp P Q) x y := by
    obtain ⟨z,hz⟩ := sp x
    obtain ⟨y,hy⟩ := sq z
    exact ⟨y,(comp_straight hpNo hqNo x y).mpr ⟨z,hz,hy⟩⟩
  have tD (y : D) : ∃ x, Straight s (Comp P Q) x y := by
    obtain ⟨z,hz⟩ := tq y
    obtain ⟨x,hx⟩ := tp z
    exact ⟨x,(comp_straight hpNo hqNo x y).mpr ⟨z,hx,hz⟩⟩
  have sE (x : E) : ∃ y, Straight t (Comp Q P) x y := by
    obtain ⟨z,hz⟩ := sq x
    obtain ⟨y,hy⟩ := sp z
    exact ⟨y,(comp_straight hqNo hpNo x y).mpr ⟨z,hz,hy⟩⟩
  have tE (y : E) : ∃ x, Straight t (Comp Q P) x y := by
    obtain ⟨z,hz⟩ := tp y
    obtain ⟨x,hx⟩ := tq z
    exact ⟨x,(comp_straight hqNo hpNo x y).mpr ⟨z,hx,hz⟩⟩
  obtain ⟨f,hf⟩ := straight_bijection (comp_invariant hpInv hqInv) (comp_preserved hpPres hqPres)
    (comp_no01 hpNo hqNo) d.trans d.recur sD tD rD hrD d.maximal
  obtain ⟨g,hg⟩ := straight_bijection (comp_invariant hqInv hpInv) (comp_preserved hqPres hpPres)
    (comp_no01 hqNo hpNo) e.trans e.recur sE tE rE hrE e.maximal
  have hD (x y : D) : Comp (CrossStraight s t P) (CrossStraight t s Q) x y ↔ f x = y :=
    (comp_straight hpNo hqNo x y).symm.trans (hf x y)
  have hE (x y : E) : Comp (CrossStraight t s Q) (CrossStraight s t P) x y ↔ g x = y :=
    (comp_straight hqNo hpNo x y).symm.trans (hg x y)
  obtain ⟨p,hp⟩ := factor_bijection sp tp sq f g hD hE
  obtain ⟨q,hq⟩ := factor_bijection sq tq sp g f hE hD
  refine ⟨p,q,hp,hq,graph_equivariant ?_ p hp,graph_equivariant ?_ q hq⟩
  · intro a x y h
    exact ⟨hpInv a x y h.1,(d.state_move a x).trans (h.2.trans (e.state_move a y).symm)⟩
  · intro a x y h
    exact ⟨hqInv a x y h.1,(e.state_move a x).trans (h.2.trans (d.state_move a y).symm)⟩

end Composition
end NspFormalization.TransportReturns
