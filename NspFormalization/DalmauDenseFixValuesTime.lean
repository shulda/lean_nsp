import NspFormalization.DalmauDenseUpdateTime
import NspFormalization.DalmauDenseUpdateBounds
import NspFormalization.StandardParentStateSize

namespace NspFormalization.DalmauDenseUpdate

open Cslib.Encoding Turing.MultiTapeTM ComputableInPolyTime
open StandardParentStateSize (prod_length list_cons_length list_card_le_length mem_length_le)
open FiniteGMM.DalmauNonempty (denseSearch)

abbrev FixValuesInput (A : Type) := Nat × (List A × (Nat × List (List A)))

def encFixValuesInput {A : Type} (eA : A ↪ List Bool) : FixValuesInput A ↪ List Bool :=
  encProd encUnary (encProd (encList eA) (encProd encUnary (encList (encList eA))))

private theorem unary_length (n : Nat) : (encUnary n).length = n := List.length_replicate

private theorem list_length_bound {T : Type} (e : T ↪ List Bool) (mx : Nat) (xs : List T)
    (hx : ∀ a ∈ xs, (e a).length ≤ mx) : (encList e xs).length ≤ (2*mx+1)*xs.length + 1 := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    rw [list_cons_length,List.length_cons,Nat.mul_succ]
    have ha := hx a List.mem_cons_self
    have hb := ih (fun b h => hx b (List.mem_cons_of_mem _ h))
    omega

private theorem repairBound_poly (a : Nat) : Cslib.PolynomiallyBounded (fun n => repairBound n a) := by
  unfold repairBound
  have h := Cslib.PolynomiallyBounded.id
  have hc := Cslib.PolynomiallyBounded.const
  exact ((h.mul (hc (a*a))).mul (hc 2)).add
    ((hc 1).add (h.mul ((hc a).mul ((hc 1).add (h.mul (hc a))))))

variable {A : Type} [Inhabited A] [DecidableEq A] [Finite A] (eA : A ↪ List Bool)

/-- The prefix loop is polynomial for an arbitrary unary repair count.
    Raw row widths and the per-repair row bound control every intermediate encoding. -/
theorem denseFixValues_time (w : A → A → A → A) (fuel : Nat) (alphabet : List A) :
    ComputableInPolyTime (fun p : FixValuesInput A => denseFixValues p.1 w (denseSearch w fuel) alphabet
      p.2.1 p.2.2.2 p.2.2.1) (encFixValuesInput eA) (encList (encList eA)) := by
  let E := encFixValuesInput eA
  let X := FixValuesInput A
  let len (p : X) := (E p).length
  let seed (p : X) : X := (p.1,p.2.1,0,p.2.2.2)
  let advance (p : X) : X := (p.1,p.2.1,p.2.2.1 + 1,
    denseFixStep p.1 w (denseSearch w fuel) alphabet p.2.2.2 p.2.2.1 (p.2.1.getD p.2.2.1 default))
  let eTail := encProd encUnary (encList (encList eA))
  have hn := fst encUnary (encProd (encList eA) eTail)
  have hy := snd encUnary (encProd (encList eA) eTail)
  have ht := hy.fst'
  have hk := hy.snd'.fst'
  have hr := hy.snd'.snd'
  have hval := listGetDWithInput ht hk default
  have hrepair := (denseFixStep_time eA w fuel alphabet).comp (hn.prod (hr.prod (hk.prod hval)))
  have hseed : ComputableInPolyTime seed E E := hn.prod (ht.prod ((const 0).prod hr))
  have hadv : ComputableInPolyTime advance E E := hn.prod (ht.prod ((unary_succ.comp hk).prod hrepair))
  obtain ⟨K,hK⟩ := Finite.exists_le (fun a : A => (eA a).length)
  let rowBits (n : Nat) := (2*K+1)*n + 1
  let rowCount (n : Nat) := n + repairBound n alphabet.length
  let budget (n : Nat) := n + ((2*rowBits n + 1)*rowCount n + 1)
  have hp : Cslib.PolynomiallyBounded budget := by
    have hrow : Cslib.PolynomiallyBounded rowBits :=
      ((Cslib.PolynomiallyBounded.const (2*K+1)).mul Cslib.PolynomiallyBounded.id).add
        (Cslib.PolynomiallyBounded.const 1)
    have hcount : Cslib.PolynomiallyBounded rowCount :=
      Cslib.PolynomiallyBounded.id.add (repairBound_poly alphabet.length)
    exact Cslib.PolynomiallyBounded.id.add
      (((((Cslib.PolynomiallyBounded.const 2).mul hrow).add (Cslib.PolynomiallyBounded.const 1)).mul hcount).add
        (Cslib.PolynomiallyBounded.const 1))
  let good (p : X) (i : Nat) (s : X) := s.1 = p.1 ∧ s.2.1 = p.2.1 ∧ s.2.2.1 = i ∧
    s.2.2.2.length ≤ rowCount (len p) ∧ ∀ t ∈ s.2.2.2, t.length ≤ len p
  have hwidth (p : X) : p.1 ≤ len p := by
    simp only [len,E,encFixValuesInput,prod_length,unary_length]
    omega
  have hrows (p : X) : (encList (encList eA) p.2.2.2).length ≤ len p := by
    simp only [len,E,encFixValuesInput,prod_length]
    omega
  have hbegin (p : X) : good p 0 (seed p) := by
    refine ⟨rfl,rfl,rfl,?_,?_⟩
    · exact (list_card_le_length _ _).trans ((hrows p).trans (Nat.le_add_right _ _))
    · intro r hr
      exact (list_card_le_length _ _).trans ((mem_length_le _ _ _ hr).trans (hrows p))
  have hnext (p : X) (i : Nat) (s : X) (hs : good p i s) : good p (i+1) (advance s) := by
    have hw : s.1 ≤ len p := by rw [hs.1]; exact hwidth p
    refine ⟨hs.1,hs.2.1,congrArg (· + 1) hs.2.2.1,?_,?_⟩
    · have hcount := denseFixStep_length s.1 w (denseSearch w fuel) alphabet s.2.2.2
        s.2.2.1 (s.2.1.getD s.2.2.1 default)
      have hb : repairBound s.1 alphabet.length ≤ repairBound (len p) alphabet.length := by
        unfold repairBound
        gcongr
      exact hcount.trans (hb.trans (Nat.le_add_left _ _))
    · exact denseFixStep_width s.1 w fuel alphabet s.2.2.2 s.2.2.1
        (s.2.1.getD s.2.2.1 default) (fun n => n ≤ len p) hs.2.2.2.2
  have hbound (p : X) (i : Nat) (s : X) (hi : i ≤ p.2.2.1) (hs : good p i s) :
      (E s).length ≤ budget (len p) := by
    have hrow (t : List A) (ht : t ∈ s.2.2.2) : (encList eA t).length ≤ rowBits (len p) := by
      refine (list_length_bound eA K t (fun a _ => hK a)).trans ?_
      unfold rowBits
      gcongr
      exact hs.2.2.2.2 t ht
    have hlength := list_length_bound (encList eA) (rowBits (len p)) s.2.2.2 hrow
    have hb : (encList (encList eA) s.2.2.2).length ≤ (2*rowBits (len p)+1)*rowCount (len p) + 1 := by
      refine hlength.trans ?_
      gcongr
      exact hs.2.2.2.1
    have hprior : (E s).length ≤ len p + (encList (encList eA) s.2.2.2).length := by
      simp only [len,E,encFixValuesInput,prod_length,unary_length,hs.1,hs.2.1,hs.2.2.1]
      omega
    exact hprior.trans (Nat.add_le_add_left hb _)
  have hb : PolyBounded (fun p : X => (E p).length) (fun p => budget (len p)) := ⟨budget,hp,fun _ => le_rfl⟩
  have hrun := (iterate_spec hk hseed hadv good hbegin (fun p i s _ hs => hnext p i s hs) hb hbound).1
  have hresult (p : X) (m : Nat) : advance^[m] (seed p) = (p.1,p.2.1,m,
      denseFixValues p.1 w (denseSearch w fuel) alphabet p.2.1 p.2.2.2 m) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply',ih]; rfl
  apply hrun.snd'.snd'.snd'.of_enc_eq
  intro p
  exact congrArg (fun s : X => (encList (encList eA)) s.2.2.2) (hresult p p.2.2.1).symm

end NspFormalization.DalmauDenseUpdate
