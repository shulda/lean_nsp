import Cslib.Computability.Encoding.Basic

namespace NspFormalization.StandardParentStateSize

open Cslib.Encoding

theorem prod_length {U V : Type} (e : U ↪ List Bool) (f : V ↪ List Bool) (p : U × V) :
    (encProd e f p).length = 2 * (e p.1).length + 1 + (f p.2).length := by
  change (delimit (e p.1) ++ f p.2).length = _
  rw [List.length_append,length_delimit]

theorem list_cons_length {U : Type} (e : U ↪ List Bool) (a : U) (l : List U) :
    (encList e (a :: l)).length = 2 * (e a).length + 1 + (encList e l).length := by
  change (delimit (e a) ++ encList e l).length = _
  rw [List.length_append,length_delimit]

theorem mem_length_le {U : Type} (e : U ↪ List Bool) (l : List U) (a : U)
    (ha : a ∈ l) : (e a).length ≤ (encList e l).length := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [list_cons_length]
    rcases List.mem_cons.mp ha with rfl | ha
    · omega
    · have h := ih ha
      omega

theorem list_card_le_length {U : Type} (e : U ↪ List Bool) (l : List U) :
    l.length ≤ (encList e l).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [list_cons_length,List.length_cons]
    omega

end NspFormalization.StandardParentStateSize
