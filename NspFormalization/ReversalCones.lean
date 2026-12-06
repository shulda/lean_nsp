import NspFormalization.RankMenuGeometry
import NspFormalization.SelfSquares

namespace NspFormalization.ReversalCones
open SelfSquares DirectedWalks
universe v i
variable {S : Type} {X : S → Type v} {A : Palette.{0,v,0} S X} {s : S}

abbrev Edge (r : A.Colour s s) (x y : X s) : Prop := A.colour s s x y = r
abbrev Cone (p : A.Colour s s) (a : X s) := {x : X s // Edge p a x}

variable (hn : ∀ J : S → Type v, TriangleNormal A J)
variable (hh : ∀ J : S → Type v, ExtendsFiniteIsomorphisms A J)
include hn hh

/-- The two prescribed triangles and one actual common successor suffice
    for an exact three-step walk in a single rooted colour type. -/
theorem exact_three {p r : A.Colour s s}
    (hm : Triangle A s s s p r p)
    (hc : Triangle A s s s r r (A.converse s s r))
    {a y z : X s} (hy : Edge p a y) (hz : Edge p a z)
    (hs : OutSquare r y z) :
    ∃ w t : X s, Edge p a w ∧ Edge p a t ∧ Edge r y w ∧ Edge r w t ∧ Edge r t z := by
  have hr : Occurs r := by
    obtain ⟨_,u,v,_,h,_⟩ := hm
    exact ⟨u,v,h⟩
  have inv := DiagramGlue.converse_twice hr
  have rev {u v : X s} (h : Edge r u v) : Edge (A.converse s s r) v u := by
    exact (A.colour_converse s s u v).trans (congrArg (A.converse s s) h)
  have back {u v : X s} (h : Edge (A.converse s s r) u v) : Edge r v u := by
    exact (A.colour_converse s s u v).trans ((congrArg (A.converse s s) h).trans inv)
  have hm' := hm.swap23
  have hf : Triangle A s s s (A.converse s s r) (A.colour s s y z) (A.converse s s r) := by
    obtain ⟨w,hyw,hzw⟩ := hs
    exact ⟨w,y,z,rev hyw,rfl,rev hzw⟩
  obtain ⟨w,haw,hwy,hwz⟩ := RankMenuGeometry.extend_three hn hh a y z p
    (A.converse s s r) (A.converse s s r) (by rw [hy]; exact hm') (by rw [hz]; exact hm') hf
  have hcycle : Triangle A s s s (A.converse s s r) (A.converse s s r) r := by
    obtain ⟨x,y,z,hxy,hyz,hxz⟩ := hc
    exact ⟨z,y,x,rev hyz,rev hxy,back hxz⟩
  obtain ⟨t,hat,htw,htz⟩ := RankMenuGeometry.extend_three hn hh a w z p
    (A.converse s s r) r (by rw [haw]; exact hm') (by rw [hz]; exact hm) (by rw [hwz]; exact hcycle)
  exact ⟨w,t,haw,hat,back hwy,back htw,htz⟩

/-- Exact length three in an outgoing cone, including a return when the
    two prescribed endpoints coincide. -/
theorem outgoing {r : A.Colour s s} (hm : Triangle A s s s r r r)
    (hc : Triangle A s s s r r (A.converse s s r))
    (hs : OutSquare r = InSquare r) {a y z : X s}
    (hy : Edge r a y) (hz : Edge r a z) :
    ∃ w t : X s, Edge r a w ∧ Edge r a t ∧ Edge r y w ∧ Edge r w t ∧ Edge r t z := by
  apply exact_three hn hh hm hc hy hz
  rw [hs]
  exact ⟨a,hy,hz⟩

/-- Exact length three in an incoming cone. The same directed colour is
    traversed; only the fixed root spoke is reversed. -/
theorem incoming {r : A.Colour s s} (hm : Triangle A s s s r r r)
    (hc : Triangle A s s s r r (A.converse s s r)) {a y z : X s}
    (hy : Edge r y a) (hz : Edge r z a) :
    ∃ w t : X s, Edge r w a ∧ Edge r t a ∧ Edge r y w ∧ Edge r w t ∧ Edge r t z := by
  have hr : Occurs r := ⟨y,a,hy⟩
  have inv := DiagramGlue.converse_twice hr
  have rev {u v : X s} (h : Edge r u v) : Edge (A.converse s s r) v u :=
    (A.colour_converse s s u v).trans (congrArg (A.converse s s) h)
  have back {u v : X s} (h : Edge (A.converse s s r) u v) : Edge r v u :=
    (A.colour_converse s s u v).trans ((congrArg (A.converse s s) h).trans inv)
  have hm' := hm.swap23.swap12
  obtain ⟨w,t,hw,ht,hyw,hwt,htz⟩ := exact_three hn hh hm' hc (rev hy) (rev hz) ⟨a,hy,hz⟩
  exact ⟨w,t,back hw,back ht,hyw,hwt,htz⟩

/-- Every pair in an actual outgoing cone is linked by exactly three
    edges of the given colour. -/
theorem outgoing_walk {r : A.Colour s s} (hm : Triangle A s s s r r r)
    (hc : Triangle A s s s r r (A.converse s s r))
    (hs : OutSquare r = InSquare r) (a : X s) (y z : Cone r a) :
    Directed (fun u v : Cone r a => Edge r u.val v.val) y 3 z := by
  obtain ⟨w,t,hw,ht,hyw,hwt,htz⟩ := outgoing hn hh hm hc hs y.property z.property
  exact .cons (y := ⟨w,hw⟩) hyw (.cons (y := ⟨t,ht⟩) hwt (.cons htz (.nil _)))

/-- Simultaneous movement in an arbitrary product of outgoing cones. -/
theorem simultaneous_outgoing {I : Type i} {r : A.Colour s s}
    (hm : Triangle A s s s r r r) (hc : Triangle A s s s r r (A.converse s s r))
    (hs : OutSquare r = InSquare r) (a y z : I → X s)
    (hy : ∀ j, Edge r (a j) (y j)) (hz : ∀ j, Edge r (a j) (z j)) :
    ∃ w t : I → X s, ∀ j, Edge r (a j) (w j) ∧ Edge r (a j) (t j) ∧
      Edge r (y j) (w j) ∧ Edge r (w j) (t j) ∧ Edge r (t j) (z j) := by
  classical
  choose w t hw ht hyw hwt htz using fun j => outgoing hn hh hm hc hs (hy j) (hz j)
  exact ⟨w,t,fun j => ⟨hw j,ht j,hyw j,hwt j,htz j⟩⟩

/-- Simultaneous movement in an arbitrary product of incoming cones. -/
theorem simultaneous_incoming {I : Type i} {r : A.Colour s s}
    (hm : Triangle A s s s r r r) (hc : Triangle A s s s r r (A.converse s s r))
    (a y z : I → X s) (hy : ∀ j, Edge r (y j) (a j)) (hz : ∀ j, Edge r (z j) (a j)) :
    ∃ w t : I → X s, ∀ j, Edge r (w j) (a j) ∧ Edge r (t j) (a j) ∧
      Edge r (y j) (w j) ∧ Edge r (w j) (t j) ∧ Edge r (t j) (z j) := by
  classical
  choose w t hw ht hyw hwt htz using fun j => incoming hn hh hm hc (hy j) (hz j)
  exact ⟨w,t,fun j => ⟨hw j,ht j,hyw j,hwt j,htz j⟩⟩

end NspFormalization.ReversalCones
