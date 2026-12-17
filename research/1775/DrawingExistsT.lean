import DrawingConditionT

open Thrackle

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

theorem exists_drawing_pattern_satisfying_T (h : drawing30 p a b c) :
    ∃ (d : Fin m → ℝ → P30) (hd : drawing30 p a b d)
      (hgp : noTripleOn d Finset.univ),
      ∀ u i j r, IsTriangle (drawingInstance a b (drawingRotations hd)) u i j r →
        T (tangentialDrawingPattern hd hgp) u i j r := by
  obtain ⟨d,hd,hgp⟩ := exists_drawing_without_interior_triple h
  exact ⟨d,hd,hgp,drawingPattern_satisfies_T hd hgp (drawingRotations hd)⟩

#print axioms exists_drawing_pattern_satisfying_T

end ThrackleGeometry
