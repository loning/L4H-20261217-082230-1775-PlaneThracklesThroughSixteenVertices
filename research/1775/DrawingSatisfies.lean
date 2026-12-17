import DrawingConditionK1
import DrawingConditionK2
import DrawingExistsT

open Thrackle

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

/-- After removing interior triple points, the same graph has a smooth
drawing whose extracted pattern satisfies the three conditions used by
Filković's certificate encoding. -/
theorem exists_drawing_pattern_satisfies (h : drawing30 p a b c) :
    ∃ (d : Fin m → ℝ → P30) (hd : drawing30 p a b d)
      (hgp : noTripleOn d Finset.univ), Satisfies (tangentialDrawingPattern hd hgp) := by
  obtain ⟨d,hd,hgp,hT⟩ := exists_drawing_pattern_satisfying_T h
  refine ⟨d,hd,hgp,⟨?_,?_,hT⟩⟩
  · intro r hr
    exact drawing_condition_K1 hd hgp ⟨r,by simpa only [drawingInstance_m] using hr⟩
  · intro r hr
    exact drawing_condition_K2 hd hgp ⟨r,by simpa only [drawingInstance_m] using hr⟩

#print axioms exists_drawing_pattern_satisfies

end ThrackleGeometry
