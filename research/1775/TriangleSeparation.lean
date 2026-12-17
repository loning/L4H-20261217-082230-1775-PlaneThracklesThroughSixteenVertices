import TriangleJordan
import Schoenflies.JordanClosed

open Set

namespace ThrackleGeometry

theorem embedded_circle_separates {γ : AddCircle (3 : ℝ) → P30}
    (hγ : Continuous γ) (hinj : Function.Injective γ) :
    ∃ C : Set Schoenflies.Plane, Schoenflies.IsSeparating C ∧
      C = (fun x : P30 => WithLp.toLp 2 ((finTwoArrowEquiv ℝ).symm x)) '' range γ := by
  exact ⟨_, Schoenflies.jordan_curve_theorem (embedded_circle_isJordanCurve hγ hinj), rfl⟩

#print axioms embedded_circle_separates

end ThrackleGeometry
