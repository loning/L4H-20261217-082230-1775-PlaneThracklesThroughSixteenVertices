import CutAngleOrder
import NormalCoordinates

open SmoothCrossings

namespace ThrackleGeometry

def planeToComplex (z : Plane) : ℂ := ⟨z.1, z.2⟩

/-- The strict derivative in normal coordinates is multiplication by the
directed tangent under the identification of the real plane with ℂ. -/
theorem normal_derivative_as_complex_mul (v z : Plane) :
    planeToComplex (z.1 • v + z.2 • quarterTurn v) =
      planeToComplex v * planeToComplex z := by
  apply Complex.ext
  · change z.1 * v.1 + z.2 * -v.2 = v.1 * z.1 - v.2 * z.2
    ring
  · change z.1 * v.2 + z.2 * v.1 = v.1 * z.2 + v.2 * z.1
    ring

theorem complex_arg_of_normal_derivative (v z : Plane) (hv : v ≠ 0) (hz : z ≠ 0) :
    (Complex.arg (planeToComplex (z.1 • v + z.2 • quarterTurn v)) : Real.Angle) =
      Complex.arg (planeToComplex v) + Complex.arg (planeToComplex z) := by
  have hn {x : Plane} (hx : x ≠ 0) : planeToComplex x ≠ 0 := by
    intro h
    exact hx (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
  rw [normal_derivative_as_complex_mul,Complex.arg_mul_coe_angle (hn hv) (hn hz)]

#print axioms complex_arg_of_normal_derivative

end ThrackleGeometry
