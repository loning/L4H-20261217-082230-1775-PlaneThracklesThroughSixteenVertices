import CutCornerOrder
import CutNormalAngle

open SmoothCrossings Set

namespace ThrackleGeometry

lemma planeToComplex_ne_zero {z : Plane} (hz : z ≠ 0) : planeToComplex z ≠ 0 := by
  intro h
  exact hz (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))

private lemma arg_cutBase {v : Plane} (hv : v ≠ 0) (tail : Bool) :
    (Complex.arg (planeToComplex (if tail then v else -v)) : Real.Angle) =
      (Complex.arg (planeToComplex v) : Real.Angle) +
        ((if tail then 0 else Real.pi : ℝ) : Real.Angle) := by
  cases tail
  · have h : planeToComplex (-v) = -(planeToComplex v) := rfl
    simpa only [Bool.false_eq_true,ite_false,h] using
      Complex.arg_neg_coe_angle (planeToComplex_ne_zero hv)
  · simp

/-- At either end of a cut, measuring the angle from the outgoing cut edge
gives the same separation in the plane and in the normal chart. -/
theorem cut_corner_angle_separation (tail : Bool) {v z : Plane} (hv : v ≠ 0) (hz : z ≠ 0) :
    ccwSeparation (Complex.arg (planeToComplex (if tail then v else -v)))
      (Complex.arg (planeToComplex (z.1 • v + z.2 • quarterTurn v))) =
    ccwSeparation (if tail then 0 else Real.pi) (Complex.arg (planeToComplex z)) := by
  have hbase : (if tail then 0 else Real.pi) ∈ Ioc (-Real.pi) Real.pi := by
    cases tail <;> simp [Real.pi_pos, Real.pi_pos.le]
  apply ccwSeparation_eq_of_rotation (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _)
    hbase (Complex.arg_mem_Ioc _)
  rw [complex_arg_of_normal_derivative v z hv hz, arg_cutBase hv]
  abel

#print axioms cut_corner_angle_separation

end ThrackleGeometry
