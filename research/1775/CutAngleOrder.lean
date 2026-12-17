import VertexAngles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

namespace ThrackleGeometry

/-- In the upper half-plane the argument is the complement of the
arctangent of the horizontal coordinate divided by the vertical one. -/
theorem arg_upper_of_slope (z : ℂ) (hz : 0 < z.im) :
    z.arg = Real.pi / 2 - Real.arctan (z.re / z.im) := by
  have hlo : 0 < z.arg := (Complex.arg_nonneg_iff.mpr hz.le).lt_of_ne
    (fun h => hz.ne' (Complex.arg_eq_zero_iff.mp h.symm).2)
  have hhi : z.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')
  have htan : Real.tan (Real.pi / 2 - z.arg) = z.re / z.im := by
    rw [Real.tan_pi_div_two_sub, Complex.tan_arg, inv_div]
  have h := Real.arctan_tan (x := Real.pi / 2 - z.arg) (by linarith) (by linarith)
  rw [htan] at h
  linarith

/-- Comparing two directions on the upper side is equivalent to comparing
their slopes in reverse order. -/
theorem arg_upper_order_iff {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    z.arg < w.arg ↔ w.re / w.im < z.re / z.im := by
  rw [arg_upper_of_slope z hz,arg_upper_of_slope w hw]
  exact sub_lt_sub_iff_left _ |>.trans Real.arctan_lt_arctan_iff

/-- The same slope comparison applies on the lower side. -/
theorem arg_lower_order_iff {z w : ℂ} (hz : z.im < 0) (hw : w.im < 0) :
    z.arg < w.arg ↔ w.re / w.im < z.re / z.im := by
  have hnz : 0 < (-z).im := by simpa using neg_pos.mpr hz
  have hnw : 0 < (-w).im := by simpa using neg_pos.mpr hw
  have h := arg_upper_order_iff hnz hnw
  simpa only [Complex.arg_neg_eq_arg_add_pi_of_im_neg hz,
    Complex.arg_neg_eq_arg_add_pi_of_im_neg hw,add_lt_add_iff_right,
    Complex.neg_re,Complex.neg_im,neg_div_neg_eq] using h

#print axioms arg_upper_order_iff
#print axioms arg_lower_order_iff

end ThrackleGeometry
