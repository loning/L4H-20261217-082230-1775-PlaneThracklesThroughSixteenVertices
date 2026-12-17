import NormalCrossingSign

open Set Filter Metric
open scoped Topology

namespace ThrackleGeometry

/-- A strictly positive strict derivative gives strict monotonicity on one open
interval. The estimate compares two parameters in that interval directly. -/
theorem strictMonoOn_of_positive_strict_derivative
    {f : ℝ → ℝ} {t d : ℝ} (hf : HasStrictDerivAt f d t) (hd : 0 < d) :
    ∃ ε > 0, StrictMonoOn f (Ioo (t - ε) (t + ε)) := by
  obtain ⟨ε,hε,hball⟩ := eventually_nhds_iff_ball.mp
    (hf.hasStrictFDerivAt.isLittleO.bound (show 0 < d / 2 by positivity))
  refine ⟨ε,hε,?_⟩
  intro a ha b hb hab
  have ha' : a ∈ ball t ε := by rwa [Real.ball_eq_Ioo]
  have hb' : b ∈ ball t ε := by rwa [Real.ball_eq_Ioo]
  have hpair : (b,a) ∈ ball (t,t) ε := by
    rw [← ball_prod_same]
    exact ⟨hb',ha'⟩
  have hbound := hball (b,a) hpair
  change ‖f b - f a - (ContinuousLinearMap.toSpanSingleton ℝ d) (b-a)‖ ≤ _ at hbound
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hab)] at hbound
  have hlow := (le_abs_self (-(f b - f a - (b - a) * d))).trans
    (by simpa only [abs_neg] using hbound)
  have hprod : 0 < (d / 2) * (b - a) := mul_pos (by positivity) (sub_pos.mpr hab)
  linarith

#print axioms strictMonoOn_of_positive_strict_derivative

end ThrackleGeometry
