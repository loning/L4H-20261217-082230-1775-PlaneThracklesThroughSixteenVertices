import NormalCrossingSign

open Set Filter
open scoped Topology

namespace ThrackleGeometry

/-- A nonzero normal velocity bounds the tangential displacement by a fixed
multiple of the normal displacement near the meeting. -/
theorem local_displacement_le_vertical {x y : ℝ → ℝ} {t dx dy : ℝ}
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) (hdy : dy ≠ 0) :
    ∃ M > 0, ∀ᶠ u in 𝓝 t, |x u - x t| ≤ M * |y u - y t| := by
  let M := (|dx| + 1) / (|dy| / 2)
  have hypos : 0 < |dy| := abs_pos.mpr hdy
  have hyhalf : 0 < |dy| / 2 := by positivity
  have hxbound : ∀ᶠ u in 𝓝[≠] t, |slope x t u| < |dx| + 1 :=
    hx.tendsto_slope.abs.eventually_lt_const (by linarith)
  have hybound : ∀ᶠ u in 𝓝[≠] t, |dy| / 2 < |slope y t u| :=
    hy.tendsto_slope.abs.eventually_const_lt (by linarith)
  refine ⟨M, div_pos (by positivity) hyhalf, ?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp (hxbound.and hybound)] with u hu
  by_cases eq : u = t
  · simp [eq]
  · have h := hu (by simpa using eq)
    have hden : 0 < |u - t| := abs_pos.mpr (sub_ne_zero.mpr eq)
    simp only [slope_def_field, abs_div] at h
    have hx' := (div_lt_iff₀ hden).mp h.1
    have hy' := (lt_div_iff₀ hden).mp h.2
    have hb : (|dx| + 1) * |u - t| ≤ M * |y u - y t| := by
      unfold M
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hyhalf).mpr
      nlinarith [mul_le_mul_of_nonneg_left hy'.le (show 0 ≤ |dx| + 1 by positivity)]
    exact hx'.le.trans hb

#print axioms local_displacement_le_vertical

end ThrackleGeometry
