import CutSignedOrder
import CutCornerOrder

open Set Filter
open scoped Topology

namespace ThrackleGeometry

/-- On one horizontal side of the cut, the clockwise order of nearby exits
agrees with the clockwise order of their tangent directions. -/
theorem cut_corner_same_side_order
    (tail : Bool) {x₁ y₁ x₂ y₂ : ℝ → ℝ} {z w : ℂ}
    (hx₁ : HasDerivAt x₁ z.re 0) (hy₁ : HasDerivAt y₁ z.im 0)
    (hx₂ : HasDerivAt x₂ w.re 0) (hy₂ : HasDerivAt y₂ w.im 0)
    (hx0 : x₁ 0 = x₂ 0) (hy10 : y₁ 0 = 0) (hy20 : y₂ 0 = 0)
    (hz : z.im ≠ 0) (hw : w.im ≠ 0)
    (hsame : 0 < z.im ↔ 0 < w.im)
    (hangle : ccwSeparation (if tail then 0 else Real.pi) w.arg <
      ccwSeparation (if tail then 0 else Real.pi) z.arg) :
    ∃ U V : Set ℝ, IsOpen U ∧ (0 : ℝ) ∈ U ∧ IsOpen V ∧ (0 : ℝ) ∈ V ∧
      ∀ u ∈ U, ∀ v ∈ V, u ≠ 0 → v ≠ 0 → y₁ u = y₂ v →
        (0 < y₂ v → x₁ u < x₂ v) ∧ (y₂ v < 0 → x₂ v < x₁ u) := by
  have hside : cornerSecondSide tail z ↔ cornerSecondSide tail w := by
    cases tail
    · change z.im < 0 ↔ w.im < 0
      have hz' : z.im < 0 ↔ ¬ 0 < z.im := ⟨fun h => h.not_gt,
        fun h => lt_of_le_of_ne (le_of_not_gt h) hz⟩
      have hw' : w.im < 0 ↔ ¬ 0 < w.im := ⟨fun h => h.not_gt,
        fun h => lt_of_le_of_ne (le_of_not_gt h) hw⟩
      rw [hz',hw',hsame]
    · exact hsame
  have hslope : z.re / z.im < w.re / w.im := by
    rcases (corner_direction_order tail hz hw).mp hangle with hc | hc
    · exact (hc.1 (hside.mpr hc.2)).elim
    · exact hc.2
  obtain ⟨U,V,hU,hU0,hV,hV0,h⟩ :=
    cutEndpoint_order_of_signed_slopes hx₁ hy₁ hx₂ hy₂ hz hw hslope
  refine ⟨U,V,hU,hU0,hV,hV0,?_⟩
  intro u hu v hv hune hvne hlevel
  have h' := h u hu v hv hune hvne (by simpa only [hy10,hy20,sub_zero] using hlevel)
  rw [hy20,sub_zero,hx0] at h'
  exact ⟨fun hp => (sub_lt_sub_iff_right _).mp (h'.1 hp),
    fun hn => (sub_lt_sub_iff_right _).mp (h'.2 hn)⟩

#print axioms cut_corner_same_side_order

end ThrackleGeometry
