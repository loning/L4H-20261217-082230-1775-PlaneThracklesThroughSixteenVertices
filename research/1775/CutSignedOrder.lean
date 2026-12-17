import CutEndpointSlopes

open Set Filter
open scoped Topology

namespace ThrackleGeometry

/-- Compare two exits at either signed normal level. The comparisons are in
opposite horizontal directions on the two sides of the cut. -/
theorem cutEndpoint_order_of_signed_slopes
    {x₁ y₁ x₂ y₂ : ℝ → ℝ} {t₁ t₂ a₁ a₂ b₁ b₂ : ℝ}
    (hx₁ : HasDerivAt x₁ a₁ t₁) (hy₁ : HasDerivAt y₁ b₁ t₁)
    (hx₂ : HasDerivAt x₂ a₂ t₂) (hy₂ : HasDerivAt y₂ b₂ t₂)
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (horder : a₁ / b₁ < a₂ / b₂) :
    ∃ U V : Set ℝ, IsOpen U ∧ t₁ ∈ U ∧ IsOpen V ∧ t₂ ∈ V ∧
      ∀ u ∈ U, ∀ v ∈ V, u ≠ t₁ → v ≠ t₂ →
      y₁ u - y₁ t₁ = y₂ v - y₂ t₂ →
      (0 < y₂ v - y₂ t₂ → x₁ u - x₁ t₁ < x₂ v - x₂ t₂) ∧
      (y₂ v - y₂ t₂ < 0 → x₂ v - x₂ t₂ < x₁ u - x₁ t₁) := by
  obtain ⟨mid,hm₁,hm₂⟩ := exists_between horder
  have h₁ := (cutEndpoint_tendsto_displacement_ratio hx₁ hy₁ hb₁).eventually_lt_const hm₁
  have h₂ := (cutEndpoint_tendsto_displacement_ratio hx₂ hy₂ hb₂).eventually_const_lt hm₂
  obtain ⟨U,hU,hUo,hUt⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h₁)
  obtain ⟨V,hV,hVo,hVt⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h₂)
  refine ⟨U,V,hUo,hUt,hVo,hVt,?_⟩
  intro u hu v hv hu' hv' hlevels
  have h := (hU hu (show u ∈ ({t₁} : Set ℝ)ᶜ from hu')).trans
    (hV hv (show v ∈ ({t₂} : Set ℝ)ᶜ from hv'))
  rw [hlevels] at h
  refine ⟨fun hp => (div_lt_div_iff_of_pos_right hp).mp h,fun hn => ?_⟩
  by_contra! hle
  rcases hle.eq_or_lt with heq | hlt
  · rw [heq] at h
    exact (lt_irrefl _ h)
  · exact lt_asymm h (div_lt_div_of_neg_of_lt hn hlt)

#print axioms cutEndpoint_order_of_signed_slopes

end ThrackleGeometry
