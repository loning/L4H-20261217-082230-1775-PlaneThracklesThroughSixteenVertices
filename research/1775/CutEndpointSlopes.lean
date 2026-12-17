import NormalCrossingSign

open Set Filter
open scoped Topology

namespace ThrackleGeometry

/-- The horizontal displacement divided by the normal displacement tends to
the ratio of the two velocities at an endpoint of the cut. -/
theorem cutEndpoint_tendsto_displacement_ratio {x y : ℝ → ℝ} {t dx dy : ℝ}
    (hx : HasDerivAt x dx t) (hy : HasDerivAt y dy t) (hdy : dy ≠ 0) :
    Tendsto (fun u => (x u - x t) / (y u - y t)) (𝓝[≠] t) (𝓝 (dx / dy)) := by
  have hp : ∀ᶠ u in 𝓝[≠] t, u ≠ t := by
    exact (self_mem_nhdsWithin (s := ({t} : Set ℝ)ᶜ) (a := t))
  have hratio := hx.tendsto_slope.div hy.tendsto_slope hdy
  apply hratio.congr'
  filter_upwards [hp] with u hu
  change slope x t u / slope y t u = _
  simp only [slope_def_field]
  exact div_div_div_cancel_right₀ (sub_ne_zero.mpr hu) _ _

/-- Two distinct limiting slopes put the points on a common positive normal
level in strict horizontal order for all sufficiently small parameters. -/
theorem cutEndpoint_order_of_slopes {x₁ y₁ x₂ y₂ : ℝ → ℝ} {t₁ t₂ a₁ a₂ b₁ b₂ : ℝ}
    (hx₁ : HasDerivAt x₁ a₁ t₁) (hy₁ : HasDerivAt y₁ b₁ t₁)
    (hx₂ : HasDerivAt x₂ a₂ t₂) (hy₂ : HasDerivAt y₂ b₂ t₂)
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (horder : a₁ / b₁ < a₂ / b₂) :
    ∀ᶠ u in 𝓝 t₁, ∀ᶠ v in 𝓝 t₂, u ≠ t₁ → v ≠ t₂ →
      y₁ u - y₁ t₁ = y₂ v - y₂ t₂ → 0 < y₂ v - y₂ t₂ →
        x₁ u - x₁ t₁ < x₂ v - x₂ t₂ := by
  obtain ⟨mid,hmid₁,hmid₂⟩ := exists_between horder
  have h₁ := (cutEndpoint_tendsto_displacement_ratio hx₁ hy₁ hb₁).eventually_lt_const hmid₁
  have h₂ := (cutEndpoint_tendsto_displacement_ratio hx₂ hy₂ hb₂).eventually_const_lt hmid₂
  filter_upwards [eventually_nhdsWithin_iff.mp h₁] with u hu
  filter_upwards [eventually_nhdsWithin_iff.mp h₂] with v hv hune hvne hlevels hlevel
  have he₁ : u ∈ ({t₁} : Set ℝ)ᶜ := hune
  have he₂ : v ∈ ({t₂} : Set ℝ)ᶜ := hvne
  have h := (hu he₁).trans (hv he₂)
  rw [hlevels] at h
  exact (div_lt_div_iff_of_pos_right hlevel).mp h

#print axioms cutEndpoint_order_of_slopes

end ThrackleGeometry
