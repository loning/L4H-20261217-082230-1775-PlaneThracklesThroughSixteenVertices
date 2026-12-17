import RegularArc
import Mathlib.Analysis.Calculus.Deriv.Mul

open Set Metric

namespace SmoothCrossings

/-- A small cutoff translation of an injective regular arc is injective and regular. -/
theorem cutoff_translation_preserves_regular_arc
    (g : ℝ → Plane) (β : ℝ → ℝ)
    (hg : ContDiff ℝ 1 g) (hβ : ContDiff ℝ 1 β)
    (hi : InjOn g (Icc 0 1)) (hnz : ∀ x ∈ Icc (0 : ℝ) 1, deriv g x ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : Plane, ‖v‖ < ε →
      InjOn (fun x => g x + β x • v) (Icc 0 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, deriv (fun u => g u + β u • v) x ≠ 0 := by
  let I := Icc (0 : ℝ) 1
  have hI : IsCompact I := isCompact_Icc
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  obtain ⟨k,hk,hsec⟩ := regular_arc_secant_lower g hg hi hnz
  obtain ⟨x,hx,hxmin⟩ := hI.exists_isMinOn ⟨0,h0⟩ hg.continuous_deriv_one.norm.continuousOn
  obtain ⟨y,hy,hymax⟩ := hI.exists_isMaxOn ⟨0,h0⟩ hβ.continuous_deriv_one.norm.continuousOn
  let M := ‖deriv β y‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hMd (u : ℝ) (hu : u ∈ I) : ‖deriv β u‖ ≤ M :=
    (show ‖deriv β u‖ ≤ ‖deriv β y‖ from hymax hu).trans (by dsimp [M]; linarith)
  let r := min k ‖deriv g x‖
  have hr : 0 < r := lt_min hk (norm_pos_iff.mpr (hnz x hx))
  refine ⟨r/M, div_pos hr hM, fun v hv => ?_⟩
  have hMv : M * ‖v‖ < r := by
    rw [mul_comm]
    exact (lt_div_iff₀ hM).mp hv
  have βlip (u : ℝ) (hu : u ∈ I) (w : ℝ) (hw : w ∈ I) :
      ‖β u - β w‖ ≤ M * ‖u-w‖ := by
    exact (convex_Icc 0 1).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hβ.differentiable one_ne_zero z) hMd hw hu
  have hpd (u : ℝ) :
      deriv (fun z => g z + β z • v) u = deriv g u + deriv β u • v :=
    ((hg.differentiable one_ne_zero u).hasDerivAt.add
      ((hβ.differentiable one_ne_zero u).hasDerivAt.smul_const v)).deriv
  constructor
  · intro u hu w hw he
    by_contra hne
    have hn : 0 < ‖u-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have heq : g u - g w = (β w - β u) • v := by rw [sub_smul]; rw [sub_eq_sub_iff_add_eq_add]; simpa [add_comm, add_left_comm] using he
    have hbound : ‖g u - g w‖ ≤ (M * ‖v‖) * ‖u-w‖ := by
      rw [heq, norm_smul, norm_sub_rev (β w)]
      calc
        ‖β u - β w‖ * ‖v‖ ≤ (M * ‖u-w‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (βlip u hu w hw) (norm_nonneg v)
        _ = _ := by ring
    exact (not_lt_of_ge (hsec u hu w hw))
      (hbound.trans_lt (mul_lt_mul_of_pos_right (hMv.trans_le (min_le_left _ _)) hn))
  · intro u hu he
    rw [hpd, add_eq_zero_iff_eq_neg] at he
    have hbound : ‖deriv g u‖ ≤ M * ‖v‖ := by
      rw [he, norm_neg, norm_smul]
      exact mul_le_mul_of_nonneg_right (hMd u hu) (norm_nonneg _)
    exact (not_lt_of_ge (hxmin hu)) (hbound.trans_lt (hMv.trans_le (min_le_right _ _)))

#print axioms cutoff_translation_preserves_regular_arc

end SmoothCrossings
