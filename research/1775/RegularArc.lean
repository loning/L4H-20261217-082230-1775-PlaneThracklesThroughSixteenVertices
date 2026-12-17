import SmoothCrossings
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open Set Metric
open scoped Topology

namespace SmoothCrossings

/-- An injective regular arc on the unit interval has a uniform lower
bound on its secant slopes. -/
theorem regular_arc_secant_lower (g : ℝ → Plane) (hg : ContDiff ℝ 1 g)
    (hi : InjOn g (Icc 0 1)) (hnz : ∀ x ∈ Icc 0 1, deriv g x ≠ 0) :
    ∃ k : ℝ, 0 < k ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      k * ‖x-y‖ ≤ ‖g x - g y‖ := by
  let I := Icc (0 : ℝ) 1
  have hI : IsCompact I := isCompact_Icc
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  obtain ⟨u,hu,humin⟩ := hI.exists_isMinOn ⟨0,h0⟩ hg.continuous_deriv_one.norm.continuousOn
  let k := ‖deriv g u‖ / 2
  have hk : 0 < k := div_pos (norm_pos_iff.mpr (hnz u hu)) (by norm_num)
  have localBound (x : I) : ∃ r : ℝ, 0 < r ∧ ∀ z ∈ ball ((x : ℝ), (x : ℝ)) r,
      k * ‖z.1-z.2‖ ≤ ‖g z.1 - g z.2‖ := by
    have hstrict := hg.contDiffAt.hasStrictDerivAt (x := (x : ℝ)) one_ne_zero
    have he := hstrict.hasStrictFDerivAt.isLittleO.bound hk
    obtain ⟨r,hr,h⟩ := eventually_nhds_iff_ball.mp he
    refine ⟨r,hr,fun z hz => ?_⟩
    have hsmall : ‖g z.1 - g z.2 - (z.1 - z.2) • deriv g x‖ ≤ k * ‖z.1-z.2‖ := by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply] using h z hz
    have hlarge : (2*k) * ‖z.1-z.2‖ ≤ ‖(z.1-z.2) • deriv g x‖ := by
      rw [norm_smul, mul_comm (2*k)]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hx : ‖deriv g u‖ ≤ ‖deriv g x‖ := humin x.property
      dsimp [k]
      linarith
    have htriangle := norm_sub_norm_le ((z.1-z.2) • deriv g x) (g z.1 - g z.2)
    rw [norm_sub_rev ((z.1-z.2) • deriv g x)] at htriangle
    linarith
  choose r hr hloc using localBound
  let V : Set Plane := ⋃ x : I, ball ((x : ℝ), (x : ℝ)) (r x)
  have hV : IsOpen V := isOpen_iUnion fun _ => isOpen_ball
  have hdiag (x : ℝ) (hx : x ∈ I) : (x,x) ∈ V :=
    mem_iUnion.mpr ⟨⟨x,hx⟩, mem_ball_self (hr ⟨x,hx⟩)⟩
  let Δ (z : Plane) := g z.1 - g z.2
  have hcompact : IsCompact ((I ×ˢ I) \ V) := (hI.prod hI).diff hV
  have hclosed : IsClosed (Δ '' ((I ×ˢ I) \ V)) :=
    (hcompact.image ((hg.continuous.comp continuous_fst).sub
      (hg.continuous.comp continuous_snd))).isClosed
  have hzero : (0 : Plane) ∉ Δ '' ((I ×ˢ I) \ V) := by
    rintro ⟨z,hz,he⟩
    apply hz.2
    have hxy := hi hz.1.1 hz.1.2 (sub_eq_zero.mp he)
    obtain ⟨x,y⟩ := z
    change x = y at hxy
    subst y
    exact hdiag x hz.1.1
  obtain ⟨ε,hε,hball⟩ := isOpen_iff.mp hclosed.isOpen_compl (0 : Plane) hzero
  refine ⟨min k ε, lt_min hk hε, fun x hx y hy => ?_⟩
  by_cases hz : (x,y) ∈ V
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans
      (hloc i (x,y) hi)
  · have hsep : ε ≤ ‖g x-g y‖ := by
      by_contra! h
      exact hball (show Δ (x,y) ∈ ball 0 ε by simpa [Δ,mem_ball] using h)
        ⟨(x,y),⟨⟨hx,hy⟩,hz⟩,rfl⟩
    have hn : ‖x-y‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hx.1,hy.2], by linarith [hx.2,hy.1]⟩
    calc min k ε * ‖x-y‖ ≤ ε * ‖x-y‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hn hε.le
      _ ≤ ‖g x - g y‖ := by simpa only [mul_one] using hsep

#print axioms regular_arc_secant_lower

end SmoothCrossings
