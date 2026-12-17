import CutNormalAngle

open Set

namespace ThrackleGeometry

/-- The counterclockwise separation of two principal argument representatives. -/
noncomputable def ccwSeparation (base angle : ℝ) : ℝ :=
  if angle < base then angle - base + 2 * Real.pi else angle - base

theorem ccwSeparation_mem_Ico {base angle : ℝ}
    (hb : base ∈ Ioc (-Real.pi) Real.pi) (ha : angle ∈ Ioc (-Real.pi) Real.pi) :
    ccwSeparation base angle ∈ Ico 0 (2 * Real.pi) := by
  unfold ccwSeparation
  split
  · rename_i h
    exact ⟨by linarith [ha.1,hb.2],by linarith⟩
  · rename_i h
    exact ⟨sub_nonneg.mpr (le_of_not_gt h),by linarith [ha.2,hb.1]⟩

theorem ccwSeparation_coe (base angle : ℝ) :
    (ccwSeparation base angle : Real.Angle) = (angle : Real.Angle) - base := by
  unfold ccwSeparation
  split
  · rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero, Real.Angle.coe_sub]
  · exact Real.Angle.coe_sub _ _

theorem eq_of_same_angle_in_turn {x y : ℝ} (hx : x ∈ Ico 0 (2 * Real.pi))
    (hy : y ∈ Ico 0 (2 * Real.pi)) (h : (x : Real.Angle) = y) : x = y := by
  obtain ⟨k,hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
  rcases lt_trichotomy k 0 with hneg | hz | hpos
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have hb := mul_le_mul_of_nonneg_left hk' (show 0 ≤ 2 * Real.pi by positivity)
    linarith [hx.1, hy.2]
  · simp [hz] at hk
    linarith
  · have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hb := mul_le_mul_of_nonneg_left hk' (show 0 ≤ 2 * Real.pi by positivity)
    linarith [hx.2, hy.1]

/-- A rotation changes principal representatives but preserves the
counterclockwise separation measured from the rotated starting ray. -/
theorem ccwSeparation_eq_of_rotation {b a b' a' : ℝ}
    (hb : b ∈ Ioc (-Real.pi) Real.pi) (ha : a ∈ Ioc (-Real.pi) Real.pi)
    (hb' : b' ∈ Ioc (-Real.pi) Real.pi) (ha' : a' ∈ Ioc (-Real.pi) Real.pi)
    (h : (a : Real.Angle) - b = (a' : Real.Angle) - b') :
    ccwSeparation b a = ccwSeparation b' a' := by
  apply eq_of_same_angle_in_turn (ccwSeparation_mem_Ico hb ha) (ccwSeparation_mem_Ico hb' ha')
  rw [ccwSeparation_coe, ccwSeparation_coe, h]

#print axioms ccwSeparation_eq_of_rotation

end ThrackleGeometry
