import CutCyclicAngle

open Set

namespace ThrackleGeometry

/-- In the clockwise traversal of an end of the cut, the second horizontal
side is the upper side at the tail and the lower side at the head. -/
def cornerSecondSide (tail : Bool) (z : ℂ) : Prop :=
  if tail then 0 < z.im else z.im < 0

/-- At either end of the cut, clockwise order of incident directions is
given by the side and then by the horizontal-to-vertical slope. -/
theorem corner_direction_order (tail : Bool) {z w : ℂ}
    (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    let start := if tail then 0 else Real.pi
    ccwSeparation start w.arg < ccwSeparation start z.arg ↔
      (¬ cornerSecondSide tail z ∧ cornerSecondSide tail w) ∨
        ((cornerSecondSide tail z ↔ cornerSecondSide tail w) ∧ z.re / z.im < w.re / w.im) := by
  have upper {p : ℂ} (hp : 0 < p.im) : 0 < p.arg ∧ p.arg < Real.pi :=
    ⟨(Complex.arg_nonneg_iff.mpr hp.le).lt_of_ne
      (fun h => hp.ne' (Complex.arg_eq_zero_iff.mp h.symm).2),
      Complex.arg_lt_pi_iff.mpr (Or.inr hp.ne')⟩
  have lower {p : ℂ} (hp : p.im < 0) : -Real.pi < p.arg ∧ p.arg < 0 :=
    ⟨Complex.neg_pi_lt_arg p,Complex.arg_neg_iff.mpr hp⟩
  have hπ := Real.pi_pos
  cases tail
  · have hel (p : ℂ) (hp : p.im ≠ 0) : ccwSeparation Real.pi p.arg = p.arg + Real.pi := by
      have hlt := Complex.arg_lt_pi_iff.mpr (Or.inr hp)
      simp only [ccwSeparation,ite_eq_left hlt]
      ring
    simp only [Bool.false_eq_true, ite_false, hel _ hz, hel _ hw, add_lt_add_iff_right,
      cornerSecondSide]
    rcases lt_or_gt_of_ne hz with hz' | hz' <;> rcases lt_or_gt_of_ne hw with hw' | hw'
    · simp only [hz', hw', not_true_eq_false, false_and, false_or, true_and]
      exact arg_lower_order_iff hw' hz'
    · simp [hz',hw'.not_gt,show ¬ w.arg < z.arg by linarith [(upper hw').1,(lower hz').2]]
    · simp [hz'.not_gt,hw',show w.arg < z.arg by linarith [(lower hw').2,(upper hz').1]]
    · simp only [hz'.not_gt, hw'.not_gt, not_false_eq_true, and_false, false_or,
        not_false_eq_true, true_and]
      exact arg_upper_order_iff hw' hz'
  · simp only [ite_true, cornerSecondSide]
    rcases lt_or_gt_of_ne hz with hz' | hz' <;> rcases lt_or_gt_of_ne hw with hw' | hw'
    · simp only [ccwSeparation,(lower hz').2,(lower hw').2,ite_eq_left,
        hz'.not_gt,hw'.not_gt,not_false_eq_true,and_false,false_or,true_and]
      rw [add_lt_add_iff_right]
      simpa only [sub_zero] using arg_lower_order_iff hw' hz'
    · simp [ccwSeparation,(lower hz').2,(upper hw').1.not_gt,hz'.not_gt,hw']
      linarith [(lower hz').1,(upper hw').2]
    · simp [ccwSeparation,(upper hz').1.not_gt,(lower hw').2,hz',hw'.not_gt]
      linarith [(upper hz').2,(lower hw').1]
    · simp only [ccwSeparation,(upper hz').1.not_gt,(upper hw').1.not_gt,
        sub_zero,hz',hw',not_true_eq_false,false_and,false_or,true_and]
      exact arg_upper_order_iff hw' hz'

#print axioms corner_direction_order

end ThrackleGeometry
