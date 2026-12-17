import TwoRayDerivative
import CutCyclicAngle

open Set SmoothCrossings

namespace ThrackleGeometry

theorem crossingDet_as_sin (u w : Plane) :
    crossingDet u w =
      ‖planeToComplex u‖ * ‖planeToComplex w‖ *
        Real.sin ((planeToComplex w).arg - (planeToComplex u).arg) := by
  have hux := Complex.norm_mul_cos_arg (planeToComplex u)
  have huy := Complex.norm_mul_sin_arg (planeToComplex u)
  have hwx := Complex.norm_mul_cos_arg (planeToComplex w)
  have hwy := Complex.norm_mul_sin_arg (planeToComplex w)
  unfold crossingDet
  change (planeToComplex u).re * (planeToComplex w).im -
    (planeToComplex u).im * (planeToComplex w).re = _
  rw [← hux,← huy,← hwx,← hwy, Real.sin_sub]
  ring

theorem crossingDet_positive_iff_ccw {u w : Plane} (hu : u ≠ 0) (hw : w ≠ 0) :
    0 < crossingDet u w ↔
      ccwSeparation (planeToComplex u).arg (planeToComplex w).arg ∈ Ioo 0 Real.pi := by
  let x := (planeToComplex u).arg
  let y := (planeToComplex w).arg
  let s := ccwSeparation x y
  have hs := ccwSeparation_mem_Ico (Complex.arg_mem_Ioc (planeToComplex u))
    (Complex.arg_mem_Ioc (planeToComplex w))
  change s ∈ Ico 0 (2*Real.pi) at hs
  have hsin : Real.sin s = Real.sin (y-x) := by
    unfold s ccwSeparation
    split
    · exact Real.sin_add_two_pi _
    · rfl
  have hn {v : Plane} (hv : v ≠ 0) : 0 < ‖planeToComplex v‖ := by
    apply norm_pos_iff.mpr
    intro h
    exact hv (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
  rw [crossingDet_as_sin, ← hsin]
  change 0 < ‖planeToComplex u‖ * ‖planeToComplex w‖ * Real.sin s ↔ s ∈ Ioo 0 Real.pi
  rw [mul_pos_iff_of_pos_left (mul_pos (hn hu) (hn hw))]
  refine ⟨fun h => ?_, Real.sin_pos_of_mem_Ioo⟩
  have hs0 : 0 < s := hs.1.lt_of_ne (fun he => by rw [← he,Real.sin_zero] at h; exact lt_irrefl _ h)
  refine ⟨hs0, ?_⟩
  by_contra! he
  have hsn : Real.sin s ≤ 0 := by
    rcases he.eq_or_lt with heq | hlt
    · rw [← heq,Real.sin_pi]
    · have hsub := Real.sin_pos_of_pos_of_lt_pi (x := s-Real.pi) (by linarith) (by linarith [hs.2])
      rw [Real.sin_sub_pi] at hsub
      linarith
  exact h.not_ge hsn

#print axioms crossingDet_positive_iff_ccw

end ThrackleGeometry
