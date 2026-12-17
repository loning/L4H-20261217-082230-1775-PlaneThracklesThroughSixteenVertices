import VertexAngles
import Mathlib.Analysis.Calculus.Deriv.Shift

open Set SmoothCrossings

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

/-- Measure the parameter away from an incident vertex. -/
def outwardArc (a : Fin m → Fin n) (c : Fin m → ℝ → P30)
    (v : Fin n) (i : Fin m) (t : ℝ) : P30 :=
  if a i = v then c i t else c i (1 - t)

theorem outwardArc_zero (h : drawing30 p a b c) {v : Fin n} {i : Fin m}
    (hi : incident a b v i) :
    outwardArc a c v i 0 = p v := by
  by_cases he : a i = v
  · simpa [outwardArc,he] using (h.2.2.2.1 i).1.trans (congrArg p he)
  · simpa [outwardArc,he] using (h.2.2.2.1 i).2.1.trans (congrArg p (hi.resolve_left he))

theorem outwardArc_contDiff (h : drawing30 p a b c) (v : Fin n) (i : Fin m) :
    ContDiff ℝ 1 (outwardArc a c v i) := by
  have hc : ContDiff ℝ 1 (c i) := (h.2.2.2.1 i).2.2.1.of_le (by simp)
  by_cases he : a i = v
  · have hfun : outwardArc a c v i = c i := by funext t; simp [outwardArc,he]
    exact hfun ▸ hc
  · have hr : ContDiff ℝ 1 (fun t : ℝ => 1 - t) := contDiff_const.sub contDiff_id
    have hfun : outwardArc a c v i = fun t => c i (1 - t) := by
      funext t
      simp [outwardArc,he]
    exact hfun ▸ hc.comp hr

theorem outwardArc_deriv_zero (v : Fin n) (i : Fin m) :
    deriv (outwardArc a c v i) 0 = outgoingTangent a c v i := by
  by_cases he : a i = v
  · have hfun : outwardArc a c v i = c i := by funext t; simp [outwardArc,he]
    rw [hfun]
    have hT : outgoingTangent a c v i = deriv (c i) 0 := by
      change (if a i = v then (1 : ℝ) else -1) •
        deriv (c i) (if a i = v then 0 else 1) = _
      simp [he]
    exact hT.symm
  · have hfun : outwardArc a c v i = fun t => c i (1 - t) := by
      funext t
      simp [outwardArc,he]
    rw [hfun,deriv_comp_const_sub,sub_zero]
    have hT : outgoingTangent a c v i = -deriv (c i) 1 := by
      change (if a i = v then (1 : ℝ) else -1) •
        deriv (c i) (if a i = v then 0 else 1) = _
      simp [he]
    exact hT.symm

#print axioms outwardArc_deriv_zero

end ThrackleGeometry
