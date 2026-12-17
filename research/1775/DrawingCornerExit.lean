import DrawingCornerCoordinates
import CutEndpointStrip

open Set SmoothCrossings Filter
open scoped Topology

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

theorem drawing_corner_normal_sign
    (h : drawing30 p a b c) (r i : Fin m) (v : Fin n)
    (hi : incident a b v i) (hr : incident a b v r)
    (e : OpenPartialHomeomorph Plane Plane)
    (hsource : ∀ t ∈ Icc (0 : ℝ) 1, (t,0) ∈ e.source)
    (heq : (e : Plane → Plane) = normalCoordinates (c r))
    {dy : ℝ}
    (hy : HasStrictDerivAt (fun t => (e.symm (outwardArc a c v i t)).2) dy 0) :
    let s : ℝ := if a r = v then 0 else 1
    0 < dy ↔ 0 < crossingDet (deriv (c r) s) (outgoingTangent a c v i) := by
  dsimp only
  let s : ℝ := if a r = v then 0 else 1
  let f := outwardArc a c v i
  let g := c r
  have hs : s ∈ Icc 0 1 := by unfold s; split <;> norm_num
  have hreg : deriv g s ≠ 0 := (h.2.2.2.1 r).2.2.2.2.1 _ hs
  have hg : ContDiff ℝ 2 g := (h.2.2.2.1 r).2.2.1.of_le (by simp)
  have hc : g s = p v := by
    by_cases ht : a r = v
    · simpa [g,s,ht] using (h.2.2.2.1 r).1.trans (congrArg p ht)
    · simpa [g,s,ht] using (h.2.2.2.1 r).2.1.trans (congrArg p (hr.resolve_left ht))
  have hf : HasStrictDerivAt f (deriv f 0) 0 :=
    ((outwardArc_contDiff h v i).contDiffAt.hasStrictFDerivAt (by decide)).hasStrictDerivAt
  have hmeet : f 0 = g s := (outwardArc_zero h hi).trans hc.symm
  have hdy := normalCoordinate_crossing_strict_derivative g f hg s 0 hreg hf hmeet e
    (hsource _ hs) heq
  rw [show dy = _ from hy.hasDerivAt.unique hdy.hasDerivAt, outwardArc_deriv_zero]
  have hS : 0 < (deriv g s).1 ^ 2 + (deriv g s).2 ^ 2 :=
    (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne fun h =>
      hreg (Prod.ext (sq_add_sq_eq_zero.mp h.symm).1 (sq_add_sq_eq_zero.mp h.symm).2)
  exact div_pos_iff_of_pos_right hS

#print axioms drawing_corner_normal_sign

end ThrackleGeometry
