import NormalCrossingSign
import StrictDerivativeOrder

open Set Metric SmoothCrossings

namespace ThrackleGeometry

/-- On a small parameter interval, a transverse crossing goes monotonically
through the normal coordinate of the cut edge. -/
theorem normalCoordinate_crossing_monotone (g f : ℝ → Plane)
    (hg : ContDiff ℝ 2 g) (s t : ℝ) (hs : deriv g s ≠ 0)
    (hf : ContDiffAt ℝ 1 f t) (hmeet : f t = g s)
    (e : OpenPartialHomeomorph Plane Plane) (he : (s, 0) ∈ e.source)
    (heq : (e : Plane → Plane) = normalCoordinates g)
    (htrans : crossingDet (deriv g s) (deriv f t) ≠ 0) :
    ∃ η > 0,
      (StrictMonoOn (fun u => (e.symm (f u)).2) (Ioo (t - η) (t + η)) ∧
        0 < crossingDet (deriv g s) (deriv f t)) ∨
      (StrictAntiOn (fun u => (e.symm (f u)).2) (Ioo (t - η) (t + η)) ∧
          crossingDet (deriv g s) (deriv f t) < 0) := by
  let F := fun u => (e.symm (f u)).2
  let d := crossingDet (deriv g s) (deriv f t)
  let v := deriv g s
  let N := v.1 ^ 2 + v.2 ^ 2
  have hN : 0 < N := by
    by_contra! h
    have h₁ : v.1 = 0 := by dsimp [N] at h; nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have h₂ : v.2 = 0 := by dsimp [N] at h; nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    exact hs (Prod.ext h₁ h₂)
  have hF : HasStrictDerivAt F (d / N) t :=
    normalCoordinate_crossing_strict_derivative g f hg s t hs
      (hf.hasStrictFDerivAt (by decide)).hasStrictDerivAt hmeet e he heq
  change d ≠ 0 at htrans
  rcases lt_or_gt_of_ne htrans with hneg | hpos
  · obtain ⟨η,hη,hmon⟩ := strictMonoOn_of_positive_strict_derivative hF.neg
      (neg_pos.mpr (div_neg_of_neg_of_pos hneg hN))
    refine ⟨η,hη,Or.inr ⟨?_,hneg⟩⟩
    intro x hx y hy hxy
    exact neg_lt_neg_iff.mp (hmon hx hy hxy)
  · obtain ⟨η,hη,hmon⟩ := strictMonoOn_of_positive_strict_derivative hF (div_pos hpos hN)
    exact ⟨η,hη,Or.inl ⟨hmon,hpos⟩⟩

#print axioms normalCoordinate_crossing_monotone

end ThrackleGeometry
