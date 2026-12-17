import TriangleSeparation
import JordanLocalRegions
import SmoothCrossings

open Set Metric SmoothCrossings

namespace ThrackleGeometry

/-- A local coordinate chart around a transverse meeting, sending the two
coordinate axes to the two original arcs. -/
theorem crossing_axis_chart (f g : ℝ → P30) (s t : ℝ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hnz : deriv g t ≠ 0) (htrans : ∀ r : ℝ, deriv f s ≠ r • deriv g t)
    (heq : f s = g t) :
    ∃ e : OpenPartialHomeomorph P30 P30, (s,t) ∈ e.source ∧
      (∀ u, e (u,t) = f u) ∧ ∀ v, e (s,v) = g v := by
  let g' : ℝ → P30 := fun v => g t - g v
  have hg' : ContDiff ℝ 1 g' := contDiff_const.sub hg
  have hderiv : deriv g' t = -deriv g t := deriv_const_sub _
  have hn' : deriv g' t ≠ 0 := hderiv ▸ neg_ne_zero.mpr hnz
  have ht' (r : ℝ) : deriv f s ≠ r • deriv g' t := by
    rw [hderiv, smul_neg, ← neg_smul]
    exact htrans (-r)
  obtain ⟨e,he,he'⟩ := local_homeomorphism_at_crossing f g' s t
    hf.contDiffAt hg'.contDiffAt hn' ht'
  refine ⟨e,he,?_,?_⟩
  · intro u
    change (e : P30 → P30) (u,t) = _
    rw [he']
    simp [g']
  · intro v
    change (e : P30 → P30) (s,v) = _
    rw [he']
    simp [g',heq]

#print axioms crossing_axis_chart

end ThrackleGeometry
