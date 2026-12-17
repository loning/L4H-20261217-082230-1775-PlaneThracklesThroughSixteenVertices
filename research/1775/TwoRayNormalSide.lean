import TwoRayDerivative
import CoordinateSector
import NormalCrossingSign

open Set SmoothCrossings ContinuousLinearMap
open scoped Topology

namespace ThrackleGeometry

private theorem crossingDet_quarterTurn_pos {v : Plane} (hv : v ≠ 0) :
    0 < crossingDet v (quarterTurn v) := by
  change 0 < v.1 * v.1 - v.2 * -v.2
  by_contra! h
  have h₁ : v.1 = 0 := by nlinarith [sq_nonneg v.1,sq_nonneg v.2]
  have h₂ : v.2 = 0 := by nlinarith [sq_nonneg v.1,sq_nonneg v.2]
  exact hv (Prod.ext h₁ h₂)

/-- A transverse displacement from the first ray enters the quadrant
on the side selected by the determinant of the two ray tangents. -/
theorem two_ray_first_normal_side (f g : ℝ → Plane) (x : ℝ)
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g 0)
    (e : OpenPartialHomeomorph Plane Plane) (he : (x,0) ∈ e.source)
    (heq : (e : Plane → Plane) = (fun z => f z.1 + (g z.2-g 0)))
    (hdet : crossingDet (deriv f x) (deriv g 0) ≠ 0) :
    let N (t : ℝ) := f x + t • quarterTurn (deriv f x)
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      N t ∈ e.target ∧
      ((0 < (e.symm (N t)).2 ↔ 0 < crossingDet (deriv f x) (deriv g 0)) ∧
       ((e.symm (N t)).2 < 0 ↔ crossingDet (deriv f x) (deriv g 0) < 0)) := by
  let N (t : ℝ) := f x + t • quarterTurn (deriv f x)
  have hNz : N 0 = e (x,0) := by rw [heq]; simp [N]
  have hN : ContDiff ℝ 1 N := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hNg : deriv N 0 = quarterTurn (deriv f x) := by
    have hD := (hasDerivAt_id (0 : ℝ)).smul_const (quarterTurn (deriv f x))
    simpa [N] using (hD.const_add (f x)).deriv
  have hf₀ : deriv f x ≠ 0 := fun h => hdet (by simp [h,crossingDet])
  have hg₀ : deriv g 0 ≠ 0 := fun h => hdet (by simp [h,crossingDet])
  have ht (k : ℝ) : deriv f x ≠ k • deriv g 0 := by
    intro h
    apply hdet
    rw [h]
    simp [crossingDet]
    ring
  obtain ⟨v,hv,hzero,hderiv⟩ := two_ray_chart_derivative_at f g N x 0 0 hf hg
    hN.contDiffAt e he heq hNz hg₀ ht
  have hd := (crossingDet_linear_coordinates (deriv f x) (deriv g 0) v).1
  rw [hv,hNg] at hd
  have hmul : 0 < v.2 * crossingDet (deriv f x) (deriv g 0) :=
    hd ▸ crossingDet_quarterTurn_pos hf₀
  have hz : (e.symm (N 0)).2 = 0 := congrArg Prod.snd hzero
  have hY : HasDerivAt (fun t => (e.symm (N t)).2) v.2 0 :=
    (snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hderiv.hasDerivAt
  have hT : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), N t ∈ e.target :=
    hN.continuous.continuousAt (e.open_target.mem_nhds (hNz ▸ e.map_source he))
  rcases mul_pos_iff.mp hmul with ⟨hvpos,hdpos⟩ | ⟨hvneg,hdneg⟩
  · have hs := crossing_sides_of_positive_derivative hY hz hvpos
    filter_upwards [hT.filter_mono nhdsWithin_le_nhds,hs.filter_mono nhdsWithin_le_nhds,
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t)] with t ht hs ht'
    exact ⟨ht, iff_of_true (hs.2 ht') hdpos, iff_of_false (hs.2 ht').not_gt hdpos.not_gt⟩
  · have hs := crossing_sides_of_positive_derivative hY.neg (by simp [hz]) (neg_pos.mpr hvneg)
    filter_upwards [hT.filter_mono nhdsWithin_le_nhds,hs.filter_mono nhdsWithin_le_nhds,
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t)] with t ht hs ht'
    have hn : (e.symm (N t)).2 < 0 := neg_pos.mp (hs.2 ht')
    exact ⟨ht, iff_of_false hn.not_gt hdneg.not_gt, iff_of_true hn hdneg⟩

#print axioms two_ray_first_normal_side

end ThrackleGeometry
