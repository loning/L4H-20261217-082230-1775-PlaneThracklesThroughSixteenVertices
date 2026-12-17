import NormalCrossingMonotone

open Set SmoothCrossings
open scoped Topology

namespace ThrackleGeometry

/-- A positive lower bound on strict slopes gives a positive derivative
at every nearby differentiability point. -/
theorem eventually_deriv_sign_of_strictDeriv {f : ℝ → ℝ} {s d : ℝ}
    (hd : d ≠ 0) (hf : HasStrictDerivAt f d s) (hc : ContDiffAt ℝ 1 f s) :
    ∀ᶠ t in 𝓝 s, deriv f t ≠ 0 ∧ (0 < deriv f t ↔ 0 < d) := by
  have hdf : ContinuousAt (deriv f) s := by
    have he : deriv f = fun x => fderiv ℝ f x 1 := by
      funext x
      exact (fderiv_apply_one_eq_deriv (f := f) (x := x)).symm
    rw [he]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt.comp
      (hc.continuousAt_fderiv (by decide))
  change Filter.Tendsto (deriv f) (𝓝 s) (𝓝 (deriv f s)) at hdf
  rw [hf.hasDerivAt.deriv] at hdf
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have he : ∀ᶠ t in 𝓝 s, deriv f t < 0 := hdf (Iio_mem_nhds hneg)
    exact he.mono fun _ ht => ⟨ht.ne, iff_of_false ht.not_gt hneg.not_gt⟩
  · have he : ∀ᶠ t in 𝓝 s, 0 < deriv f t := hdf (Ioi_mem_nhds hpos)
    exact he.mono fun _ ht => ⟨ht.ne', iff_of_true ht hpos⟩

/-- The inverse of a regular normal chart is smooth near the center arc. -/
theorem normal_chart_contDiffAt_symm {g : ℝ → Plane}
    (hg : ContDiff ℝ 2 g) {s : ℝ} (hs : deriv g s ≠ 0)
    (e : OpenPartialHomeomorph Plane Plane) (he : (s,0) ∈ e.source)
    (heq : (e : Plane → Plane) = normalCoordinates g) :
    ContDiffAt ℝ 1 e.symm (g s) := by
  obtain ⟨E,hE,hderiv⟩ := normalCoordinates_hasStrictFDerivAt g hg s hs
  have he0 : e (s,0) = g s := by rw [heq,normalCoordinates]; simp
  have heT : g s ∈ e.target := he0 ▸ e.map_source he
  have heInv : e.symm (g s) = (s,0) := he0 ▸ e.left_inv he
  apply e.contDiffAt_symm (f₀' := E) heT
  · rw [heInv,heq]
    exact hderiv.hasFDerivAt
  · rw [heInv,heq]
    have hD : ContDiff ℝ 1 (deriv g) := hg.deriv'
    have hquarter : ContDiff ℝ 1 (quarterTurn ∘ deriv g) :=
      ((contDiff_snd.comp hD).neg).prodMk (contDiff_fst.comp hD)
    exact (((hg.of_le (by decide : 1 ≤ (2 : WithTop ℕ∞))).comp contDiff_fst).add
      (contDiff_snd.smul (hquarter.comp contDiff_fst))).contDiffAt

theorem normal_crossing_derivative_nearby (g f : ℝ → Plane) (hg : ContDiff ℝ 2 g)
    {s t : ℝ} (hs : deriv g s ≠ 0) (hf : ContDiffAt ℝ 1 f t) (hfg : f t = g s)
    (e : OpenPartialHomeomorph Plane Plane) (he : (s,0) ∈ e.source)
    (heq : (e : Plane → Plane) = normalCoordinates g)
    (hne : crossingDet (deriv g s) (deriv f t) ≠ 0) :
    ∀ᶠ u in 𝓝 t, let F := fun x => (e.symm (f x)).2
      ContDiffAt ℝ 1 F u ∧ deriv F u ≠ 0 ∧
        (0 < deriv F u ↔ 0 < crossingDet (deriv g s) (deriv f t)) := by
  let F := fun x => (e.symm (f x)).2
  let d := crossingDet (deriv g s) (deriv f t)
  let S := (deriv g s).1 ^ 2 + (deriv g s).2 ^ 2
  have hD : ContDiffAt ℝ 1 F t := by
    have hc := normal_chart_contDiffAt_symm hg hs e he heq
    rw [← hfg] at hc
    exact contDiff_snd.contDiffAt.comp t (hc.comp t hf)
  have hS : 0 < S := (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne
    (fun h => hs (Prod.ext (sq_add_sq_eq_zero.mp h.symm).1 (sq_add_sq_eq_zero.mp h.symm).2))
  have hder : HasStrictDerivAt F (d/S) t :=
    normalCoordinate_crossing_strict_derivative g f hg s t hs
      (hf.hasStrictFDerivAt (by decide)).hasStrictDerivAt hfg e he heq
  filter_upwards [hD.eventually (by decide), eventually_deriv_sign_of_strictDeriv
    (div_ne_zero hne hS.ne') hder hD] with u hu hs'
  exact ⟨hu,hs'.1,hs'.2.trans (div_pos_iff_of_pos_right hS)⟩

#print axioms normal_crossing_derivative_nearby

end ThrackleGeometry
