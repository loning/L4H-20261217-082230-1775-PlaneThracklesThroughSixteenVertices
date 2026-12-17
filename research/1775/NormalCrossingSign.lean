import NormalCoordinates
import PatternData
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Filter ContinuousLinearMap SmoothCrossings Topology
open scoped Topology

namespace ThrackleGeometry

/-- The derivative of the inverse chart's normal coordinate at a point of
the centre arc records the determinant of the two directed tangents. -/
theorem normalCoordinate_crossing_strict_derivative (g f : ℝ → Plane)
    (hg : ContDiff ℝ 2 g) (s t : ℝ) (hs : deriv g s ≠ 0)
    (hf : HasStrictDerivAt f (deriv f t) t) (hmeet : f t = g s)
    (e : OpenPartialHomeomorph Plane Plane) (he : (s, 0) ∈ e.source)
    (heq : (e : Plane → Plane) = normalCoordinates g) :
    HasStrictDerivAt (fun u => (e.symm (f u)).2)
      (crossingDet (deriv g s) (deriv f t) /
        ((deriv g s).1 ^ 2 + (deriv g s).2 ^ 2)) t := by
  obtain ⟨E,hE,hderiv⟩ := normalCoordinates_hasStrictFDerivAt g hg s hs
  have hz : e (s, 0) = f t := by rw [heq, normalCoordinates, hmeet]; simp
  have hmem : f t ∈ e.target := hz ▸ e.map_source he
  have heinv : e.symm (f t) = (s, 0) := hz ▸ e.left_inv he
  have hinv : HasStrictFDerivAt e.symm (E.symm : Plane →L[ℝ] Plane) (f t) := by
    apply e.hasStrictFDerivAt_symm hmem
    rw [heinv, heq]
    exact hderiv
  have hf' := hinv.comp_hasStrictDerivAt t hf
  have hc := ((snd ℝ ℝ ℝ).hasStrictFDerivAt (x := e.symm (f t))).comp_hasStrictDerivAt t hf'
  let v := deriv g s
  let w := deriv f t
  let z : Plane := E.symm w
  have hv : 0 < v.1 ^ 2 + v.2 ^ 2 := by
    by_contra! h
    have h₁ : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have h₂ : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    exact hs (Prod.ext h₁ h₂)
  have hw : z.1 • v + z.2 • quarterTurn v = w := (hE z).symm.trans (E.apply_symm_apply w)
  have h₁ : z.1 * v.1 - z.2 * v.2 = w.1 := by
    simpa [quarterTurn, sub_eq_add_neg, mul_neg] using congrArg Prod.fst hw
  have h₂ : z.1 * v.2 + z.2 * v.1 = w.2 := by
    simpa [quarterTurn] using congrArg Prod.snd hw
  have hsign : z.2 = crossingDet v w / (v.1 ^ 2 + v.2 ^ 2) := by
    apply (eq_div_iff hv.ne').mpr
    unfold crossingDet
    linear_combination -v.2 * h₁ + v.1 * h₂
  change HasStrictDerivAt (fun u => (e.symm (f u)).2) (crossingDet v w / _) t
  rw [← hsign]
  exact hc

/-- The derivative and its sign apply in particular to each smooth edge. -/
theorem normalCoordinate_crossing_derivative (g f : ℝ → Plane)
    (hg : ContDiff ℝ 2 g) (s t : ℝ) (hs : deriv g s ≠ 0)
    (hf : ContDiffAt ℝ 1 f t) (hmeet : f t = g s)
    (e : OpenPartialHomeomorph Plane Plane) (he : (s, 0) ∈ e.source)
    (heq : (e : Plane → Plane) = normalCoordinates g) :
    HasDerivAt (fun u => (e.symm (f u)).2)
      (crossingDet (deriv g s) (deriv f t) /
        ((deriv g s).1 ^ 2 + (deriv g s).2 ^ 2)) t :=
  (normalCoordinate_crossing_strict_derivative g f hg s t hs
    (hf.hasStrictFDerivAt (by decide)).hasStrictDerivAt hmeet e he heq).hasDerivAt

#print axioms normalCoordinate_crossing_derivative

/-- A positive derivative at a zero determines both local signs. -/
theorem crossing_sides_of_positive_derivative {f : ℝ → ℝ} {t d : ℝ}
    (hf : HasDerivAt f d t) (ht : f t = 0) (hd : 0 < d) :
    ∀ᶠ u in 𝓝 t, (u < t → f u < 0) ∧ (t < u → 0 < f u) := by
  refine (eventually_nhdsWithin_iff.mp (hf.tendsto_slope.eventually_const_lt hd)).mono ?_
  intro u hu
  have hf' (hne : u ≠ t) : 0 < f u / (u - t) := by
    simpa [slope_def_field, ht] using hu (by simpa using hne)
  exact ⟨fun h => (div_pos_iff.mp (hf' h.ne)).resolve_left
      (fun hz => (sub_neg.mpr h).not_gt hz.2) |>.1,
    fun h => (div_pos_iff.mp (hf' h.ne')).resolve_right
      (fun hz => (sub_pos.mpr h).not_gt hz.2) |>.1⟩

/-- The left and right sides of the directed centre arc are distinguished by
the sign of the determinant at the crossing. -/
theorem normalCoordinate_crossing_sides (g f : ℝ → Plane)
    (hg : ContDiff ℝ 2 g) (s t : ℝ) (hs : deriv g s ≠ 0)
    (hf : ContDiffAt ℝ 1 f t) (hmeet : f t = g s)
    (e : OpenPartialHomeomorph Plane Plane) (he : (s, 0) ∈ e.source)
    (heq : (e : Plane → Plane) = normalCoordinates g)
    (hne : crossingDet (deriv g s) (deriv f t) ≠ 0) :
    ∀ᶠ u in 𝓝 t, u ≠ t →
      (0 < (e.symm (f u)).2 ↔ (t < u ↔ 0 < crossingDet (deriv g s) (deriv f t))) := by
  let d := crossingDet (deriv g s) (deriv f t)
  let N := (deriv g s).1 ^ 2 + (deriv g s).2 ^ 2
  let F := fun u => (e.symm (f u)).2
  have hf' : HasDerivAt F (d / N) t :=
    normalCoordinate_crossing_derivative g f hg s t hs hf hmeet e he heq
  have hzero : F t = 0 := by
    have hz : e (s, 0) = f t := by rw [heq, normalCoordinates, hmeet]; simp
    change (e.symm (f t)).2 = 0
    rw [← hz, e.left_inv he]
  have hN : 0 < N := by
    let v := deriv g s
    change 0 < v.1 ^ 2 + v.2 ^ 2
    by_contra! h
    have h₁ : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have h₂ : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    exact hs (Prod.ext h₁ h₂)
  change ∀ᶠ u in 𝓝 t, u ≠ t → (0 < F u ↔ (t < u ↔ 0 < d))
  change d ≠ 0 at hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hneg' : 0 < -(d / N) := neg_pos.mpr (div_neg_of_neg_of_pos hneg hN)
    filter_upwards [crossing_sides_of_positive_derivative hf'.neg (by simp [hzero]) hneg'] with u hu hun
    rcases lt_or_gt_of_ne hun with huv | huv
    · have hF : 0 < F u := neg_lt_zero.mp (hu.1 huv)
      simp [hF, huv.not_gt, hneg.not_gt]
    · have hF : F u < 0 := neg_pos.mp (hu.2 huv)
      simp [hF.not_gt, huv, hneg.not_gt]
  · filter_upwards [crossing_sides_of_positive_derivative hf' hzero (div_pos hpos hN)] with u hu hun
    rcases lt_or_gt_of_ne hun with huv | huv
    · simp [(hu.1 huv).not_gt, huv.not_gt, hpos]
    · simp [hu.2 huv, huv, hpos]

#print axioms normalCoordinate_crossing_sides

end ThrackleGeometry
