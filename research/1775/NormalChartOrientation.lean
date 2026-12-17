import PatternData
import CutRectangle

open Set SmoothCrossings ContinuousLinearMap
open scoped Topology

namespace ThrackleGeometry

theorem normalCoordinates_contDiff_one (g : ℝ → Plane) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 1 (normalCoordinates g) := by
  have hD : ContDiff ℝ 1 (deriv g) := hg.deriv'
  have hN : ContDiff ℝ 1 (quarterTurn ∘ deriv g) :=
    ((contDiff_snd.comp hD).neg).prodMk (contDiff_fst.comp hD)
  exact ((hg.of_le (by decide : 1 ≤ (2 : WithTop ℕ∞))).comp contDiff_fst).add
    (contDiff_snd.smul (hN.comp contDiff_fst))

theorem crossingDet_map_plane (L : Plane →L[ℝ] Plane) (u v : Plane) :
    crossingDet (L u) (L v) = crossingDet u v * crossingDet (L (1,0)) (L (0,1)) := by
  have hL (z : Plane) : L z = z.1 • L (1,0) + z.2 • L (0,1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  conv_lhs => rw [hL u, hL v]
  simp [crossingDet]
  ring

/-- The inverse of a normal chart is smooth at every point with nonzero
Jacobian, including points away from the center arc. -/
theorem normal_chart_contDiffAt_symm_of_jacobian {g : ℝ → Plane}
    (hg : ContDiff ℝ 2 g) (e : OpenPartialHomeomorph Plane Plane)
    (heq : (e : Plane → Plane) = normalCoordinates g) {z : Plane} (hz : z ∈ e.source)
    (hJ : crossingDet (fderiv ℝ e z (1,0)) (fderiv ℝ e z (0,1)) ≠ 0) :
    ContDiffAt ℝ 1 e.symm (e z) := by
  let L := fderiv ℝ e z
  have hC : ContDiffAt ℝ 1 e z := heq ▸ (normalCoordinates_contDiff_one g hg).contDiffAt
  have hL : Function.Injective L := by
    apply L.toLinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro w hw
    change L w = 0 at hw
    have hfst := crossingDet_map_plane L w (0,1)
    have hsnd := crossingDet_map_plane L (1,0) w
    rw [hw] at hfst hsnd
    simp [crossingDet] at hfst hsnd
    exact Prod.ext (hfst.resolve_right hJ) (hsnd.resolve_right hJ)
  let E := (LinearEquiv.ofInjectiveEndo L.toLinearMap hL).toContinuousLinearEquiv
  apply e.contDiffAt_symm (f₀' := E) (e.map_source hz)
  · rw [e.left_inv hz]
    exact (hC.differentiableAt (by decide)).hasFDerivAt
  · rwa [e.left_inv hz]

/-- One thin rectangle around the center arc has positive Jacobian.
For the normal chart this follows from the determinant of its
tangent and the counterclockwise quarter turn. -/
theorem normal_chart_positive_jacobian_near_arc (g : ℝ → Plane)
    (hg : ContDiff ℝ 2 g) (hr : ∀ s ∈ Icc (0 : ℝ) 1, deriv g s ≠ 0) :
    ∃ ε > 0, ∀ z ∈ cutRectangleWithCaps ε ε,
      0 < crossingDet (fderiv ℝ (normalCoordinates g) z (1,0))
        (fderiv ℝ (normalCoordinates g) z (0,1)) := by
  let J (z : Plane) := crossingDet (fderiv ℝ (normalCoordinates g) z (1,0))
    (fderiv ℝ (normalCoordinates g) z (0,1))
  have hC := normalCoordinates_contDiff_one g hg
  have hcont : Continuous J := by
    have ha : Continuous (fun z => fderiv ℝ (normalCoordinates g) z (1,0)) :=
      (ContinuousLinearMap.apply ℝ Plane ((1,0) : Plane)).continuous.comp (hC.continuous_fderiv (by decide))
    have hb : Continuous (fun z => fderiv ℝ (normalCoordinates g) z (0,1)) :=
      (ContinuousLinearMap.apply ℝ Plane ((0,1) : Plane)).continuous.comp (hC.continuous_fderiv (by decide))
    exact (ha.fst.mul hb.snd).sub (ha.snd.mul hb.fst)
  let K : Set Plane := Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)
  have hsub : K ⊆ {z | 0 < J z} := by
    rintro ⟨s,t⟩ ⟨hs,ht⟩
    have ht' : t = 0 := ht
    subst t
    obtain ⟨E,hE,hder⟩ := normalCoordinates_hasStrictFDerivAt g hg s (hr s hs)
    have hF : fderiv ℝ (normalCoordinates g) (s,0) = (E : Plane →L[ℝ] Plane) :=
      hder.hasFDerivAt.fderiv
    change 0 < crossingDet _ _
    rw [hF]
    change 0 < crossingDet (E (1,0)) (E (0,1))
    rw [hE (1,0), hE (0,1)]
    simp only [one_smul,zero_smul,add_zero,zero_add]
    change 0 < (deriv g s).1 * (deriv g s).1 - (deriv g s).2 * -(deriv g s).2
    have hz := hr s hs
    by_contra! hn
    have h₁ : (deriv g s).1 = 0 := by nlinarith [sq_nonneg (deriv g s).1,sq_nonneg (deriv g s).2]
    have h₂ : (deriv g s).2 = 0 := by nlinarith [sq_nonneg (deriv g s).1,sq_nonneg (deriv g s).2]
    exact hz (Prod.ext h₁ h₂)
  obtain ⟨ε,hε,ht⟩ := (isCompact_Icc.prod isCompact_singleton : IsCompact K)
    |>.exists_thickening_subset_open (isOpen_lt continuous_const hcont) hsub
  refine ⟨ε/2,by positivity,?_⟩
  intro z hz
  exact ht (cutRectangleWithCaps_subset_thickening (w := ε/2) (δ := ε/2) (ε := ε) (by positivity) (by linarith) (by linarith) hz)

#print axioms normal_chart_positive_jacobian_near_arc
#print axioms normal_chart_contDiffAt_symm_of_jacobian

end ThrackleGeometry
