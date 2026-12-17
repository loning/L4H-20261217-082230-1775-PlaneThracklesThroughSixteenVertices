import TwoArcsAtVertex

open Set SmoothCrossings ContinuousLinearMap
open scoped Topology

namespace ThrackleGeometry

theorem two_ray_chart_derivative (f g h : ℝ → Plane)
    (hf : ContDiffAt ℝ 1 f 0) (hg : ContDiffAt ℝ 1 g 0) (hh : ContDiffAt ℝ 1 h 0)
    (hh0 : h 0 = f 0)
    (e : OpenPartialHomeomorph Plane Plane) (he : (0,0) ∈ e.source)
    (heq : (e : Plane → Plane) = (fun z => f z.1 + (g z.2-g 0)))
    (hreg : deriv g 0 ≠ 0) (hne : ∀ k : ℝ, deriv f 0 ≠ k • deriv g 0) :
    ∃ v : Plane, v.1 • deriv f 0 + v.2 • deriv g 0 = deriv h 0 ∧
      e.symm (h 0) = (0,0) ∧ HasStrictDerivAt (e.symm ∘ h) v 0 := by
  let L := (toSpanSingleton ℝ (deriv f 0)).comp (fst ℝ ℝ ℝ) +
    (toSpanSingleton ℝ (deriv g 0)).comp (snd ℝ ℝ ℝ)
  have hL (z : Plane) : L z = z.1 • deriv f 0 + z.2 • deriv g 0 := by simp [L]
  have hi : Function.Injective L := by
    apply L.toLinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro z hz
    change L z = 0 at hz
    rw [hL,add_eq_zero_iff_eq_neg] at hz
    have ha : z.1 = 0 := by
      by_contra hZ
      apply hne (-(z.1⁻¹ * z.2))
      calc
        deriv f 0 = z.1⁻¹ • (z.1 • deriv f 0) := by simp [smul_smul,hZ]
        _ = -(z.1⁻¹ * z.2) • deriv g 0 := by rw [hz,smul_neg,smul_smul,neg_smul]
    have hb : z.2 = 0 := by
      rw [ha,zero_smul,zero_eq_neg] at hz
      exact (smul_eq_zero.mp hz).resolve_right hreg
    exact Prod.ext ha hb
  let E := (LinearEquiv.ofInjectiveEndo L.toLinearMap hi).toContinuousLinearEquiv
  have hdf := (hf.hasStrictFDerivAt (by decide)).hasStrictDerivAt.hasStrictFDerivAt
  have hdg := (hg.hasStrictFDerivAt (by decide)).hasStrictDerivAt.hasStrictFDerivAt
  have hderiv : HasStrictFDerivAt e (E : Plane →L[ℝ] Plane) (0,0) := by
    rw [heq]
    exact (hdf.comp (0,0) hasStrictFDerivAt_fst).add
      ((hdg.comp (0,0) hasStrictFDerivAt_snd).sub_const _)
  have he0 : e (0,0) = h 0 := by rw [heq,hh0]; simp
  have hsymm : e.symm (h 0) = (0,0) := he0 ▸ e.left_inv he
  have hdInv : HasStrictFDerivAt e.symm (E.symm : Plane →L[ℝ] Plane) (h 0) := by
    apply e.hasStrictFDerivAt_symm (he0 ▸ e.map_source he)
    rwa [hsymm]
  let v := E.symm (deriv h 0)
  exact ⟨v,(hL v).symm.trans (E.apply_symm_apply _),hsymm,
    hdInv.comp_hasStrictDerivAt 0 ((hh.hasStrictFDerivAt (by decide)).hasStrictDerivAt)⟩

#print axioms two_ray_chart_derivative

end ThrackleGeometry
