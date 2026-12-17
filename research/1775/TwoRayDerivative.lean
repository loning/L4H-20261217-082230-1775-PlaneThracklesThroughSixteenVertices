import TwoArcsAtVertex

open Set SmoothCrossings ContinuousLinearMap
open scoped Topology

namespace ThrackleGeometry

theorem two_ray_chart_derivative_at (f g h : ℝ → Plane) (x y t : ℝ)
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g y) (hh : ContDiffAt ℝ 1 h t)
    (e : OpenPartialHomeomorph Plane Plane) (he : (x,y) ∈ e.source)
    (heq : (e : Plane → Plane) = (fun z => f z.1 + (g z.2-g y)))
    (hh0 : h t = e (x,y))
    (hreg : deriv g y ≠ 0) (hne : ∀ k : ℝ, deriv f x ≠ k • deriv g y) :
    ∃ v : Plane, v.1 • deriv f x + v.2 • deriv g y = deriv h t ∧
      e.symm (h t) = (x,y) ∧ HasStrictDerivAt (e.symm ∘ h) v t := by
  let L := (toSpanSingleton ℝ (deriv f x)).comp (fst ℝ ℝ ℝ) +
    (toSpanSingleton ℝ (deriv g y)).comp (snd ℝ ℝ ℝ)
  have hL (z : Plane) : L z = z.1 • deriv f x + z.2 • deriv g y := by simp [L]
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
        deriv f x = z.1⁻¹ • (z.1 • deriv f x) := by simp [smul_smul,hZ]
        _ = -(z.1⁻¹ * z.2) • deriv g y := by rw [hz,smul_neg,smul_smul,neg_smul]
    have hb : z.2 = 0 := by
      rw [ha,zero_smul,zero_eq_neg] at hz
      exact (smul_eq_zero.mp hz).resolve_right hreg
    exact Prod.ext ha hb
  let E := (LinearEquiv.ofInjectiveEndo L.toLinearMap hi).toContinuousLinearEquiv
  have hdf := (hf.hasStrictFDerivAt (by decide)).hasStrictDerivAt.hasStrictFDerivAt
  have hdg := (hg.hasStrictFDerivAt (by decide)).hasStrictDerivAt.hasStrictFDerivAt
  have hderiv : HasStrictFDerivAt e (E : Plane →L[ℝ] Plane) (x,y) := by
    rw [heq]
    exact (hdf.comp (x,y) hasStrictFDerivAt_fst).add
      ((hdg.comp (x,y) hasStrictFDerivAt_snd).sub_const _)
  have he0 : e (x,y) = h t := hh0.symm
  have hsymm : e.symm (h t) = (x,y) := he0 ▸ e.left_inv he
  have hdInv : HasStrictFDerivAt e.symm (E.symm : Plane →L[ℝ] Plane) (h t) := by
    apply e.hasStrictFDerivAt_symm (he0 ▸ e.map_source he)
    rwa [hsymm]
  let v := E.symm (deriv h t)
  exact ⟨v,(hL v).symm.trans (E.apply_symm_apply _),hsymm,
    hdInv.comp_hasStrictDerivAt t ((hh.hasStrictFDerivAt (by decide)).hasStrictDerivAt)⟩

theorem two_ray_chart_derivative (f g h : ℝ → Plane)
    (hf : ContDiffAt ℝ 1 f 0) (hg : ContDiffAt ℝ 1 g 0) (hh : ContDiffAt ℝ 1 h 0)
    (hh0 : h 0 = f 0)
    (e : OpenPartialHomeomorph Plane Plane) (he : (0,0) ∈ e.source)
    (heq : (e : Plane → Plane) = (fun z => f z.1 + (g z.2-g 0)))
    (hreg : deriv g 0 ≠ 0) (hne : ∀ k : ℝ, deriv f 0 ≠ k • deriv g 0) :
    ∃ v : Plane, v.1 • deriv f 0 + v.2 • deriv g 0 = deriv h 0 ∧
      e.symm (h 0) = (0,0) ∧ HasStrictDerivAt (e.symm ∘ h) v 0 :=
  two_ray_chart_derivative_at f g h 0 0 0 hf hg hh e he heq
    (by rw [heq,hh0]; simp) hreg hne

#print axioms two_ray_chart_derivative

end ThrackleGeometry
