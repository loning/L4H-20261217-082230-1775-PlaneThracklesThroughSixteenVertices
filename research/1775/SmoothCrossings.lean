import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Algebra.Module.FiniteDimension

open ContinuousLinearMap Set

namespace SmoothCrossings

abbrev Plane := ℝ × ℝ

/-- Near a transverse meeting, small translations of the difference of the
two curves have a unique pair of parameters in an open neighborhood. -/
theorem local_homeomorphism_at_crossing (f g : ℝ → Plane) (s t : ℝ)
    (hf : ContDiffAt ℝ 1 f s) (hg : ContDiffAt ℝ 1 g t)
    (hnz : deriv g t ≠ 0)
    (htrans : ∀ r : ℝ, deriv f s ≠ r • deriv g t) :
    ∃ e : OpenPartialHomeomorph Plane Plane, (s,t) ∈ e.source ∧
      (e : Plane → Plane) = fun z => f z.1 - g z.2 := by
  let L : Plane →L[ℝ] Plane :=
    (toSpanSingleton ℝ (deriv f s)).comp (fst ℝ ℝ ℝ) -
      (toSpanSingleton ℝ (deriv g t)).comp (snd ℝ ℝ ℝ)
  have eqL (z : Plane) : L z = z.1 • deriv f s - z.2 • deriv g t := by
    simp [L, toSpanSingleton_apply]
  have hLin : Function.Injective L := by
    apply L.toLinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro z hz
    change L z = 0 at hz
    rw [eqL, sub_eq_zero] at hz
    have hs : z.1 = 0 := by
      by_contra h
      apply htrans (z.1⁻¹ * z.2)
      calc
        deriv f s = z.1⁻¹ • (z.1 • deriv f s) := by simp [smul_smul, h]
        _ = (z.1⁻¹ * z.2) • deriv g t := by rw [hz, smul_smul]
    have ht : z.2 = 0 := by
      rw [hs, zero_smul, eq_comm] at hz
      exact (smul_eq_zero.mp hz).resolve_right hnz
    exact Prod.ext hs ht
  let E := (LinearEquiv.ofInjectiveEndo L.toLinearMap hLin).toContinuousLinearEquiv
  have heq : (E : Plane →L[ℝ] Plane) = L := rfl
  have hfd : HasStrictFDerivAt f (toSpanSingleton ℝ (deriv f s)) s := by
    exact (hf.hasStrictFDerivAt (by decide)).hasStrictDerivAt.hasStrictFDerivAt
  have hgd : HasStrictFDerivAt g (toSpanSingleton ℝ (deriv g t)) t := by
    exact (hg.hasStrictFDerivAt (by decide)).hasStrictDerivAt.hasStrictFDerivAt
  have hh : HasStrictFDerivAt (fun z : Plane => f z.1 - g z.2)
      (E : Plane →L[ℝ] Plane) (s,t) := by
    rw [heq]
    exact (hfd.comp (s,t) hasStrictFDerivAt_fst).sub (hgd.comp (s,t) hasStrictFDerivAt_snd)
  exact ⟨hh.toOpenPartialHomeomorph _, hh.mem_toOpenPartialHomeomorph_source,
    hh.toOpenPartialHomeomorph_coe⟩

#print axioms local_homeomorphism_at_crossing

/-- An isolated transverse interior crossing persists uniquely on the whole
parameter square under a sufficiently small translation of one curve. -/
theorem interior_crossing_stable_under_translation (f g : ℝ → Plane) (s t : ℝ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1)
    (hnz : deriv g t ≠ 0)
    (htrans : ∀ r : ℝ, deriv f s ≠ r • deriv g t)
    (hmeet : f s = g t)
    (huniq : ∀ z : Plane, z.1 ∈ Icc 0 1 → z.2 ∈ Icc 0 1 →
      f z.1 = g z.2 → z = (s,t)) :
    ∃ U : Set Plane, IsOpen U ∧ (0 : Plane) ∈ U ∧ ∀ v ∈ U,
      ∃! z : Plane, z.1 ∈ Icc 0 1 ∧ z.2 ∈ Icc 0 1 ∧ f z.1 = g z.2 + v := by
  obtain ⟨e, hsource, he⟩ := local_homeomorphism_at_crossing f g s t
    hf.contDiffAt hg.contDiffAt hnz htrans
  let square := (Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1
  let interiorSquare := (Ioo (0 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1
  let V := e.source ∩ interiorSquare
  let delta (z : Plane) := f z.1 - g z.2
  have hV : IsOpen V := e.open_source.inter (isOpen_Ioo.prod isOpen_Ioo)
  have hVsub : V ⊆ square := fun z hz =>
    ⟨Ioo_subset_Icc_self hz.2.1, Ioo_subset_Icc_self hz.2.2⟩
  have hzV : (s,t) ∈ V := ⟨hsource,hs,ht⟩
  have hδ : (e : Plane → Plane) = delta := he
  have hδ0 : delta (s,t) = 0 := sub_eq_zero.mpr hmeet
  have compact : IsCompact square := isCompact_Icc.prod isCompact_Icc
  have closed : IsClosed (delta '' (square \ V)) :=
    ((compact.diff hV).image ((hf.continuous.comp continuous_fst).sub
      (hg.continuous.comp continuous_snd))).isClosed
  have zeroOutside : (0 : Plane) ∉ delta '' (square \ V) := by
    rintro ⟨z,hz,hδz⟩
    exact hz.2 (huniq z hz.1.1 hz.1.2 (sub_eq_zero.mp hδz) ▸ hzV)
  let U := (e '' V) ∩ (delta '' (square \ V))ᶜ
  have zeroImage : (0 : Plane) ∈ e '' V := ⟨(s,t), hzV, by rw [hδ, hδ0]⟩
  refine ⟨U, (e.isOpen_image_of_subset_source hV inter_subset_left).inter closed.isOpen_compl,
    ⟨zeroImage, zeroOutside⟩, ?_⟩
  intro v hv
  obtain ⟨z,hz,hzv⟩ := hv.1
  have ez : delta z = v := by simpa only [← hδ] using hzv
  refine ⟨z, ⟨(hVsub hz).1,(hVsub hz).2,by simpa only [add_comm] using (sub_eq_iff_eq_add.mp (show f z.1 - g z.2 = v from ez))⟩, ?_⟩
  intro w hw
  have hwv : delta w = v := sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using hw.2.2)
  have hwV : w ∈ V := by
    by_contra h
    exact hv.2 ⟨w,⟨⟨hw.1,hw.2.1⟩,h⟩,hwv⟩
  apply e.injOn hwV.1 hz.1
  rw [hδ, hwv, ez]

#print axioms interior_crossing_stable_under_translation

end SmoothCrossings
