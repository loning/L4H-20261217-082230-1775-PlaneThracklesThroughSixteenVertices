import SmoothCrossings

open Set Metric

namespace SmoothCrossings

/-- A small perturbation that leaves an open neighborhood of the second crossing
parameter fixed preserves the unique crossing, including at boundary parameters. -/
theorem crossing_stable_when_locally_fixed
    (f g : ℝ → Plane) (s t : ℝ) (W : Set ℝ)
    (hW : IsOpen W) (htW : t ∈ W) (hf : Continuous f) (hg : Continuous g)
    (hmeet : f s = g t)
    (huniq : ∀ z : Plane, z.1 ∈ Icc 0 1 → z.2 ∈ Icc 0 1 →
      f z.1 = g z.2 → z = (s,t)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ → Plane,
      (∀ u ∈ Icc (0 : ℝ) 1, ‖d u‖ < ε) → (∀ u ∈ W, d u = 0) →
      (f s = g t + d t) ∧
        ∀ z : Plane, z.1 ∈ Icc 0 1 → z.2 ∈ Icc 0 1 →
          f z.1 = g z.2 + d z.2 → z = (s,t) := by
  let square := (Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1
  let V := (univ : Set ℝ) ×ˢ W
  let δ (z : Plane) := f z.1 - g z.2
  have hV : IsOpen V := isOpen_univ.prod hW
  have hcompact : IsCompact square := isCompact_Icc.prod isCompact_Icc
  have hclosed : IsClosed (δ '' (square \ V)) :=
    ((hcompact.diff hV).image ((hf.comp continuous_fst).sub
      (hg.comp continuous_snd))).isClosed
  have hzero : (0 : Plane) ∉ δ '' (square \ V) := by
    rintro ⟨z,hz,hδ⟩
    exact hz.2 (huniq z hz.1.1 hz.1.2 (sub_eq_zero.mp hδ) ▸ ⟨trivial,htW⟩)
  obtain ⟨ε,hε,hball⟩ := isOpen_iff.mp hclosed.isOpen_compl 0 hzero
  refine ⟨ε,hε, fun d hd hfixed => ⟨?_,?_⟩⟩
  · simpa only [hfixed t htW, add_zero] using hmeet
  · intro z hz₁ hz₂ heq
    have hzin : z ∈ V := by
      by_contra hout
      have hdε : d z.2 ∈ ball (0 : Plane) ε := by
        simpa only [mem_ball, dist_zero_right] using hd z.2 hz₂
      exact hball hdε ⟨z,⟨⟨hz₁,hz₂⟩,hout⟩,by rw [show δ z = f z.1 - g z.2 from rfl, heq, add_sub_cancel_left]⟩
    exact huniq z hz₁ hz₂ (by simpa only [hfixed z.2 hzin.2, add_zero] using heq)

#print axioms crossing_stable_when_locally_fixed

end SmoothCrossings
