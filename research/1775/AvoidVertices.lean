import SmoothCrossings

open Set Metric

namespace SmoothCrossings

theorem cutoff_preserves_vertex_avoidance {ι : Type*} [Finite ι]
    (g : ℝ → Plane) (p : ι → Plane) (hg : Continuous g)
    (avoid : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ i, g u ≠ p i)
    (O : Set ℝ) (hO : IsOpen O) (h0 : (0 : ℝ) ∈ O) (h1 : 1 ∈ O) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ → Plane,
      (∀ u ∈ Icc (0 : ℝ) 1, ‖d u‖ < ε) → (∀ u ∈ O, d u = 0) →
      ∀ u ∈ Ioo (0 : ℝ) 1, ∀ i, g u + d u ≠ p i := by
  let K := Icc (0 : ℝ) 1 \ O
  have hK : IsCompact K := isCompact_Icc.diff hO
  have interiorK (u : ℝ) (hu : u ∈ K) : u ∈ Ioo (0 : ℝ) 1 := by
    exact ⟨lt_of_le_of_ne hu.1.1 (fun h => hu.2 (h ▸ h0)),
      lt_of_le_of_ne hu.1.2 (fun h => hu.2 (h.symm ▸ h1))⟩
  let S := ⋃ i, (fun u => p i - g u) '' K
  have hS : IsClosed S := isClosed_iUnion_of_finite
    (fun i => (hK.image (continuous_const.sub hg)).isClosed)
  have zeroOut : (0 : Plane) ∉ S := by
    intro h
    obtain ⟨i,u,hu,he⟩ := mem_iUnion.mp h
    exact avoid u (interiorK u hu) i (sub_eq_zero.mp he).symm
  obtain ⟨ε,hε,hball⟩ := isOpen_iff.mp hS.isOpen_compl (0 : Plane) zeroOut
  refine ⟨ε,hε,fun d hd hz u hu i he => ?_⟩
  by_cases hin : u ∈ O
  · exact avoid u hu i (by simpa only [hz u hin, add_zero] using he)
  · have huI := Ioo_subset_Icc_self hu
    have hdε : d u ∈ ball (0 : Plane) ε := by
      simpa only [mem_ball,dist_zero_right] using hd u huI
    exact (hball hdε) (mem_iUnion.mpr ⟨i,u,⟨huI,hin⟩, by change p i - g u = d u; rw [← he, add_sub_cancel_left]⟩)

#print axioms cutoff_preserves_vertex_avoidance

end SmoothCrossings
