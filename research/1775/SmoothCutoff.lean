import Mathlib.Geometry.Manifold.PartitionOfUnity

open Set

namespace SmoothCrossings

theorem exists_smooth_cutoff {ι : Type*} [Finite ι] (t : ι → ℝ)
    (ht : ∀ i, t i ∈ Ioo 0 1) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β ∧ (∀ u, β u ∈ Icc 0 1) ∧
      (∃ O, IsOpen O ∧ (0 : ℝ) ∈ O ∧ 1 ∈ O ∧ EqOn β 0 O) ∧
      ∀ i, ∃ W, IsOpen W ∧ t i ∈ W ∧ ∀ u ∈ W, β u = 1 := by
  have hsub : range t ⊆ Ioo 0 1 := range_subset_iff.mpr ht
  obtain ⟨U,hUopen,hU,hUcl⟩ := (finite_range t).isCompact.exists_isOpen_closure_subset
    (isOpen_Ioo.mem_nhdsSet.mpr hsub)
  obtain ⟨V,hVopen,hV,hVcl⟩ := (finite_range t).isCompact.exists_isOpen_closure_subset
    (hUopen.mem_nhdsSet.mpr hU)
  have hinc : closure V ⊆ U := hVcl
  obtain ⟨β, hsmooth, hrange, hsupp, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff hUopen isClosed_closure hinc (n := (⊤ : ℕ∞))
  refine ⟨β, hsmooth, fun u => hrange (mem_range_self u), ?_, ?_⟩
  · refine ⟨(closure U)ᶜ, isClosed_closure.isOpen_compl, ?_, ?_, ?_⟩
    · exact fun h => (lt_irrefl (0 : ℝ)) (hUcl h).1
    · exact fun h => (lt_irrefl (1 : ℝ)) (hUcl h).2
    · intro u hu
      by_contra h
      exact hu (subset_closure (hsupp ▸ h))
  · intro i
    exact ⟨V,hVopen,hV (mem_range_self i), fun u hu => (hone u).mp (subset_closure hu)⟩

#print axioms exists_smooth_cutoff

end SmoothCrossings
