import TwoRayRegionSides

open Set SmoothCrossings
open scoped Topology

namespace ThrackleGeometry

/-- The positive normals of the two outgoing arcs at a transverse
corner enter the two complementary regions. -/
theorem two_ray_joint_normal_regions (f g : ℝ → Plane) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfi : InjOn f (Icc 0 a)) (hgi : InjOn g (Icc 0 b))
    (hfg : f 0 = g 0)
    (hd : crossingDet (deriv f 0) (deriv g 0) ≠ 0)
    (K : Set Plane) (hK : IsClosed K) (hK₀ : f 0 ∉ K)
    {J : Set Schoenflies.Plane} (hJ : Schoenflies.IsSeparating J)
    (hEq : J = euclideanHomeomorph '' (f '' Icc 0 a ∪ g '' Icc 0 b ∪ K)) :
    ∃ R L : Set Schoenflies.Plane, Schoenflies.IsRegionPair J R L ∧
      (∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        euclideanHomeomorph (normalCoordinates f (x,t)) ∈ R) ∧
      ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        euclideanHomeomorph (normalCoordinates g (x,t)) ∈ L := by
  have hreg : deriv g 0 ≠ 0 := fun h => hd (by simp [h,crossingDet])
  obtain ⟨e,he,heq,hloc⟩ := two_arcs_straighten_at_start f g a b ha hb hf hg
    hfi hgi hfg hreg (transverse_of_det_ne_zero hd) K hK hK₀
  have hloc' : ∀ᶠ z : Plane in 𝓝 (0,0), euclideanHomeomorph (e z) ∈ J ↔
      (0 ≤ z.1 ∧ z.2 = 0) ∨ (z.1 = 0 ∧ 0 ≤ z.2) := by
    rw [hEq]
    exact hloc.mono fun _ h => euclideanHomeomorph.injective.mem_set_image.trans h
  obtain ⟨ε,hε,hboxes⟩ := jordan_sectors_of_two_rays e he hJ hloc'
  simp only [zero_add, zero_sub] at hboxes
  rcases hboxes with hh | hh
  · refine ⟨_,_,?_,two_ray_first_normal_region f g hf hg e he heq hd hε hh.1 hh.2,
      two_ray_second_normal_region f g hf hg hfg e he heq hd hε hh.1 hh.2⟩
    by_cases h : 0 < crossingDet (deriv f 0) (deriv g 0)
    · exact Or.inl ⟨ite_eq_left h,ite_eq_left h⟩
    · exact Or.inr ⟨ite_eq_right h,ite_eq_right h⟩
  · refine ⟨_,_,?_,two_ray_first_normal_region f g hf hg e he heq hd hε hh.1 hh.2,
      two_ray_second_normal_region f g hf hg hfg e he heq hd hε hh.1 hh.2⟩
    by_cases h : 0 < crossingDet (deriv f 0) (deriv g 0)
    · exact Or.inr ⟨ite_eq_left h,ite_eq_left h⟩
    · exact Or.inl ⟨ite_eq_right h,ite_eq_right h⟩

#print axioms two_ray_joint_normal_regions

end ThrackleGeometry
