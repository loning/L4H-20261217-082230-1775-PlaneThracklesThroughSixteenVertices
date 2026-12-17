import TwoRayRegionSides
import ArcEndpointGerm

open Set SmoothCrossings
open scoped Topology

namespace ThrackleGeometry

/-- The continuation of the first ray anchors the complementary sector
at a transverse corner. When the turn is clockwise, the right-hand
normal displacements along the ray enter the other region. -/
theorem clockwise_corner_normal_region (f g : ℝ → Plane) (u v : ℝ)
    (hu : 0 < u) (hv : 0 < v)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfi : InjOn f (Icc 0 u)) (hgi : InjOn g (Icc 0 v))
    (hfg : f 0 = g 0)
    (hd : crossingDet (deriv f 0) (deriv g 0) < 0)
    (K : Set Plane) (hK : IsClosed K) (hK₀ : f 0 ∉ K)
    {J W V : Set Schoenflies.Plane} (hJ : Schoenflies.IsSeparating J)
    (hWV : Schoenflies.IsRegionPair J W V)
    (hEq : ∀ᶠ z in 𝓝 (f 0),
      euclideanHomeomorph z ∈ J ↔ z ∈ f '' Icc 0 u ∪ g '' Icc 0 v ∪ K)
    (hanchor : ∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ), euclideanHomeomorph (f t) ∈ W) :
    ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      euclideanHomeomorph (normalCoordinates f (x,t)) ∈ W := by
  have hreg : deriv g 0 ≠ 0 := fun he => hd.ne (by simp [he,crossingDet])
  obtain ⟨e,he,heq,hloc⟩ :=
    two_arcs_straighten_at_start f g u v hu hv hf hg hfi hgi hfg hreg
      (transverse_of_det_ne_zero hd.ne) K hK hK₀
  have he₀ : e (0,0) = f 0 := by rw [heq]; simp
  have hEq' : ∀ᶠ z : Plane in 𝓝 (0,0), euclideanHomeomorph (e z) ∈ J ↔
      e z ∈ f '' Icc 0 u ∪ g '' Icc 0 v ∪ K :=
    e.continuousAt he (by rwa [he₀])
  have hj : ∀ᶠ z : Plane in 𝓝 (0,0), euclideanHomeomorph (e z) ∈ J ↔
      (0 ≤ z.1 ∧ z.2 = 0) ∨ (z.1 = 0 ∧ 0 ≤ z.2) :=
    (hEq'.and hloc).mono fun _ h => h.1.trans h.2
  obtain ⟨ε,hε,hbox⟩ := jordan_sectors_of_two_rays e he hJ hj
  let Q := Ioo (0 : ℝ) ε ×ˢ Ioo (0 : ℝ) ε
  let R := (Ioo (-ε) 0 ×ˢ Ioo (-ε) ε) ∪ (Ioo (-ε) ε ×ˢ Ioo (-ε) 0)
  let E := euclideanHomeomorph ∘ (e : Plane → Plane)
  have hE (s : ℝ) : E (s,0) = euclideanHomeomorph (f s) := by
    change euclideanHomeomorph (e (s,0)) = _
    rw [heq]
    simp
  have hn : ∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ), t ∈ Ioo (-ε) 0 :=
    Ioo_mem_nhdsLT (neg_neg_of_pos hε)
  obtain ⟨t,ht,hW⟩ := (hn.and hanchor).exists
  have htR : E (t,0) ∈ E '' R :=
    mem_image_of_mem _ (Or.inl ⟨ht,neg_neg_of_pos hε,hε⟩)
  have hsub : E '' Q ⊆ V ∧ E '' R ⊆ W := by
    have hhW : E (t,0) ∈ W := (hE t).symm ▸ hW
    simp only [zero_add,zero_sub] at hbox
    change (E '' Q ⊆ Schoenflies.inside J ∧ E '' R ⊆ Schoenflies.outside J) ∨
      (E '' Q ⊆ Schoenflies.outside J ∧ E '' R ⊆ Schoenflies.inside J) at hbox
    rcases hWV with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases hbox with h | h
    · exact (disjoint_left.mp Schoenflies.disjoint_inside_outside hhW (h.2 htR)).elim
    · exact h
    · exact h
    · exact (disjoint_left.mp Schoenflies.disjoint_inside_outside (h.2 htR) hhW).elim
  exact (two_ray_first_normal_region f g hf hg e he heq hd.ne hε hsub.1 hsub.2).mono
    fun x hx => by simpa only [ite_eq_right hd.not_gt] using hx

#print axioms clockwise_corner_normal_region

end ThrackleGeometry
