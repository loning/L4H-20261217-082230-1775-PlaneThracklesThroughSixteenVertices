import CrossingRegionJump
import SignedCountInterval

open Set

namespace ThrackleGeometry

open Classical in
/-- A path crossing an oriented region boundary has signed sum equal to the
indicator at its first endpoint minus the indicator at its last endpoint. -/
theorem signed_count_for_region
    {J V : Set Schoenflies.Plane} (hJ : Schoenflies.IsSeparating J) (hV : Schoenflies.IsRegionOf J V)
    (f : ℝ → Schoenflies.Plane) (hf : Continuous f) (p q : ℝ) (hpq : p ≤ q)
    (S : Finset ℝ) (sign : ℝ → ℤ)
    (hS : ∀ t ∈ S, t ∈ Ioo p q)
    (hmem : ∀ t ∈ Icc p q, f t ∈ J ↔ t ∈ S)
    (hjump : ∀ t ∈ S, ∃ δ > 0, ∀ a ∈ Ioo (t-δ) t, ∀ b ∈ Ioo t (t+δ),
      sign t = (if f a ∈ V then 1 else 0) - (if f b ∈ V then 1 else 0)) :
    (∑ t ∈ S, sign t) = (if f p ∈ V then 1 else 0) - (if f q ∈ V then 1 else 0) := by
  apply signed_count_on_interval _ sign p q hpq S hS _ hjump
  intro a b hpa hab hbq hclear
  have hsub : f '' Icc a b ⊆ Jᶜ := by
    rintro _ ⟨t,ht,rfl⟩ htJ
    exact hclear t ht ((hmem t ⟨hpa.trans ht.1,ht.2.trans hbq⟩).mp htJ)
  have hconn : IsPreconnected (f '' Icc a b) := isPreconnected_Icc.image _ hf.continuousOn
  have hfa : f a ∈ f '' Icc a b := mem_image_of_mem _ ⟨le_rfl,hab⟩
  have hfb : f b ∈ f '' Icc a b := mem_image_of_mem _ ⟨hab,le_rfl⟩
  have hcover : f '' Icc a b ⊆ Schoenflies.inside J ∪ Schoenflies.outside J := by
    rwa [Schoenflies.inside_union_outside]
  rcases hconn.subset_or_subset hJ.isOpen_inside hJ.isOpen_outside Schoenflies.disjoint_inside_outside hcover
    with hi | ho
  · rcases hV with rfl | rfl
    · rw [ite_eq_left (hi hfa),ite_eq_left (hi hfb)]
    · have hno (x : _) (hx : x ∈ f '' Icc a b) : x ∉ Schoenflies.outside J :=
        Set.disjoint_left.mp Schoenflies.disjoint_inside_outside (hi hx)
      rw [ite_eq_right (hno _ hfa),ite_eq_right (hno _ hfb)]
  · rcases hV with rfl | rfl
    · have hno (x : _) (hx : x ∈ f '' Icc a b) : x ∉ Schoenflies.inside J :=
        Set.disjoint_left.mp Schoenflies.disjoint_inside_outside.symm (ho hx)
      rw [ite_eq_right (hno _ hfa),ite_eq_right (hno _ hfb)]
    · rw [ite_eq_left (ho hfa),ite_eq_left (ho hfb)]

#print axioms signed_count_for_region

end ThrackleGeometry
