import NormalSideLocallyConstant
import Mathlib.Topology.LocallyConstant.Basic

open Set SmoothCrossings
open scoped Topology

namespace ThrackleGeometry

/-- Along a connected piece of a regular arc, one normal direction
stays in a fixed region of the Jordan curve. -/
theorem normal_chart_positive_side_constant
    (e : OpenPartialHomeomorph Plane Plane) (J : Set Schoenflies.Plane)
    (hJ : Schoenflies.IsSeparating J) (S : Set ℝ) (hS : IsPreconnected S)
    (hsource : ∀ s ∈ S, (s,0) ∈ e.source)
    (hlocal : ∀ s ∈ S, ∀ᶠ z : Plane in 𝓝 (s,0),
      euclideanHomeomorph (e z) ∈ J ↔ z.2 = 0) :
    let side (s : ℝ) := ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      euclideanHomeomorph (e (s,t)) ∈ Schoenflies.inside J
    ∀ s ∈ S, ∀ t ∈ S, side s ↔ side t := by
  let side (s : ℝ) := ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
    euclideanHomeomorph (e (s,t)) ∈ Schoenflies.inside J
  have hloc := normal_chart_positive_side_locally_constant e J hJ S hsource hlocal
  have hloc' : IsLocallyConstant (side ∘ (Subtype.val : S → ℝ)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have h := hloc x.val x.property
    rw [nhds_subtype_eq_comap]
    change ∀ᶠ y : S in Filter.comap Subtype.val (𝓝 (x.val : ℝ)), side y.val = side x.val
    have hm : ∀ᶠ u : ℝ in 𝓝 x.val, u ∈ S → (side u ↔ side x.val) :=
      eventually_nhdsWithin_iff.mp h
    exact (hm.comap Subtype.val).mono fun y hy => propext (hy y.property)
  have hu : IsPreconnected (univ : Set S) := isPreconnected_iff_preconnectedSpace.mp hS |>.isPreconnected_univ
  change ∀ s ∈ S, ∀ t ∈ S, side s ↔ side t
  intro s hs t ht
  exact Iff.of_eq (hloc'.apply_eq_of_isPreconnected hu (mem_univ (⟨s,hs⟩ : S)) (mem_univ (⟨t,ht⟩ : S)))

#print axioms normal_chart_positive_side_constant

end ThrackleGeometry
