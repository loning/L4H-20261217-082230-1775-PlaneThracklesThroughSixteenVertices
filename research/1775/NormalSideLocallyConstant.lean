import NormalChartHalfBoxes

open Set SmoothCrossings
open scoped Topology

namespace ThrackleGeometry

/-- The side reached by small positive displacements in one chart is
locally constant along the regular arc. -/
theorem normal_chart_positive_side_locally_constant
    (e : OpenPartialHomeomorph Plane Plane) (J : Set Schoenflies.Plane)
    (hJ : Schoenflies.IsSeparating J) (S : Set ℝ)
    (hsource : ∀ s ∈ S, (s,0) ∈ e.source)
    (hlocal : ∀ s ∈ S, ∀ᶠ z : Plane in 𝓝 (s,0),
      euclideanHomeomorph (e z) ∈ J ↔ z.2 = 0) :
    let side (s : ℝ) := ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      euclideanHomeomorph (e (s,t)) ∈ Schoenflies.inside J
    ∀ s ∈ S, ∀ᶠ u in 𝓝[S] s, side u ↔ side s := by
  let side (s : ℝ) := ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
    euclideanHomeomorph (e (s,t)) ∈ Schoenflies.inside J
  change ∀ s ∈ S, ∀ᶠ u in 𝓝[S] s, side u ↔ side s
  intro s hs
  obtain ⟨ε,hε,hbox⟩ := normal_chart_jordan_half_boxes e (hsource s hs) hJ (hlocal s hs)
  have hsI : s ∈ Ioo (s-ε) (s+ε) := ⟨by linarith,by linarith⟩
  have hN : Ioo (s-ε) (s+ε) ∈ 𝓝[S] s :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hsI.1 hsI.2)
  have hp : Ioo (0 : ℝ) ε ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hε
  rcases hbox with h | h
  · have hn (v : ℝ) (hv : v ∈ Ioo (s-ε) (s+ε)) : ¬ side v := by
      intro ht
      obtain ⟨t,ht',hi⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) ε from hp) |>.and ht).exists
      exact disjoint_left.mp Schoenflies.disjoint_inside_outside hi
        (h.2 (mem_image_of_mem _ ⟨hv,ht'⟩))
    exact ((show ∀ᶠ u : ℝ in 𝓝[S] s, u ∈ Ioo (s-ε) (s+ε) from hN)).mono fun u hu => iff_of_false (hn u hu) (hn s hsI)
  · have hp' (v : ℝ) (hv : v ∈ Ioo (s-ε) (s+ε)) : side v :=
      ((show ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) ε from hp)).mono fun _ ht => h.2 (mem_image_of_mem _ ⟨hv,ht⟩)
    exact ((show ∀ᶠ u : ℝ in 𝓝[S] s, u ∈ Ioo (s-ε) (s+ε) from hN)).mono fun u hu => iff_of_true (hp' u hu) (hp' s hsI)

#print axioms normal_chart_positive_side_locally_constant

end ThrackleGeometry
