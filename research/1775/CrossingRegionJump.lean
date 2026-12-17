import CrossingNormalHalfBoxes

open Set SmoothCrossings Metric
open scoped Topology

namespace ThrackleGeometry

open Classical in
/-- A transverse crossing changes the region indicator by the determinant
sign, with a fixed factor determined by the positive normal side. -/
theorem crossing_region_indicator_jump (g f : ℝ → Plane)
    (hg : ContDiff ℝ 2 g) {s t : ℝ} (hreg : deriv g s ≠ 0)
    (hf : ContDiffAt ℝ 1 f t) (hgf : f t = g s)
    (e : OpenPartialHomeomorph Plane Plane) (he : (s,0) ∈ e.source)
    (heq : (e : Plane → Plane) = normalCoordinates g)
    (hne : crossingDet (deriv g s) (deriv f t) ≠ 0)
    {J : Set Schoenflies.Plane} (hJ : Schoenflies.IsSeparating J)
    (hlocal : ∀ᶠ z : Plane in 𝓝 (s,0), euclideanHomeomorph (e z) ∈ J ↔ z.2 = 0) :
    let value (u : ℝ) : ℤ := if euclideanHomeomorph (f u) ∈ Schoenflies.inside J then 1 else 0
    let side : Prop := ∀ᶠ v : ℝ in 𝓝[>] (0 : ℝ),
      euclideanHomeomorph (e (s,v)) ∈ Schoenflies.inside J
    let sign : ℤ := if 0 < crossingDet (deriv g s) (deriv f t) then 1 else -1
    ∃ η > 0, ∀ a ∈ Ioo (t-η) t, ∀ b ∈ Ioo t (t+η),
      value a - value b = (if side then -1 else 1) * sign := by
  classical
  dsimp only
  obtain ⟨ε,hε,hboxes⟩ := normal_chart_jordan_half_boxes e he hJ hlocal
  obtain ⟨η,hη,hcross⟩ := crossing_normal_half_boxes g f hg hreg hf hgf e he heq hne hε
  let L := Ioo (s-ε) (s+ε) ×ˢ Ioo (-ε) (0 : ℝ)
  let U := Ioo (s-ε) (s+ε) ×ˢ Ioo (0 : ℝ) ε
  let E := euclideanHomeomorph ∘ (e : Plane → Plane)
  let F := euclideanHomeomorph ∘ f
  let side := ∀ᶠ v : ℝ in 𝓝[>] (0 : ℝ), euclideanHomeomorph (e (s,v)) ∈ Schoenflies.inside J
  let positive := 0 < crossingDet (deriv g s) (deriv f t)
  have hnear : ∀ᶠ v : ℝ in 𝓝[>] (0 : ℝ), v ∈ Ioo (0 : ℝ) ε := Ioo_mem_nhdsGT hε
  have hs : s ∈ Ioo (s-ε) (s+ε) := ⟨by linarith,by linarith⟩
  change (E '' L ⊆ Schoenflies.inside J ∧ E '' U ⊆ Schoenflies.outside J) ∨
    (E '' L ⊆ Schoenflies.outside J ∧ E '' U ⊆ Schoenflies.inside J) at hboxes
  change (if positive then F '' Ioo (t-η) t ⊆ E '' L ∧ F '' Ioo t (t+η) ⊆ E '' U
    else F '' Ioo (t-η) t ⊆ E '' U ∧ F '' Ioo t (t+η) ⊆ E '' L) at hcross
  refine ⟨η,hη,fun a ha b hb => ?_⟩
  change (if F a ∈ Schoenflies.inside J then (1 : ℤ) else 0) -
    (if F b ∈ Schoenflies.inside J then (1 : ℤ) else 0) =
    (if side then -1 else 1)*(if positive then 1 else -1)
  have hout (x : Schoenflies.Plane) (hx : x ∈ Schoenflies.outside J) :
      x ∉ Schoenflies.inside J := fun hi => disjoint_left.mp Schoenflies.disjoint_inside_outside hi hx
  rcases hboxes with h | h
  · have hside : ¬ side := by
      intro hh
      obtain ⟨v,hv,hi⟩ := (hnear.and hh).exists
      exact hout _ (h.2 (mem_image_of_mem E ⟨hs,hv⟩)) hi
    by_cases hp : positive
    · rw [ite_eq_left hp] at hcross
      simp [hside,hp,h.1 (hcross.1 (mem_image_of_mem F ha)),hout _ (h.2 (hcross.2 (mem_image_of_mem F hb)))]
    · rw [ite_eq_right hp] at hcross
      simp [hside,hp,hout _ (h.2 (hcross.1 (mem_image_of_mem F ha))),h.1 (hcross.2 (mem_image_of_mem F hb))]
  · have hside : side := hnear.mono (fun _ hv => h.2 (mem_image_of_mem E ⟨hs,hv⟩))
    by_cases hp : positive
    · rw [ite_eq_left hp] at hcross
      simp [hside,hp,hout _ (h.1 (hcross.1 (mem_image_of_mem F ha))),h.2 (hcross.2 (mem_image_of_mem F hb))]
    · rw [ite_eq_right hp] at hcross
      simp [hside,hp,h.2 (hcross.1 (mem_image_of_mem F ha)),hout _ (h.1 (hcross.2 (mem_image_of_mem F hb)))]

#print axioms crossing_region_indicator_jump

end ThrackleGeometry
