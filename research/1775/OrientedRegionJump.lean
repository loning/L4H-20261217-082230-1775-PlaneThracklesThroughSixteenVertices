import CrossingRegionJump

open Set SmoothCrossings Metric
open scoped Topology

namespace ThrackleGeometry

open Classical in
/-- The indicator of a named region changes by the sign of the crossing
when that region lies to the right of the directed boundary. -/
theorem named_region_indicator_jump (g f : ℝ → Plane)
    (hg : ContDiff ℝ 2 g) {s t : ℝ} (hreg : deriv g s ≠ 0)
    (hf : ContDiffAt ℝ 1 f t) (hgf : f t = g s)
    (e : OpenPartialHomeomorph Plane Plane) (he : (s,0) ∈ e.source)
    (heq : (e : Plane → Plane) = normalCoordinates g)
    (hne : crossingDet (deriv g s) (deriv f t) ≠ 0)
    {J W V : Set Schoenflies.Plane} (hJ : Schoenflies.IsSeparating J)
    (hWV : Schoenflies.IsRegionPair J W V)
    (hlocal : ∀ᶠ z : Plane in 𝓝 (s,0), euclideanHomeomorph (e z) ∈ J ↔ z.2 = 0)
    (outgoing : Bool)
    (hpositive : ∀ᶠ v : ℝ in 𝓝[>] (0 : ℝ),
      euclideanHomeomorph (e (s,v)) ∈ if outgoing then W else V) :
    let value (u : ℝ) : ℤ := if euclideanHomeomorph (f u) ∈ V then 1 else 0
    let sign : ℤ := if 0 < crossingDet (deriv g s) (deriv f t) then 1 else -1
    ∃ η > 0, ∀ a ∈ Ioo (t-η) t, ∀ b ∈ Ioo t (t+η),
      value a - value b = (if outgoing then 1 else -1) * sign := by
  obtain ⟨ε,hε,hboxes⟩ := normal_chart_jordan_half_boxes e he hJ hlocal
  obtain ⟨η,hη,hcross⟩ := crossing_normal_half_boxes g f hg hreg hf hgf e he heq hne hε
  let L := Ioo (s-ε) (s+ε) ×ˢ Ioo (-ε) (0 : ℝ)
  let U := Ioo (s-ε) (s+ε) ×ˢ Ioo (0 : ℝ) ε
  let E := euclideanHomeomorph ∘ (e : Plane → Plane)
  let F := euclideanHomeomorph ∘ f
  let positive := 0 < crossingDet (deriv g s) (deriv f t)
  have hnear : ∀ᶠ v : ℝ in 𝓝[>] (0 : ℝ), v ∈ Ioo (0 : ℝ) ε := Ioo_mem_nhdsGT hε
  have hs : s ∈ Ioo (s-ε) (s+ε) := ⟨by linarith,by linarith⟩
  obtain ⟨v,hv,hpos⟩ := (hnear.and hpositive).exists
  have hvU : E (s,v) ∈ E '' U := mem_image_of_mem E ⟨hs,hv⟩
  change E (s,v) ∈ (if outgoing then W else V) at hpos
  have hboxes' : (E '' L ⊆ W ∧ E '' U ⊆ V) ∨ (E '' L ⊆ V ∧ E '' U ⊆ W) := by
    rcases hWV with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hboxes
    · exact hboxes.symm
  have hchosen : if outgoing then E '' L ⊆ V ∧ E '' U ⊆ W
      else E '' L ⊆ W ∧ E '' U ⊆ V := by
    cases outgoing
    · refine hboxes'.resolve_right fun h => ?_
      exact disjoint_left.mp hWV.disjoint (h.2 hvU) hpos
    · refine hboxes'.resolve_left fun h => ?_
      exact disjoint_left.mp hWV.disjoint hpos (h.2 hvU)
  change (if positive then F '' Ioo (t-η) t ⊆ E '' L ∧ F '' Ioo t (t+η) ⊆ E '' U
    else F '' Ioo (t-η) t ⊆ E '' U ∧ F '' Ioo t (t+η) ⊆ E '' L) at hcross
  refine ⟨η,hη,fun a ha b hb => ?_⟩
  change (if F a ∈ V then (1 : ℤ) else 0) - (if F b ∈ V then 1 else 0) =
    (if outgoing then 1 else -1) * (if positive then 1 else -1)
  have ha' := mem_image_of_mem F ha
  have hb' := mem_image_of_mem F hb
  have hnot {z : Schoenflies.Plane} (hz : z ∈ W) : z ∉ V :=
    disjoint_left.mp hWV.disjoint hz
  cases outgoing <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hchosen ⊢
  · by_cases hp : positive
    · rw [ite_eq_left hp] at hcross
      simp [hp,hnot (hchosen.1 (hcross.1 ha')),hchosen.2 (hcross.2 hb')]
    · rw [ite_eq_right hp] at hcross
      simp [hp,hchosen.2 (hcross.1 ha'),hnot (hchosen.1 (hcross.2 hb'))]
  · by_cases hp : positive
    · rw [ite_eq_left hp] at hcross
      simp [hp,hchosen.1 (hcross.1 ha'),hnot (hchosen.2 (hcross.2 hb'))]
    · rw [ite_eq_right hp] at hcross
      simp [hp,hnot (hchosen.2 (hcross.1 ha')),hchosen.1 (hcross.2 hb')]

#print axioms named_region_indicator_jump

end ThrackleGeometry
