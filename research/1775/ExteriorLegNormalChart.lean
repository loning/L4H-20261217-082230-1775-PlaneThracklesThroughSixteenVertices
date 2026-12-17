import CrossingSide
import ExteriorLegMeet

open Set SmoothCrossings
open scoped Topology

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

theorem outwardArc_contDiff_two (h : drawing30 p a b c) (v : Fin n) (i : Fin m) :
    ContDiff ℝ 2 (outwardArc a c v i) := by
  have hc : ContDiff ℝ 2 (c i) := (h.2.2.2.1 i).2.2.1.of_le (by simp)
  rcases eq_or_ne (a i) v with hl | hl
  · exact (show outwardArc a c v i = c i by funext t; exact ite_eq_left hl) ▸ hc
  · have heq : outwardArc a c v i = fun t => c i (1-t) := by funext t; exact ite_eq_right hl
    rw [heq]
    exact hc.comp (contDiff_const.sub contDiff_id)

theorem outwardArc_regular (h : drawing30 p a b c) (v : Fin n) (i : Fin m)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : deriv (outwardArc a c v i) s ≠ 0 := by
  rw [outwardArc_deriv_at]
  apply smul_ne_zero
  · split <;> norm_num
  · exact (h.2.2.2.1 i).2.2.2.2.1 _ (outwardParameter_maps v i hs)

/-- On the open first leg, the complete crosscut loop is locally the
horizontal axis of the first leg's normal chart. -/
theorem first_leg_normal_chart
    (h : drawing30 p a b c) {r : Fin m} {l k : DrawingLeg a b r} {w δ : ℝ}
    {e : OpenPartialHomeomorph Plane Plane}
    (x : CutLegExit l c w δ e) (y : CutLegExit k c w δ e)
    (hQ : cutRectangleWithCaps w δ ⊆ e.source) (hne : l.edge ≠ k.edge)
    (hv : l.vertex = k.vertex) (A : Set Schoenflies.Plane) (hA : IsClosed A)
    (hAC : A ⊆ frontier (euclideanHomeomorph '' (e '' cutRectangleWithCaps w δ))) :
    let f := outwardArc a c l.vertex l.edge
    let J := A ∪ ((euclideanHomeomorph ∘ f) '' Icc 0 x.parameter ∪
      (euclideanHomeomorph ∘ outwardArc a c k.vertex k.edge) '' Icc 0 y.parameter)
    ∃ E : OpenPartialHomeomorph Plane Plane,
      (E : Plane → Plane) = normalCoordinates f ∧
      (∀ s ∈ Ioo 0 x.parameter, (s,0) ∈ E.source) ∧
      ∀ s ∈ Ioo 0 x.parameter, ∀ᶠ z : Plane in 𝓝 (s,0),
        euclideanHomeomorph (E z) ∈ J ↔ z.2 = 0 := by
  let f := outwardArc a c l.vertex l.edge
  let g := outwardArc a c k.vertex k.edge
  let B := euclideanHomeomorph ⁻¹' A ∪ g '' Icc 0 y.parameter
  have hf := outwardArc_contDiff_two h l.vertex l.edge
  have hfI : InjOn f (Icc 0 1) := by
    intro s hs t ht heq
    change outwardArc a c l.vertex l.edge s = outwardArc a c l.vertex l.edge t at heq
    rw [outwardArc_eq_parameter, outwardArc_eq_parameter] at heq
    exact outwardParameter_inj l.vertex l.edge ((h.2.2.2.1 l.edge).2.2.2.1
      (outwardParameter_maps l.vertex l.edge hs) (outwardParameter_maps l.vertex l.edge ht) heq)
  obtain ⟨ε,hε,E,hsource,hEq⟩ := normalCoordinates_regular_arc f hf hfI (fun _ hs => outwardArc_regular h l.vertex l.edge hs)
  have hB : IsClosed B := (hA.preimage euclideanHomeomorph.continuous).union
    (isCompact_Icc.image (outwardArc_contDiff h k.vertex k.edge).continuous).isClosed
  have hK : IsClosed (euclideanHomeomorph '' (e '' cutRectangleWithCaps w δ)) :=
    (((isCompact_Icc.prod isCompact_Icc : IsCompact (cutRectangleWithCaps w δ)).image_of_continuousOn
      (e.continuousOn.mono hQ)).image euclideanHomeomorph.continuous).isClosed
  have hsC (s : ℝ) (hs : s ∈ Ioo 0 x.parameter) : (s,0) ∈ E.source := by
    rw [hsource]
    exact Metric.self_subset_thickening hε _ ⟨⟨hs.1.le,hs.2.le.trans x.parameter_mem.2.le⟩,rfl⟩
  refine ⟨E,hEq,hsC,?_⟩
  intro s hs
  have hsB : f s ∉ B := by
    rintro (ha | ⟨t,ht,heq⟩)
    · have hm := hK.closure_eq ▸ frontier_subset_closure (hAC ha)
      exact hs.2.ne ((x.closedCut _ (Ioo_subset_Icc_self hs)).mp
        (euclideanHomeomorph.injective.mem_set_image.mp hm))
    · rcases x.meeting_cases h y hne (Ioo_subset_Icc_self hs) ht heq.symm with hzero | hind
      · exact hs.1.ne' hzero.2.1
      · rcases l.incidence with hl | hl <;> rcases k.incidence with hk | hk
        · exact hind.1.1 (hl.trans (hv.trans hk.symm))
        · exact hind.1.2.1 (hl.trans (hv.trans hk.symm))
        · exact hind.1.2.2.1 (hl.trans (hv.trans hk.symm))
        · exact hind.1.2.2.2 (hl.trans (hv.trans hk.symm))
  have h0 (t : ℝ) : E (t,0) = f t := by rw [hEq]; simp [normalCoordinates]
  have hloc := crossing_chart_straightens_side f s 0 (Icc 0 x.parameter) isCompact_Icc
    (Icc_mem_nhds hs.1 hs.2) (x.arc_injOn h) hf.continuous B hB hsB E (hsC s hs) h0
  filter_upwards [hloc] with z hz
  change euclideanHomeomorph (E z) ∈ A ∪ ((euclideanHomeomorph ∘ f) '' Icc 0 x.parameter ∪
    (euclideanHomeomorph ∘ g) '' Icc 0 y.parameter) ↔ _
  have hmem (u : ℝ → Plane) (S : Set ℝ) :
      euclideanHomeomorph (E z) ∈ (euclideanHomeomorph ∘ u) '' S ↔ E z ∈ u '' S := by
    rw [show (euclideanHomeomorph ∘ u) '' S = euclideanHomeomorph '' (u '' S) from (image_image _ u S).symm]
    exact euclideanHomeomorph.injective.mem_set_image
  simp only [mem_union,hmem] at *
  change (euclideanHomeomorph (E z) ∈ A ∨ E z ∈ f '' Icc 0 x.parameter ∨
      E z ∈ g '' Icc 0 y.parameter) ↔ z.2 = 0
  change (E z ∈ f '' Icc 0 x.parameter ∨
      (euclideanHomeomorph (E z) ∈ A ∨ E z ∈ g '' Icc 0 y.parameter)) ↔ z.2 = 0 at hz
  tauto

#print axioms first_leg_normal_chart

end ThrackleGeometry
