import ExteriorCrosscutRegion

open Set SmoothCrossings

namespace ThrackleGeometry

/-- The bounded region of the cut curve is exactly the open cut. -/
theorem chart_cut_inside_eq {w δ s : ℝ} (hw : 0 < w) (hδ : 0 < δ)
    (hs : s ∈ Ioo (-w) (1+w)) (e : OpenPartialHomeomorph Plane Plane)
    (hQ : cutRectangleWithCaps w δ ⊆ e.source) :
    let K := euclideanHomeomorph '' (e '' cutRectangleWithCaps w δ)
    let U := euclideanHomeomorph '' (e '' cutRectangleInteriorWithCaps w δ)
    Schoenflies.IsSeparating (frontier K) ∧ Schoenflies.inside (frontier K) = U ∧
      Schoenflies.outside (frontier K) = Kᶜ := by
  let Q := cutRectangleWithCaps w δ
  let Q₀ := cutRectangleInteriorWithCaps w δ
  let E := euclideanHomeomorph ∘ (e : Plane → Plane)
  let K := E '' Q
  let U := E '' Q₀
  have hK : euclideanHomeomorph '' (e '' Q) = K := image_image _ _ _
  have hU : euclideanHomeomorph '' (e '' Q₀) = U := image_image _ _ _
  have hQsub : Q₀ ⊆ Q := fun _ h => ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩
  have hKc : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (euclideanHomeomorph.continuous.comp_continuousOn (e.continuousOn.mono hQ))
  have hInt : interior K = U := by
    rw [← hK, ← euclideanHomeomorph.image_interior, chart_cutRectangle_interior e hQ,hU]
  have hUo : IsOpen U := hInt ▸ isOpen_interior
  dsimp only
  rw [hK,hU]
  change Schoenflies.IsSeparating (frontier K) ∧ Schoenflies.inside (frontier K) = U ∧
    Schoenflies.outside (frontier K) = Kᶜ
  have hFdiff : frontier K = K \ U := by rw [frontier,hKc.isClosed.closure_eq,hInt]
  have hF : frontier U ⊆ frontier K := by
    rw [hUo.frontier_eq,hFdiff]
    exact sdiff_subset_sdiff_left (closure_minimal (image_mono hQsub) hKc.isClosed)
  obtain ⟨f,hf⟩ := chart_cut_walk_loop hw hδ hs e hQ
  have hJ : Schoenflies.IsJordanCurve (frontier K) := by
    rw [← hK, ← euclideanHomeomorph.image_frontier,← hf]
    exact ⟨_,f,rfl⟩
  have hSep := Schoenflies.jordan_curve_theorem hJ
  have hUc : IsConnected U :=
    ((isConnected_Ioo (show -w < 1+w by linarith)).prod
      (isConnected_Ioo (show -δ < δ by linarith))).image E
      (euclideanHomeomorph.continuous.comp_continuousOn (e.continuousOn.mono (hQsub.trans hQ)))
  have hdis : U ⊆ (frontier K)ᶜ := by
    rw [hFdiff]
    exact fun _ hz ha => ha.2 hz
  obtain ⟨z,hz⟩ := hUc.nonempty
  have hcomp := Schoenflies.Plane.connectedComponentIn_eq_of_frontier_disjoint
    hUo hUc.isPreconnected hdis
    (Set.eq_empty_iff_forall_notMem.mpr (fun z hz => hz.2 (hF hz.1))) hz
  have hzi : z ∈ Schoenflies.inside (frontier K) :=
    ⟨hdis hz, hcomp.symm ▸ hKc.isBounded.subset (image_mono hQsub)⟩
  have hEq := (hSep.connectedComponentIn_eq_inside hzi).symm.trans hcomp
  refine ⟨hSep,hEq,?_⟩
  have h_cover := Schoenflies.inside_union_outside (frontier K)
  rw [hEq] at h_cover
  ext x
  constructor
  · intro hx hxK
    have hxU : x ∈ U := by
      by_contra hn
      exact Schoenflies.outside_subset_compl hx (by
        rw [frontier,hKc.isClosed.closure_eq,hInt]
        exact ⟨hxK,hn⟩)
    exact disjoint_left.mp Schoenflies.disjoint_inside_outside (hEq.symm ▸ hxU) hx
  · intro hx
    have hmem : x ∈ U ∪ Schoenflies.outside (frontier K) := by
      rw [h_cover]
      exact fun hh => hx ((hFdiff ▸ hh).1)
    exact hmem.resolve_left (fun hu => hx (image_mono hQsub hu))

#print axioms chart_cut_inside_eq

end ThrackleGeometry
