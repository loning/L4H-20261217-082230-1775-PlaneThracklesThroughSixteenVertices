import DrawingBoundaryOrder

open Set SmoothCrossings

namespace ThrackleGeometry

theorem cutRectangle_interior (w δ : ℝ) :
    interior (cutRectangleWithCaps w δ) = cutRectangleInteriorWithCaps w δ := by
  simp only [cutRectangleWithCaps, cutRectangleInteriorWithCaps, interior_prod_eq, interior_Icc]

theorem cutRectangle_frontier (w δ : ℝ) :
    frontier (cutRectangleWithCaps w δ) =
      cutRectangleWithCaps w δ \ cutRectangleInteriorWithCaps w δ := by
  have hclosed : IsClosed (cutRectangleWithCaps w δ) := isClosed_Icc.prod isClosed_Icc
  rw [frontier, hclosed.closure_eq, cutRectangle_interior]

theorem chart_cutRectangle_interior {w δ : ℝ}
    (e : OpenPartialHomeomorph Plane Plane) (hQ : cutRectangleWithCaps w δ ⊆ e.source) :
    interior (e '' cutRectangleWithCaps w δ) = e '' cutRectangleInteriorWithCaps w δ := by
  let Q := cutRectangleWithCaps w δ
  let U := cutRectangleInteriorWithCaps w δ
  have hU : U ⊆ Q := fun _ h => ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩
  have hUopen : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hT : interior (e '' Q) ⊆ e.target := interior_subset.trans (mapsTo_iff_image_subset.mp
    (e.mapsTo.mono_left hQ))
  apply Subset.antisymm
  · intro z hz
    let V := e.symm '' interior (e '' Q)
    have hVopen : IsOpen V := e.symm.isOpen_image_of_subset_source isOpen_interior hT
    have hVQ : V ⊆ Q := by
      rintro _ ⟨v,hv,rfl⟩
      obtain ⟨q,hq,hqv⟩ := interior_subset hv
      rw [← hqv, e.left_inv (hQ hq)]
      exact hq
    have hVU : V ⊆ U := by
      change V ⊆ cutRectangleInteriorWithCaps w δ
      rw [← cutRectangle_interior]
      exact interior_maximal hVQ hVopen
    exact ⟨e.symm z,hVU (mem_image_of_mem _ hz),e.right_inv (hT hz)⟩
  · exact interior_maximal (image_mono hU) (e.isOpen_image_of_subset_source hUopen (hU.trans hQ))

theorem chart_cutRectangle_frontier {w δ : ℝ}
    (e : OpenPartialHomeomorph Plane Plane) (hQ : cutRectangleWithCaps w δ ⊆ e.source) :
    frontier (e '' cutRectangleWithCaps w δ) = e '' frontier (cutRectangleWithCaps w δ) := by
  have hK : IsCompact (e '' cutRectangleWithCaps w δ) :=
    (isCompact_Icc.prod isCompact_Icc : IsCompact (cutRectangleWithCaps w δ)).image_of_continuousOn
      (e.continuousOn.mono hQ)
  have hU : cutRectangleInteriorWithCaps w δ ⊆ cutRectangleWithCaps w δ :=
    fun _ h => ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩
  rw [frontier,hK.isClosed.closure_eq,chart_cutRectangle_interior e hQ,cutRectangle_frontier,
    (e.injOn.mono hQ).image_sdiff,inter_eq_right.mpr hU]

#print axioms chart_cutRectangle_frontier

end ThrackleGeometry
