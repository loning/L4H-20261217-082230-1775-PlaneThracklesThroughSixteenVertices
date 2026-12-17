import CutWalkFrontier

open Set SmoothCrossings

namespace ThrackleGeometry

theorem cutBoundaryWalk_zero {w δ s : ℝ} (hw : 0 < w) (hδ : 0 < δ)
    (hs : s ∈ Ioo (-w) (1+w)) : cutBoundaryWalk w δ s 0 = (s,δ) := by
  simpa only [add_zero] using cutBoundaryWalk_upper_right hw hδ hs ⟨le_rfl,by linarith [hs.2]⟩

theorem cutBoundaryWalk_close {w δ s : ℝ} (hw : 0 < w) (hδ : 0 < δ)
    (hs : s ∈ Ioo (-w) (1+w)) :
    cutBoundaryWalk w δ s (2*(1+2*w)+4*δ) = cutBoundaryWalk w δ s 0 := by
  rw [cutBoundaryWalk_zero hw hδ hs,
    cutBoundaryWalk_upper_left hw hδ hs ⟨by linarith [hs.1],le_rfl⟩]
  exact Prod.ext (by dsimp; ring) rfl

/-- The walk covers every point on the rectangular boundary in one turn. -/
theorem cutBoundaryWalk_image {w δ s : ℝ} (hw : 0 < w) (hδ : 0 < δ)
    (hs : s ∈ Ioo (-w) (1+w)) :
    cutBoundaryWalk w δ s '' Icc 0 (2*(1+2*w)+4*δ) = frontier (cutRectangleWithCaps w δ) := by
  refine Subset.antisymm (mapsTo_iff_image_subset.mp (cutBoundaryWalk_frontier hw hδ hs)) ?_
  rintro ⟨x,y⟩ h
  rw [cutRectangle_frontier] at h
  change ((-w ≤ x ∧ x ≤ 1+w) ∧ (-δ ≤ y ∧ y ≤ δ)) ∧
    ¬ ((-w < x ∧ x < 1+w) ∧ (-δ < y ∧ y < δ)) at h
  obtain ⟨⟨⟨hxl,hxr⟩,⟨hyl,hyr⟩⟩,hb⟩ := h
  by_cases he : y = δ
  · subst y
    by_cases hx : x < s
    · refine ⟨2*(1+2*w)+4*δ+x-s,⟨by linarith [hs.2],by linarith⟩,?_⟩
      rw [cutBoundaryWalk_upper_left hw hδ hs ⟨by linarith,by linarith⟩]
      exact Prod.ext (by dsimp; ring) rfl
    · refine ⟨x-s,⟨by linarith [le_of_not_gt hx],by linarith [hs.1]⟩,?_⟩
      rw [cutBoundaryWalk_upper_right hw hδ hs ⟨by linarith [le_of_not_gt hx],by linarith⟩]
      exact Prod.ext (by dsimp; ring) rfl
  by_cases he' : y = -δ
  · subst y
    refine ⟨2*(1+w)+2*δ-s-x,⟨by linarith [hs.2],by linarith [hs.1]⟩,?_⟩
    rw [cutBoundaryWalk_bottom hδ hs ⟨by linarith,by linarith⟩]
    exact Prod.ext (by dsimp; ring) rfl
  by_cases hr : x = 1+w
  · subst x
    refine ⟨1+w-s+δ-y,⟨by linarith [hs.2],by linarith [hs.1]⟩,?_⟩
    rw [cutBoundaryWalk_right hw hδ hs ⟨by linarith,by linarith⟩]
    exact Prod.ext rfl (by dsimp; ring)
  have hl : x = -w := by
    by_contra hl
    exact hb ⟨⟨lt_of_le_of_ne hxl (Ne.symm hl),lt_of_le_of_ne hxr hr⟩,
      ⟨lt_of_le_of_ne hyl (Ne.symm he'),lt_of_le_of_ne hyr he⟩⟩
  subst x
  refine ⟨1+w-s+2*δ+(1+w - -w)+δ+y,⟨by linarith [hs.2],by linarith [hs.1]⟩,?_⟩
  rw [cutBoundaryWalk_left hw hδ hs ⟨by linarith,by linarith⟩]
  exact Prod.ext rfl (by dsimp; ring)

#print axioms cutBoundaryWalk_image

end ThrackleGeometry
