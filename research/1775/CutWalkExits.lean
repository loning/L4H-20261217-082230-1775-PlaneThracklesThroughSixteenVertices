import CutBoundaryWalk

open Set SmoothCrossings

namespace ThrackleGeometry

/-- The clockwise walk reaches each long-side point at its stated distance. -/
theorem cutBoundaryWalk_at_distance {w δ s : ℝ} (hw : 0 < w) (hδ : 0 < δ)
    (hs : s ∈ Ioo (-w) (1+w)) (z : Plane) (hx : z.1 ∈ Ioo (-w) (1+w))
    (hy : z.2 = δ ∨ z.2 = -δ) :
    cutBoundaryDistance w δ s z ∈ Ico 0 (2*(1+2*w)+4*δ) ∧
      cutBoundaryWalk w δ s (cutBoundaryDistance w δ s z) = z := by
  rcases hy with hy | hy
  · by_cases hxs : z.1 < s
    · have hdist : cutBoundaryDistance w δ s z = 2*(1+2*w)+4*δ + z.1 - s := by
        simp [cutBoundaryDistance,hy,hδ.not_gt,hxs]
      rw [hdist]
      refine ⟨⟨by linarith [hx.1,hs.2],by linarith⟩,?_⟩
      rw [cutBoundaryWalk_upper_left hw hδ hs]
      · exact Prod.ext (by dsimp; ring) hy.symm
      · exact ⟨by linarith [hx.1],by linarith⟩
    · have hdist : cutBoundaryDistance w δ s z = z.1-s := by
        simp [cutBoundaryDistance,hy,hδ.not_gt,hxs]
      rw [hdist]
      refine ⟨⟨by linarith [le_of_not_gt hxs],by linarith [hx.2,hs.1]⟩,?_⟩
      rw [cutBoundaryWalk_upper_right hw hδ hs ⟨by linarith [le_of_not_gt hxs],by linarith [hx.2]⟩]
      exact Prod.ext (by dsimp; ring) hy.symm
  · have hdist : cutBoundaryDistance w δ s z = 2*(1+w)+2*δ-s-z.1 := by
      simp [cutBoundaryDistance,hy,hδ]
    rw [hdist]
    refine ⟨⟨by linarith [hs.2,hx.2],by linarith [hs.1,hx.1]⟩,?_⟩
    rw [cutBoundaryWalk_bottom hδ hs ⟨by linarith [hx.2],by linarith [hx.1]⟩]
    exact Prod.ext (by dsimp; ring) hy.symm

#print axioms cutBoundaryWalk_at_distance

end ThrackleGeometry
