import CutWalkSurjective
import Schoenflies.TwoArcs

open Set SmoothCrossings

namespace ThrackleGeometry

/-- The actual boundary is parametrized clockwise by normalized arclength
in the rectangle coordinates. -/
theorem chart_cut_walk_loop {w δ s : ℝ} (hw : 0 < w) (hδ : 0 < δ)
    (hs : s ∈ Ioo (-w) (1+w)) (e : OpenPartialHomeomorph Plane Plane)
    (hQ : cutRectangleWithCaps w δ ⊆ e.source) :
    let f := fun t : ℝ => euclideanHomeomorph (e (cutBoundaryWalk w δ s ((2*(1+2*w)+4*δ)*t)))
    Schoenflies.IsLoop f ∧ f '' Icc 0 1 = euclideanHomeomorph '' frontier (e '' cutRectangleWithCaps w δ) := by
  let L := 2*(1+2*w)+4*δ
  have hL : 0 < L := by dsimp [L]; linarith
  let g (t : ℝ) := cutBoundaryWalk w δ s (L*t)
  have hcs : frontier (cutRectangleWithCaps w δ) ⊆ e.source := by
    rw [cutRectangle_frontier]
    exact sdiff_subset.trans hQ
  have hparam : MapsTo (fun t : ℝ => L*t) (Icc 0 1) (Icc 0 L) :=
    fun _ ht => ⟨mul_nonneg hL.le ht.1,mul_le_of_le_one_right hL.le ht.2⟩
  have hg : MapsTo g (Icc 0 1) (frontier (cutRectangleWithCaps w δ)) :=
    (cutBoundaryWalk_frontier hw hδ hs).comp hparam
  have hcont : Continuous g := (continuous_cutBoundaryWalk w δ s).comp (continuous_const.mul continuous_id)
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · exact euclideanHomeomorph.continuous.comp_continuousOn
      (e.continuousOn.comp hcont.continuousOn (hg.mono_right hcs))
  · rw [mul_zero,mul_one,cutBoundaryWalk_close hw hδ hs]
  · intro t ht u hu he
    have hgu : g t = g u :=
      e.injOn (hcs (hg (Ico_subset_Icc_self ht))) (hcs (hg (Ico_subset_Icc_self hu)))
        (euclideanHomeomorph.injective he)
    have hi : MapsTo (fun t : ℝ => L*t) (Ico 0 1) (Ico 0 L) :=
      fun _ ht => ⟨mul_nonneg hL.le ht.1, mul_lt_of_lt_one_right hL ht.2⟩
    exact mul_left_cancel₀ hL.ne' (cutBoundaryWalk_injOn hw hδ hs (hi ht) (hi hu) hgu)
  · have hI : (fun t : ℝ => L*t) '' Icc 0 1 = Icc 0 L := by
      refine Subset.antisymm (mapsTo_iff_image_subset.mp hparam) ?_
      intro z hz
      refine ⟨z / L,⟨div_nonneg hz.1 hL.le,(div_le_one₀ hL).mpr hz.2⟩,?_⟩
      field_simp
    have hgImage : g '' Icc 0 1 = frontier (cutRectangleWithCaps w δ) := by
      calc
        g '' Icc 0 1 = cutBoundaryWalk w δ s '' ((fun t : ℝ => L*t) '' Icc 0 1) :=
          (image_image (cutBoundaryWalk w δ s) (fun t : ℝ => L*t) _).symm
        _ = _ := by rw [hI,cutBoundaryWalk_image hw hδ hs]
    change (euclideanHomeomorph ∘ e ∘ g) '' Icc (0 : ℝ) 1 = _
    calc
      _ = euclideanHomeomorph '' (e '' (g '' Icc (0:ℝ) 1)) := by
        exact ((image_image (e : Plane → Plane) g _).symm.trans rfl) ▸
          (image_image (euclideanHomeomorph : Plane → Schoenflies.Plane) ((e : Plane → Plane) ∘ g) _).symm
      _ = _ := by rw [hgImage, chart_cutRectangle_frontier e hQ]

theorem chart_cut_walk_at_exit {w δ s : ℝ} (hw : 0 < w) (hδ : 0 < δ)
    (hs : s ∈ Ioo (-w) (1+w)) (e : OpenPartialHomeomorph Plane Plane)
    (z : Plane) (hx : z.1 ∈ Ioo (-w) (1+w)) (hy : z.2 = δ ∨ z.2 = -δ) :
    let L := 2*(1+2*w)+4*δ
    let t := cutBoundaryDistance w δ s z / L
    t ∈ Ico 0 1 ∧
      euclideanHomeomorph (e (cutBoundaryWalk w δ s (L*t))) = euclideanHomeomorph (e z) := by
  dsimp only
  have hL : 0 < 2*(1+2*w)+4*δ := by linarith
  obtain ⟨hb,he⟩ := cutBoundaryWalk_at_distance hw hδ hs z hx hy
  refine ⟨⟨div_nonneg hb.1 hL.le,(div_lt_one₀ hL).mpr hb.2⟩,?_⟩
  rw [mul_div_cancel₀ _ hL.ne', he]

#print axioms chart_cut_walk_loop
#print axioms chart_cut_walk_at_exit

end ThrackleGeometry
