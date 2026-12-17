import DrawingCutCrossingOrder
import VertexRotation

open Set SmoothCrossings

namespace ThrackleGeometry

/-- For two edges crossing the cut independently, the order of their exits
on either long side agrees with the exact author crossing order. -/
theorem drawing_cut_crossing_endpoint_order_matches_pattern
    {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}
    (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ) (r : Fin m) :
    ∃ (w δ : ℝ) (e : OpenPartialHomeomorph Plane Plane),
      0 < w ∧ 0 < δ ∧ (e : Plane → Plane) = normalCoordinates (c r) ∧
      cutRectangleWithCaps w δ ⊆ e.source ∧
      c r '' Icc 0 1 ⊆ e '' cutRectangleInteriorWithCaps w δ ∧
      ∃ (tailExit headExit : Fin m → ℝ),
        (∀ i, i ≠ r → independent a b i r →
          tailExit i ∈ Ioo 0 (meeting h i r).1 ∧ headExit i ∈ Ioo (meeting h i r).1 1 ∧
          (e.symm (c i (tailExit i))).2 = (if crossingSign h i r = 1 then δ else -δ) ∧
          (e.symm (c i (headExit i))).2 = (if crossingSign h i r = 1 then -δ else δ) ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            c i t ∈ e '' cutRectangleWithCaps w δ ↔ t ∈ Icc (tailExit i) (headExit i))) ∧
        ∀ i j, i ≠ j → i ≠ r → j ≠ r → independent a b i r → independent a b j r →
          ∀ x ∈ ({tailExit i, headExit i} : Set ℝ),
          ∀ y ∈ ({tailExit j, headExit j} : Set ℝ),
            ((tangentialDrawingPattern h hgp).lt r.val i.val j.val = true ↔
              (e.symm (c i x)).1 < (e.symm (c j y)).1) := by
  obtain ⟨w,δ,e,hw,hδ,he,hQ,hcover,tx,hx,hcross,horder⟩ := drawing_cut_crossing_endpoint_order h r
  refine ⟨w,δ,e,hw,hδ,he,hQ,hcover,tx,hx,hcross,?_⟩
  intro i j hij hir hjr hI hJ x hx' y hy'
  have hI' : independent a b r i := ⟨hI.1.symm,hI.2.2.1.symm,hI.2.1.symm,hI.2.2.2.symm⟩
  have hJ' : independent a b r j := ⟨hJ.1.symm,hJ.2.2.1.symm,hJ.2.1.symm,hJ.2.2.2.symm⟩
  have hn := meeting_parameters_ne h hgp hir.symm hjr.symm hij hI' hJ'
  rw [meeting_swap h hir,meeting_swap h hjr] at hn
  have hp : (tangentialDrawingPattern h hgp).lt r.val i.val j.val = true ↔
      (meeting h i r).2 < (meeting h j r).2 := by
    rw [tangentialDrawingPattern,drawingPattern_order,meeting_swap h hir,
      meeting_swap h hjr]
    rfl
  rw [hp]
  refine ⟨fun hlt => horder i j hir hjr hI hJ hlt x hx' y hy',?_⟩
  intro hlt
  rcases lt_or_gt_of_ne hn with h | h
  · exact h
  · exact (lt_asymm hlt (horder j i hjr hir hJ hI h y hy' x hx')).elim

#print axioms drawing_cut_crossing_endpoint_order_matches_pattern

end ThrackleGeometry
