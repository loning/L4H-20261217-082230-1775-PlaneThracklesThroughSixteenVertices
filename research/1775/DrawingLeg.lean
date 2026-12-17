import DrawingExitPlace
import CutBoundaryDistance

open Set SmoothCrossings Thrackle

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

/-- A leg is attached to an endpoint of its edge outside the cut. -/
structure DrawingLeg (a b : Fin m → Fin n) (r : Fin m) where
  edge : Fin m
  vertex : Fin n
  incidence : incident a b vertex edge
  awayTail : vertex ≠ a r
  awayHead : vertex ≠ b r

theorem DrawingLeg.edge_ne_cut {r : Fin m} (l : DrawingLeg a b r) : l.edge ≠ r := by
  rintro he
  obtain hl | hl := l.incidence <;> rw [he] at hl
  · exact l.awayTail hl.symm
  · exact l.awayHead hl.symm

/-- Compare the exit positions on an uncut drawing using the crossing order
of its exact extracted pattern. -/
theorem crossing_exit_lt_iff (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ)
    {r i j : Fin m} (hir : i ≠ r) (hjr : j ≠ r)
    (hI : independent a b i r) (hJ : independent a b j r) {x y : ℝ}
    (hxy : i = j → x = y)
    (hforward : (meeting h i r).2 < (meeting h j r).2 → x < y)
    (hback : (meeting h j r).2 < (meeting h i r).2 → y < x) :
    (tangentialDrawingPattern h hgp).lt r.val i.val j.val = true ↔ x < y := by
  have hp : (tangentialDrawingPattern h hgp).lt r.val i.val j.val = true ↔
      (meeting h i r).2 < (meeting h j r).2 := by
    rw [tangentialDrawingPattern, drawingPattern_order, meeting_swap h hir, meeting_swap h hjr]
    rfl
  rw [hp]
  refine ⟨hforward, fun hlt => ?_⟩
  by_cases hij : i = j
  · exact (ne_of_lt hlt (hxy hij)).elim
  have hI' : independent a b r i := ⟨hI.1.symm,hI.2.2.1.symm,hI.2.1.symm,hI.2.2.2.symm⟩
  have hJ' : independent a b r j := ⟨hJ.1.symm,hJ.2.2.1.symm,hJ.2.1.symm,hJ.2.2.2.symm⟩
  have hn := meeting_parameters_ne h hgp hir.symm hjr.symm hij hI' hJ'
  rw [meeting_swap h hir, meeting_swap h hjr] at hn
  rcases lt_or_gt_of_ne hn with h' | h'
  · exact h'
  · exact (lt_asymm hlt (hback h')).elim

/-- A reported exit lies strictly between the two short sides of the cut
and exactly on a long side. Its exterior leg uses the interval from the
exit parameter to the attached vertex. -/
structure CutLegExit {r : Fin m} (l : DrawingLeg a b r)
    (c : Fin m → ℝ → P30) (w δ : ℝ) (e : OpenPartialHomeomorph Plane Plane) where
  parameter : ℝ
  parameter_mem : parameter ∈ Ioo (0 : ℝ) 1
  horizontal : (e.symm (outwardArc a c l.vertex l.edge parameter)).1 ∈ Ioo (-w) (1+w)
  vertical : let y := (e.symm (outwardArc a c l.vertex l.edge parameter)).2
             y = δ ∨ y = -δ
  transverse : deriv (fun t => (e.symm (outwardArc a c l.vertex l.edge t)).2) parameter ≠ 0
  closedCut : ∀ t ∈ Icc 0 parameter,
    outwardArc a c l.vertex l.edge t ∈ e '' cutRectangleWithCaps w δ ↔ t = parameter
  openCut : ∀ t ∈ Icc 0 parameter,
    outwardArc a c l.vertex l.edge t ∉ e '' cutRectangleInteriorWithCaps w δ

end ThrackleGeometry
