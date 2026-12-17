import DrawingLeg

open Set SmoothCrossings Thrackle

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

theorem outwardArc_otherEnd (h : drawing30 p a b c) {i : Fin m} {v u : Fin n}
    (hv : incident a b v i) (hu : incident a b u i) (hne : v ≠ u) (t : ℝ) :
    outwardArc a c v i t = outwardArc a c u i (1 - t) := by
  rcases hv with hv | hv <;> rcases hu with hu | hu
  · exact (hne (hv.symm.trans hu)).elim
  · rw [outwardArc, outwardArc, ite_eq_left hv,
      ite_eq_right (fun e => (h.2.1 i).ne (e.trans hu.symm)), sub_sub_cancel]
  · rw [outwardArc, outwardArc, ite_eq_right (fun e => (h.2.1 i).ne (e.trans hv.symm)),
      ite_eq_left hu]
  · exact (hne (hv.symm.trans hu)).elim

def CutLegExit.point {r : Fin m} {l : DrawingLeg a b r} {w δ : ℝ}
    {e : OpenPartialHomeomorph Plane Plane} (x : CutLegExit l c w δ e) : Plane :=
  e.symm (outwardArc a c l.vertex l.edge x.parameter)

private theorem cutLegExit_unique {r : Fin m} {l : DrawingLeg a b r} {w δ : ℝ}
    {e : OpenPartialHomeomorph Plane Plane} (x y : CutLegExit l c w δ e) :
    x.parameter = y.parameter := by
  rcases le_total x.parameter y.parameter with h | h
  · exact (y.closedCut _ ⟨x.parameter_mem.1.le,h⟩).mp
      ((x.closedCut _ ⟨x.parameter_mem.1.le,le_rfl⟩).mpr rfl)
  · exact ((x.closedCut _ ⟨y.parameter_mem.1.le,h⟩).mp
      ((y.closedCut _ ⟨y.parameter_mem.1.le,le_rfl⟩).mpr rfl)).symm

theorem CutLegExit.point_eq_of_leg {r : Fin m} {l k : DrawingLeg a b r} {w δ : ℝ}
    {e : OpenPartialHomeomorph Plane Plane} (x : CutLegExit l c w δ e)
    (y : CutLegExit k c w δ e) (he : l.edge = k.edge) (hv : l.vertex = k.vertex) :
    x.point = y.point := by
  have hl : l = k := by cases l; cases k; cases he; cases hv; rfl
  cases hl
  simp only [point, cutLegExit_unique x y]

theorem CutLegExit.point_eq_of_same_side (h : drawing30 p a b c) {r : Fin m}
    {l k : DrawingLeg a b r} {w δ : ℝ} {e : OpenPartialHomeomorph Plane Plane}
    (x : CutLegExit l c w δ e) (y : CutLegExit k c w δ e) (he : l.edge = k.edge)
    (hx : (l.vertex = a l.edge) = (k.vertex = a k.edge)) :
    x.point = y.point := by
  apply point_eq_of_leg x y he
  rcases l.incidence with hL | hL
  · exact hL.symm.trans ((congrArg a he).trans (hx.mp hL.symm).symm)
  · have hne : l.vertex ≠ a l.edge := fun hE => (h.2.1 l.edge).ne (hE.symm.trans hL.symm)
    have hn : k.vertex ≠ a k.edge := fun hE => hne (hx.mpr hE)
    exact hL.symm.trans ((congrArg b he).trans (k.incidence.resolve_left (Ne.symm hn)))

end ThrackleGeometry
