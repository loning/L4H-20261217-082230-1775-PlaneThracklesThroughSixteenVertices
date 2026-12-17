import DrawingBoundaryOrder

open Set SmoothCrossings Thrackle

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

theorem outwardParameter_inj (v : Fin n) (i : Fin m) :
    Function.Injective (outwardParameter a v i) :=
  (outwardParameter_involutive v i).injective

theorem CutLegExit.arc_injOn (h : drawing30 p a b c) {r : Fin m} {l : DrawingLeg a b r}
    {w δ : ℝ} {e : OpenPartialHomeomorph Plane Plane} (x : CutLegExit l c w δ e) :
    InjOn (outwardArc a c l.vertex l.edge) (Icc 0 x.parameter) := by
  intro t ht s hs he
  have hp (v : ℝ) (hv : v ∈ Icc 0 x.parameter) :
      outwardParameter a l.vertex l.edge v ∈ Icc (0 : ℝ) 1 :=
    outwardParameter_maps l.vertex l.edge ⟨hv.1, hv.2.trans x.parameter_mem.2.le⟩
  rw [outwardArc_eq_parameter, outwardArc_eq_parameter] at he
  exact outwardParameter_inj l.vertex l.edge
    ((h.2.2.2.1 l.edge).2.2.2.1 (hp t ht) (hp s hs) he)

/-- An exterior leg lies outside the cut except at its exit. -/
theorem CutLegExit.exit_maps {r : Fin m} {l : DrawingLeg a b r} {w δ : ℝ}
    {e : OpenPartialHomeomorph Plane Plane} (x : CutLegExit l c w δ e)
    (hQ : cutRectangleWithCaps w δ ⊆ e.source) :
    e x.point = outwardArc a c l.vertex l.edge x.parameter := by
  have hx := (x.closedCut x.parameter ⟨x.parameter_mem.1.le,le_rfl⟩).mpr rfl
  obtain ⟨q,hq,hq'⟩ := hx
  unfold CutLegExit.point
  rw [← hq', e.left_inv (hQ hq)]

/-- Reversing an edge reverses the determinant sign at a crossing. -/
theorem outwardArc_deriv_at (v : Fin n) (i : Fin m) (t : ℝ) :
    deriv (outwardArc a c v i) t =
      (if a i = v then 1 else -1 : ℝ) • deriv (c i) (outwardParameter a v i t) := by
  by_cases hv : a i = v
  · have he : outwardArc a c v i = c i := by funext s; exact ite_eq_left hv
    simp [he,outwardParameter,hv]
  · have he : outwardArc a c v i = fun s => c i (1-s) := by
      funext s
      exact ite_eq_right hv
    rw [he, deriv_comp_const_sub, outwardParameter, ite_eq_right hv, ite_eq_right hv, neg_one_smul]

#print axioms CutLegExit.arc_injOn
#print axioms CutLegExit.exit_maps
#print axioms outwardArc_deriv_at

end ThrackleGeometry
