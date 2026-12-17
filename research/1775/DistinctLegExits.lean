import ExteriorRegionAtExit

open Set SmoothCrossings
open scoped Topology

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

/-- Distinct exterior legs reach distinct points of the cut boundary. -/
theorem CutLegExit.distinct_exits (h : drawing30 p a b c) {r : Fin m}
    {l k : DrawingLeg a b r} {w δ : ℝ} {e : OpenPartialHomeomorph Plane Plane}
    (x : CutLegExit l c w δ e) (y : CutLegExit k c w δ e)
    (hQ : cutRectangleWithCaps w δ ⊆ e.source)
    (hcover : c r '' Icc 0 1 ⊆ e '' cutRectangleInteriorWithCaps w δ)
    (hoff : ∀ i j, i ≠ r → j ≠ r → i ≠ j → independent a b i j →
      c i (meeting h i j).1 ∉ e '' cutRectangleWithCaps w δ)
    (hne : l.edge ≠ k.edge ∨ l.vertex ≠ k.vertex) :
    euclideanHomeomorph (e x.point) ≠ euclideanHomeomorph (e y.point) := by
  intro he
  have hx : x.parameter ∈ Icc (0 : ℝ) x.parameter := ⟨x.parameter_mem.1.le,le_rfl⟩
  have hy : y.parameter ∈ Icc (0 : ℝ) y.parameter := ⟨y.parameter_mem.1.le,le_rfl⟩
  have hc := euclideanHomeomorph.injective he
  rw [x.exit_maps hQ,y.exit_maps hQ] at hc
  by_cases hEq : l.edge = k.edge
  · have hd := x.disjoint_same_edge h y hcover hEq (hne.resolve_left (not_not_intro hEq))
    exact disjoint_left.mp hd (mem_image_of_mem _ hx) ⟨_,hy,hc.symm⟩
  · rcases x.meeting_cases h y hEq hx hy hc with ⟨_,hs,_⟩ | ⟨hI,hs,_⟩
    · exact x.parameter_mem.1.ne' hs
    · have hb := (x.closedCut _ hx).mpr rfl
      rw [hs,outwardArc_at_meeting h] at hb
      exact hoff _ _ l.edge_ne_cut k.edge_ne_cut hEq hI hb

#print axioms CutLegExit.distinct_exits

end ThrackleGeometry
