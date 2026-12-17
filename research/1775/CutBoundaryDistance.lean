import CutCornerBoundary

open SmoothCrossings Thrackle

namespace ThrackleGeometry

/-- Measure distance around the rectangle clockwise from the top point
with first coordinate `s`. The argument lies on one of the long sides. -/
noncomputable def cutBoundaryDistance (w δ s : ℝ) (z : Plane) : ℝ :=
  if z.2 < 0 then 2 * (1 + w) + 2 * δ - s - z.1
  else if z.1 < s then 2 * (1 + 2 * w) + 4 * δ + z.1 - s
  else z.1 - s

/-- Identify the four successive groups of exit points in the clockwise walk. -/
noncomputable def cutExitPlace (s t : ℝ) (z : Plane) : Place :=
  if z.1 < s then .cornerX
  else if t < z.1 then .cornerY
  else if z.2 < 0 then .right else .left

/-- The clockwise boundary order on long-side exits, grouped as in
Definition 2.4, is the order of their distance along the rectangle. -/
theorem cutBoundaryDistance_lt_iff {w δ s t : ℝ}
    (hδ : 0 < δ) (hst : s < t) (z u : Plane)
    (hzx : -w < z.1 ∧ z.1 < 1+w) (hux : -w < u.1 ∧ u.1 < 1+w)
    (hzy : z.2 = δ ∨ z.2 = -δ) (huy : u.2 = δ ∨ u.2 = -δ) :
    cutBoundaryDistance w δ s z < cutBoundaryDistance w δ s u ↔
      (cutExitPlace s t z).item < (cutExitPlace s t u).item ∨
      ((cutExitPlace s t z) = (cutExitPlace s t u) ∧
        match cutExitPlace s t z with
        | .left => z.1 < u.1
        | .right => u.1 < z.1
        | .cornerY => cornerExitBefore false z u
        | .cornerX => cornerExitBefore true z u) := by
  rcases z with ⟨x,y⟩
  rcases u with ⟨v,k⟩
  change y = δ ∨ y = -δ at hzy
  change k = δ ∨ k = -δ at huy
  have hne : δ ≠ -δ := by linarith
  rcases hzy with hy | hy <;> rcases huy with hk | hk <;> rw [hy,hk] <;>
    simp [cutBoundaryDistance, cutExitPlace, cornerExitBefore, cornerExitOnSecondSide,
      hδ, hδ.not_gt, hne, hne.symm] <;>
    split_ifs <;> simp [Place.item] <;>
    linarith [hzx.1,hzx.2,hux.1,hux.2]

#print axioms cutBoundaryDistance_lt_iff

end ThrackleGeometry
