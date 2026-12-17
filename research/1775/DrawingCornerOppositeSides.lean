import DrawingCornerPair

open Set SmoothCrossings

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

/-- Which side is reached after passing around the end of the cut, in the
clockwise boundary direction. -/
def cornerExitOnSecondSide (tail : Bool) (y : ℝ) : Prop :=
  if tail then 0 < y else y < 0

/-- If tangent j precedes tangent i in the counterclockwise vertex list
starting after the cut, a clockwise traversal visits the exit of i first
whenever their exits have opposite signs in the normal coordinate. -/
theorem drawing_corner_opposite_side_order
    (h : drawing30 p a b c) (r i j : Fin m) (v : Fin n)
    (hi : incident a b v i) (hj : incident a b v j) (hr : incident a b v r)
    (hir : i ≠ r) (hjr : j ≠ r)
    (e : OpenPartialHomeomorph Plane Plane)
    (hsource : ∀ t ∈ Icc (0 : ℝ) 1, (t,0) ∈ e.source)
    (heq : (e : Plane → Plane) = normalCoordinates (c r))
    (hangle : ccwSeparation (outgoingAngle a c v r) (outgoingAngle a c v j) <
      ccwSeparation (outgoingAngle a c v r) (outgoingAngle a c v i))
    {δ yᵢ yⱼ : ℝ} (hδ : 0 < δ) :
    let s : ℝ := if a r = v then 0 else 1
    yᵢ = (if 0 < crossingDet (deriv (c r) s) (outgoingTangent a c v i) then δ else -δ) →
    yⱼ = (if 0 < crossingDet (deriv (c r) s) (outgoingTangent a c v j) then δ else -δ) →
    yᵢ ≠ yⱼ →
    ¬ cornerExitOnSecondSide (decide (a r = v)) yᵢ ∧
      cornerExitOnSecondSide (decide (a r = v)) yⱼ := by
  dsimp only
  intro hYi hYj hne
  obtain ⟨z,hz,_,_,hyz,haz⟩ := drawing_corner_coordinates h r i v hi hr hir e hsource heq
  obtain ⟨w,hw,_,_,hyw,haw⟩ := drawing_corner_coordinates h r j v hj hr hjr e hsource heq
  have hnormal₁ : 0 < z.2 ↔ 0 < crossingDet (deriv (c r) (if a r = v then 0 else 1))
      (outgoingTangent a c v i) := drawing_corner_normal_sign h r i v hi hr e hsource heq hyz
  have hnormal₂ : 0 < w.2 ↔ 0 < crossingDet (deriv (c r) (if a r = v then 0 else 1))
      (outgoingTangent a c v j) := drawing_corner_normal_sign h r j v hj hr e hsource heq hyw
  rw [haz,haw] at hangle
  have hangle' : ccwSeparation (if decide (a r = v) then 0 else Real.pi) (planeToComplex w).arg <
      ccwSeparation (if decide (a r = v) then 0 else Real.pi) (planeToComplex z).arg := by
    simpa using hangle
  have hsign₁ : yᵢ = (if 0 < z.2 then δ else -δ) := by simpa only [hnormal₁] using hYi
  have hsign₂ : yⱼ = (if 0 < w.2 then δ else -δ) := by simpa only [hnormal₂] using hYj
  have hl (u : Plane) (y : ℝ) (hu : u.2 ≠ 0)
      (hy : y = (if 0 < u.2 then δ else -δ)) :
      cornerExitOnSecondSide (decide (a r = v)) y ↔
        cornerSecondSide (decide (a r = v)) (planeToComplex u) := by
    rcases lt_or_gt_of_ne hu with hn | hp
    · rw [hy,ite_eq_right hn.not_gt]
      by_cases ht : a r = v <;>
        simp [ht,cornerExitOnSecondSide,cornerSecondSide,planeToComplex,hn,hn.le,hδ,hδ.not_gt]
    · rw [hy,ite_eq_left hp]
      by_cases ht : a r = v <;>
        simp [ht,cornerExitOnSecondSide,cornerSecondSide,planeToComplex,hp,hp.not_gt,hδ,hδ.not_gt]
  rw [hl z yᵢ hz hsign₁,hl w yⱼ hw hsign₂]
  rcases (corner_direction_order (decide (a r = v)) hz hw).mp hangle' with hh | hh
  · exact hh
  · exfalso
    apply hne
    rw [hsign₁,hsign₂]
    have hi' : (0 < z.2) ↔ 0 < w.2 := by
      by_cases ht : a r = v
      · simpa [ht,cornerSecondSide,planeToComplex] using hh.1
      · have he : z.2 < 0 ↔ w.2 < 0 := by simpa [ht,cornerSecondSide,planeToComplex] using hh.1
        constructor
        · intro hp
          exact lt_of_le_of_ne (le_of_not_gt (fun hz' => hp.not_gt (he.mpr hz'))) hw.symm
        · intro hp
          exact lt_of_le_of_ne (le_of_not_gt (fun hw' => hp.not_gt (he.mp hw'))) hz.symm
    by_cases hp : 0 < z.2
    · simp only [ite_eq_left hp, ite_eq_left (hi'.mp hp)]
    · simp only [ite_eq_right hp, ite_eq_right (fun hw' => hp (hi'.mpr hw'))]

#print axioms drawing_corner_opposite_side_order

end ThrackleGeometry
