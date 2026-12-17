import DrawingCornerOppositeSides

open SmoothCrossings

namespace ThrackleGeometry

/-- The clockwise boundary order at a corner advances along the upper
long side and retreats along the lower one. -/
def cornerExitBefore (tail : Bool) (z u : Plane) : Prop :=
  if z.2 = u.2 then
    (0 < u.2 ∧ z.1 < u.1) ∨ (u.2 < 0 ∧ u.1 < z.1)
  else ¬ cornerExitOnSecondSide tail z.2 ∧ cornerExitOnSecondSide tail u.2

theorem cornerExitBefore_asymm (tail : Bool) {z u : Plane}
    (h : cornerExitBefore tail z u) : ¬ cornerExitBefore tail u z := by
  intro hr
  unfold cornerExitBefore at h hr
  by_cases he : z.2 = u.2
  · rw [ite_eq_left he] at h
    rw [ite_eq_left he.symm, he] at hr
    rcases h with ⟨hup,hx⟩ | ⟨hdn,hx⟩ <;>
      rcases hr with ⟨hup',hx'⟩ | ⟨hdn',hx'⟩ <;> linarith
  · rw [ite_eq_right he] at h
    rw [ite_eq_right (Ne.symm he)] at hr
    exact h.1 hr.2

theorem cornerExitBefore_of_side_comparisons (tail : Bool) {z u : Plane}
    (hu : u.2 ≠ 0)
    (he : z.2 = u.2 → (0 < u.2 → z.1 < u.1) ∧ (u.2 < 0 → u.1 < z.1))
    (hn : z.2 ≠ u.2 → ¬ cornerExitOnSecondSide tail z.2 ∧ cornerExitOnSecondSide tail u.2) :
    cornerExitBefore tail z u := by
  unfold cornerExitBefore
  by_cases h : z.2 = u.2
  · rw [ite_eq_left h]
    rcases lt_or_gt_of_ne hu with hp | hp
    · exact Or.inr ⟨hp,(he h).2 hp⟩
    · exact Or.inl ⟨hp,(he h).1 hp⟩
  · rw [ite_eq_right h]
    exact hn h

#print axioms cornerExitBefore_asymm
#print axioms cornerExitBefore_of_side_comparisons

end ThrackleGeometry
