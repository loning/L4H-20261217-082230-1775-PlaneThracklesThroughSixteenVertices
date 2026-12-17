import DrawingCornerBoundary
import CutOrderTolerance

open Set SmoothCrossings

namespace ThrackleGeometry

/-- Separate the crossing exits from each other and from the two caps
using the same tolerance as in the cut construction. -/
theorem crossing_position_tolerance
    {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}
    (h : drawing30 p a b c) (r : Fin m) :
    ∃ τ > 0, τ < 1-τ ∧
      (∀ i j : Fin m, (meeting h i r).2 < (meeting h j r).2 →
        ∀ x y : ℝ, |x - (meeting h i r).2| < τ → |y - (meeting h j r).2| < τ → x < y) ∧
      ∀ i : Fin m, i ≠ r → independent a b i r → ∀ x : ℝ,
        |x - (meeting h i r).2| < τ → τ < x ∧ x < 1-τ := by
  let X := Fin m ⊕ Bool
  let pos : X → ℝ := Sum.elim (fun i => (meeting h i r).2) (fun b => if b then 1 else 0)
  obtain ⟨ε,hε,hOrder⟩ := coordinate_order_tolerance pos
  let τ := min (ε / 2) (1 / 4)
  have hτ : 0 < τ := lt_min (by positivity) (by norm_num)
  have htε : τ < ε := (min_le_left ..).trans_lt (by linarith)
  have hb : τ ≤ 1/4 := min_le_right ..
  refine ⟨τ,hτ,by linarith, ?_, ?_⟩
  · intro i j hlt x y hx hy
    exact hOrder (Sum.inl i) (Sum.inl j) hlt x y (hx.trans htε) (hy.trans htε)
  · intro i hi hind x hx
    obtain ⟨hlo,hhi⟩ := (meeting_interior h hi hind).2
    constructor
    · apply hOrder (Sum.inr false) (Sum.inl i) hlo
      · simpa [pos, abs_of_pos hτ] using htε
      · exact hx.trans htε
    · apply hOrder (Sum.inl i) (Sum.inr true) hhi
      · exact hx.trans htε
      · simp [pos, abs_of_pos hτ, htε]

#print axioms crossing_position_tolerance

end ThrackleGeometry
