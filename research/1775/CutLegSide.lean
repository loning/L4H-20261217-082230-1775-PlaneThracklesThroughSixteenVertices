import DrawingLegPlace

open Set SmoothCrossings Thrackle

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

theorem cutExitPlace_left_vertical {δ s t : ℝ} (hδ : 0 < δ) {z : Plane}
    (hy : z.2 = δ ∨ z.2 = -δ) (hp : cutExitPlace s t z = .left) :
    z.2 = δ := by
  rcases hy with h | h
  · exact h
  unfold cutExitPlace at hp
  split_ifs at hp
  simp_all [neg_lt_zero.mpr hδ]

theorem cutExitPlace_right_vertical {δ s t : ℝ} (hδ : 0 < δ) {z : Plane}
    (hy : z.2 = δ ∨ z.2 = -δ) (hp : cutExitPlace s t z = .right) :
    z.2 = -δ := by
  rcases hy with h | h
  · unfold cutExitPlace at hp
    split_ifs at hp
    simp_all [hδ.not_gt]
  · exact h

theorem drawing_corner_rank_iff (h : drawing30 p a b c) {r i j : Fin m} {v : Fin n}
    (e : OpenPartialHomeomorph Plane Plane) (exit : Fin m → Fin n → ℝ)
    (hb : i ≠ j → (
      cornerExitBefore (decide (a r = v))
        (e.symm (outwardArc a c v i (exit i v))) (e.symm (outwardArc a c v j (exit j v))) ↔
      ((drawingInstance a b (drawingRotations h)).ccwFrom v.val r.val).idxOf j.val <
      ((drawingInstance a b (drawingRotations h)).ccwFrom v.val r.val).idxOf i.val)) :
    ((drawingInstance a b (drawingRotations h)).ccwFrom v.val r.val).idxOf j.val <
        ((drawingInstance a b (drawingRotations h)).ccwFrom v.val r.val).idxOf i.val ↔
      cornerExitBefore (decide (a r = v))
        (e.symm (outwardArc a c v i (exit i v))) (e.symm (outwardArc a c v j (exit j v))) := by
  by_cases he : i = j
  · subst j
    simp [cornerExitBefore]
  · exact (hb he).symm

end ThrackleGeometry
