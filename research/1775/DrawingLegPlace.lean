import DrawingLegExit

open Set SmoothCrossings Thrackle

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

theorem cutExitPlace_left_of_crossing {s t δ : ℝ} (hδ : 0 < δ)
    {z : Plane} (hx : s ≤ z.1 ∧ z.1 ≤ t) (hy : z.2 = δ) :
    cutExitPlace s t z = .left := by
  simp [cutExitPlace, hx.1.not_gt, hx.2.not_gt, hy, hδ.not_gt]

theorem cutExitPlace_right_of_crossing {s t δ : ℝ} (hδ : 0 < δ)
    {z : Plane} (hx : s ≤ z.1 ∧ z.1 ≤ t) (hy : z.2 = -δ) :
    cutExitPlace s t z = .right := by
  simp [cutExitPlace, hx.1.not_gt, hx.2.not_gt, hy, hδ]

theorem cutExitPlace_crossing (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ)
    {r : Fin m} (l : DrawingLeg a b r) (hind : independent a b l.edge r)
    {s t δ : ℝ} (hδ : 0 < δ) (z : Plane) (hx : s ≤ z.1 ∧ z.1 ≤ t)
    (hy : z.2 = if (l.vertex = a l.edge) = (crossingSign h l.edge r = 1) then δ else -δ) :
    cutExitPlace s t z = place (tangentialDrawingPattern h hgp) r.val l.edge.val l.vertex.val := by
  rw [drawingPattern_place_independent h hgp hind]
  split_ifs at hy ⊢
  · exact cutExitPlace_left_of_crossing hδ hx hy
  · exact cutExitPlace_right_of_crossing hδ hx hy

theorem cutExitPlace_corner (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ)
    {r : Fin m} (l : DrawingLeg a b r) {u : Fin n}
    (hu : incident a b u l.edge) (hur : incident a b u r)
    {s : ℝ} (hs : s < 1-s) (z : Plane)
    (hx : |z.1 - (if a r = u then 0 else 1)| < s) :
    cutExitPlace s (1-s) z = place (tangentialDrawingPattern h hgp) r.val l.edge.val l.vertex.val := by
  rw [drawingPattern_place_corner h hgp l.edge_ne_cut hu hur]
  unfold cutExitPlace
  by_cases he : a r = u
  · have hlt : z.1 < s := by simpa [he] using (abs_lt.mp hx).2
    simp [he,hlt]
  · have hlt : 1-s < z.1 := by
      have hn := (abs_lt.mp hx).1
      simp only [ite_eq_right he] at hn
      linarith
    simp [he, (hs.trans hlt).not_gt, hlt]

/-- On a fixed long side, an edge contributes just one of its two legs. -/
theorem crossing_leg_on_same_side (h : drawing30 p a b c) {r : Fin m}
    {l k : DrawingLeg a b r} (he : l.edge = k.edge) {δ : ℝ} (hδ : 0 < δ)
    {z u : Plane} (hz : z.2 = if (l.vertex = a l.edge) = (crossingSign h l.edge r = 1) then δ else -δ)
    (hu : u.2 = if (k.vertex = a k.edge) = (crossingSign h k.edge r = 1) then δ else -δ)
    (hzu : z.2 = u.2) :
    (l.vertex = a l.edge) = (k.vertex = a k.edge) := by
  rw [← he] at hu
  rw [hz,hu] at hzu
  have hne : δ ≠ -δ := by linarith
  by_cases hw : crossingSign h l.edge r = 1 <;>
    by_cases hl : l.vertex = a l.edge <;> by_cases hk : k.vertex = a l.edge <;>
    simp_all

end ThrackleGeometry
