import DrawingCornerExit
import CutCornerExitOrder

open Set SmoothCrossings

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

/-- Before comparing corner exits, choose open parameter neighborhoods in
which the clockwise comparison of two arcs holds on each common side. -/
theorem drawing_corner_pair_exit_order
    (h : drawing30 p a b c) (r i j : Fin m) (v : Fin n)
    (hi : incident a b v i) (hj : incident a b v j) (hr : incident a b v r)
    (hir : i ≠ r) (hjr : j ≠ r)
    (e : OpenPartialHomeomorph Plane Plane)
    (hsource : ∀ t ∈ Icc (0 : ℝ) 1, (t,0) ∈ e.source)
    (heq : (e : Plane → Plane) = normalCoordinates (c r))
    (hangle : ccwSeparation (outgoingAngle a c v r) (outgoingAngle a c v j) <
      ccwSeparation (outgoingAngle a c v r) (outgoingAngle a c v i)) :
    let s : ℝ := if a r = v then 0 else 1
    let f := fun k t => e.symm (outwardArc a c v k t)
    let up := fun k => 0 < crossingDet (deriv (c r) s) (outgoingTangent a c v k)
    ∃ U V : Set ℝ, IsOpen U ∧ (0 : ℝ) ∈ U ∧ IsOpen V ∧ (0 : ℝ) ∈ V ∧
      ∀ x ∈ U, ∀ y ∈ V, 0 < x → 0 < y → (up i ↔ up j) →
      (f i x).2 = (f j y).2 →
      (0 < (f j y).2 → (f i x).1 < (f j y).1) ∧
      ((f j y).2 < 0 → (f j y).1 < (f i x).1) := by
  dsimp only
  let f := fun k t => e.symm (outwardArc a c v k t)
  let up := fun k => 0 < crossingDet (deriv (c r) (if a r = v then 0 else 1)) (outgoingTangent a c v k)
  obtain ⟨z,hz,hz0,hxz,hyz,haz⟩ := drawing_corner_coordinates h r i v hi hr hir e hsource heq
  obtain ⟨w,hw,hw0,hxw,hyw,haw⟩ := drawing_corner_coordinates h r j v hj hr hjr e hsource heq
  have hseed : (f i 0).1 = (f j 0).1 :=
    congrArg Prod.fst (hz0.trans hw0.symm)
  have hnormal₁ : 0 < z.2 ↔ up i := drawing_corner_normal_sign h r i v hi hr e hsource heq hyz
  have hnormal₂ : 0 < w.2 ↔ up j := drawing_corner_normal_sign h r j v hj hr e hsource heq hyw
  rw [haz,haw] at hangle
  by_cases hsame : up i ↔ up j
  · have hnormal : 0 < (planeToComplex z).im ↔ 0 < (planeToComplex w).im :=
      hnormal₁.trans (hsame.trans hnormal₂.symm)
    have hsep :
        ccwSeparation (if decide (a r = v) then 0 else Real.pi) (planeToComplex w).arg <
          ccwSeparation (if decide (a r = v) then 0 else Real.pi) (planeToComplex z).arg := by
      simpa using hangle
    obtain ⟨U,V,hU,hU0,hV,hV0,hpair⟩ := cut_corner_same_side_order
      (decide (a r = v)) hxz.hasDerivAt hyz.hasDerivAt hxw.hasDerivAt hyw.hasDerivAt
      hseed (congrArg Prod.snd hz0) (congrArg Prod.snd hw0) hz hw hnormal hsep
    exact ⟨U,V,hU,hU0,hV,hV0,fun x hx y hy hx0 hy0 _ he =>
      hpair x hx y hy hx0.ne' hy0.ne' he⟩
  · exact ⟨univ,univ,isOpen_univ,mem_univ _,isOpen_univ,mem_univ _,
      fun x _ y _ _ _ he _ => (hsame he).elim⟩

#print axioms drawing_corner_pair_exit_order

end ThrackleGeometry
