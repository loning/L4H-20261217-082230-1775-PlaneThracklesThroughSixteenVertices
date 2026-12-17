import CutRectangleFrontier

open Set SmoothCrossings

namespace ThrackleGeometry

/-- Starting at `(s, δ)`, move clockwise along the four sides of the cut. -/
noncomputable def cutBoundaryWalk (w δ s d : ℝ) : Plane :=
  let L := -w
  let R := 1+w
  let A := R-s
  let B := A + 2*δ
  let C := B + (R-L)
  let D := C + 2*δ
  let advance (length distance : ℝ) := max 0 (min length distance)
  (s + advance A d - advance (R-L) (d-B) + advance (s-L) (d-D),
   δ - advance (2*δ) (d-A) + advance (2*δ) (d-C))

theorem continuous_cutBoundaryWalk (w δ s : ℝ) :
    Continuous (cutBoundaryWalk w δ s) := by
  unfold cutBoundaryWalk
  fun_prop

theorem cutBoundaryWalk_upper_right {w δ s d : ℝ} (hw : 0 < w) (hδ : 0 < δ)
    (hs : -w < s ∧ s < 1+w) (h : d ∈ Icc (0 : ℝ) (1+w-s)) :
    cutBoundaryWalk w δ s d = (s+d,δ) := by
  dsimp only [cutBoundaryWalk]
  rw [min_eq_right h.2,max_eq_right h.1]
  have h₁ : d - (1+w-s + 2*δ) ≤ 0 := by linarith [h.2]
  have h₂ : d - (1+w-s + 2*δ + (1+w - -w) + 2*δ) ≤ 0 := by linarith [h.2]
  have h₃ : d - (1+w-s) ≤ 0 := by linarith [h.2]
  have h₄ : d - (1+w-s + 2*δ + (1+w - -w)) ≤ 0 := by linarith [h.2]
  rw [min_eq_right (show _ ≤ 1+w - -w by linarith [h₁]), max_eq_left h₁,
    min_eq_right (h₂.trans (by linarith [hs.1] : 0 ≤ s - -w)), max_eq_left h₂,
    min_eq_right (h₃.trans (by linarith : 0 ≤ 2*δ)), max_eq_left h₃,
    min_eq_right (h₄.trans (by linarith : 0 ≤ 2*δ)), max_eq_left h₄]
  simp

theorem cutBoundaryWalk_right {w δ s d : ℝ} (hw : 0 < w) (hδ : 0 < δ)
    (hs : -w < s ∧ s < 1+w) (h : d ∈ Icc (1+w-s) (1+w-s+2*δ)) :
    cutBoundaryWalk w δ s d = (1+w,δ - (d - (1+w-s))) := by
  dsimp only [cutBoundaryWalk]
  have h₁ : d - (1+w-s + 2*δ) ≤ 0 := by linarith [h.2]
  have h₂ : d - (1+w-s + 2*δ + (1+w - -w) + 2*δ) ≤ 0 := by linarith [h.2]
  have h₃ : 0 ≤ d - (1+w-s) := by linarith [h.1]
  have h₄ : d - (1+w-s + 2*δ + (1+w - -w)) ≤ 0 := by linarith [h.2]
  rw [min_eq_left h.1,max_eq_right (by linarith [hs.2] : 0 ≤ 1+w-s),
    min_eq_right (h₁.trans (by linarith : 0 ≤ 1+w - -w)),max_eq_left h₁,
    min_eq_right (h₂.trans (by linarith [hs.1] : 0 ≤ s - -w)),max_eq_left h₂,
    min_eq_right (show d - (1+w-s) ≤ 2*δ by linarith [h.2]),max_eq_right h₃,
    min_eq_right (h₄.trans (by linarith : 0 ≤ 2*δ)),max_eq_left h₄]
  apply Prod.ext <;> dsimp <;> ring

theorem cutBoundaryWalk_bottom {w δ s d : ℝ} (hδ : 0 < δ)
    (hs : -w < s ∧ s < 1+w)
    (h : d ∈ Icc (1+w-s+2*δ) (1+w-s+2*δ+(1+w - -w))) :
    cutBoundaryWalk w δ s d = (1+w - (d - (1+w-s+2*δ)), -δ) := by
  dsimp only [cutBoundaryWalk]
  have h₁ : 0 ≤ d - (1+w-s + 2*δ) := by linarith [h.1]
  have h₂ : d - (1+w-s + 2*δ + (1+w - -w) + 2*δ) ≤ 0 := by linarith [h.2]
  have h₃ : 2*δ ≤ d - (1+w-s) := by linarith [h.1]
  have h₄ : d - (1+w-s + 2*δ + (1+w - -w)) ≤ 0 := by linarith [h.2]
  rw [min_eq_left (show 1+w-s ≤ d by linarith [h.1]),max_eq_right (by linarith [hs.2] : 0 ≤ 1+w-s),
    min_eq_right (show d - (1+w-s+2*δ) ≤ (1+w - -w) by linarith [h.2]),max_eq_right h₁,
    min_eq_right (h₂.trans (by linarith [hs.1] : 0 ≤ s - -w)),max_eq_left h₂,
    min_eq_left h₃,max_eq_right (by linarith : 0 ≤ 2*δ),
    min_eq_right (h₄.trans (by linarith : 0 ≤ 2*δ)),max_eq_left h₄]
  apply Prod.ext <;> dsimp <;> ring

theorem cutBoundaryWalk_left {w δ s d : ℝ} (hw : 0 < w) (hδ : 0 < δ)
    (hs : -w < s ∧ s < 1+w)
    (h : d ∈ Icc (1+w-s+2*δ+(1+w - -w)) (1+w-s+2*δ+(1+w - -w)+2*δ)) :
    cutBoundaryWalk w δ s d = (-w, -δ + (d - (1+w-s+2*δ+(1+w - -w)))) := by
  dsimp only [cutBoundaryWalk]
  have h₁ : (1+w - -w) ≤ d - (1+w-s + 2*δ) := by linarith [h.1]
  have h₂ : d - (1+w-s + 2*δ + (1+w - -w) + 2*δ) ≤ 0 := by linarith [h.2]
  have h₃ : 2*δ ≤ d - (1+w-s) := by linarith [h.1]
  have h₄ : 0 ≤ d - (1+w-s + 2*δ + (1+w - -w)) := by linarith [h.1]
  rw [min_eq_left (show 1+w-s ≤ d by linarith [h.1]),max_eq_right (by linarith [hs.2] : 0 ≤ 1+w-s),
    min_eq_left h₁,max_eq_right (by linarith : 0 ≤ 1+w - -w),
    min_eq_right (h₂.trans (by linarith [hs.1] : 0 ≤ s - -w)),max_eq_left h₂,
    min_eq_left h₃,max_eq_right (by linarith : 0 ≤ 2*δ),
    min_eq_right (show _ ≤ 2*δ by linarith [h.2]),max_eq_right h₄]
  apply Prod.ext <;> dsimp <;> ring

theorem cutBoundaryWalk_upper_left {w δ s d : ℝ} (hw : 0 < w) (hδ : 0 < δ)
    (hs : -w < s ∧ s < 1+w)
    (h : d ∈ Icc (1+w-s+2*δ+(1+w - -w)+2*δ) (2*(1+2*w)+4*δ)) :
    cutBoundaryWalk w δ s d = (-w + (d - (1+w-s+2*δ+(1+w - -w)+2*δ)),δ) := by
  dsimp only [cutBoundaryWalk]
  have h₁ : (1+w - -w) ≤ d - (1+w-s + 2*δ) := by linarith [h.1]
  have h₂ : 0 ≤ d - (1+w-s + 2*δ + (1+w - -w) + 2*δ) := by linarith [h.1]
  have h₃ : 2*δ ≤ d - (1+w-s) := by linarith [h.1]
  have h₄ : 2*δ ≤ d - (1+w-s + 2*δ + (1+w - -w)) := by linarith [h.1]
  rw [min_eq_left (show 1+w-s ≤ d by linarith [h.1]),max_eq_right (by linarith [hs.2] : 0 ≤ 1+w-s),
    min_eq_left h₁,max_eq_right (by linarith : 0 ≤ 1+w - -w),
    min_eq_right (show _ ≤ s - -w by linarith [h.2]),max_eq_right h₂,
    min_eq_left h₃,max_eq_right (by linarith : 0 ≤ 2*δ),
    min_eq_left h₄,max_eq_right (by linarith : 0 ≤ 2*δ)]
  apply Prod.ext <;> dsimp <;> ring

end ThrackleGeometry
