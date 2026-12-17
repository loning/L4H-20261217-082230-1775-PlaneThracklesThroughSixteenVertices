import CutEndpointStrip
import OutwardArc

open Set SmoothCrossings

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

/-- The adjacent edge, parametrised away from its shared vertex, has exactly
one local exit from a sufficiently small normal rectangle with long caps. -/
theorem drawing_adjacent_cut_cap (h : drawing30 p a b c) (r i : Fin m) (v : Fin n)
    (hir : i ≠ r) (hi : incident a b v i) (hr : incident a b v r)
    (e : OpenPartialHomeomorph Plane Plane)
    (hsource : ∀ s ∈ Icc (0 : ℝ) 1, (s,0) ∈ e.source)
    (heq : (e : Plane → Plane) = normalCoordinates (c r))
    {V : Set ℝ} (hV : IsOpen V) (hV0 : 0 ∈ V) :
    let s : ℝ := if a r = v then 0 else 1
    let f := outwardArc a c v i
    ∃ b M : ℝ, 0 < b ∧ b < 1 ∧ 0 < M ∧
      MapsTo f (Icc 0 b) e.target ∧ Icc 0 b ⊆ V ∧
      (∀ u ∈ Icc 0 b, deriv (fun t => (e.symm (f t)).2) u ≠ 0) ∧
      ∃ ε > 0, ∀ δ ∈ Ioo (0 : ℝ) ε, ∀ C > M,
        ∃ t ∈ Ioo 0 b,
          (e.symm (f t)).2 =
            (if 0 < crossingDet (deriv (c r) s) (outgoingTangent a c v i) then δ else -δ) ∧
          (e.symm (f t)).1 ∈ Ioo (-C * δ) (1 + C * δ) ∧
          |(e.symm (f t)).1 - s| < C * δ ∧
          (∀ u ∈ Icc 0 b,
            e.symm (f u) ∈ Icc (-C * δ) (1+C*δ) ×ˢ Icc (-δ) δ ↔ u ∈ Icc 0 t) ∧
          (∀ u ∈ Icc 0 b,
            e.symm (f u) ∈ Ioo (-C * δ) (1+C*δ) ×ˢ Ioo (-δ) δ ↔ u ∈ Ico 0 t) := by
  dsimp only
  let s : ℝ := if a r = v then 0 else 1
  let f := outwardArc a c v i
  have hs : s ∈ Icc 0 1 := by unfold s; split <;> norm_num
  have hc : c r s = p v := by
    by_cases ht : a r = v
    · simpa [s,ht] using (h.2.2.2.1 r).1.trans (congrArg p ht)
    · simpa [s,ht] using (h.2.2.2.1 r).2.1.trans (congrArg p (hr.resolve_left ht))
  have hreg : deriv (c r) s ≠ 0 := (h.2.2.2.1 r).2.2.2.2.1 _ hs
  have hf := outwardArc_contDiff h v i
  have hderiv : deriv f 0 = outgoingTangent a c v i := outwardArc_deriv_zero v i
  have hmeet : f 0 = c r s := (outwardArc_zero h hi).trans hc.symm
  have hdet : crossingDet (deriv (c r) s) (deriv f 0) ≠ 0 := by
    rw [hderiv]
    apply det_ne_zero_of_transverse (outgoingTangent_nonzero h v i)
    intro k heq'
    have hT : outgoingTangent a c v r = (if a r = v then (1 : ℝ) else -1) • deriv (c r) s := rfl
    apply outgoingTangent_transverse h hr hi hir.symm
      ((if a r = v then (1 : ℝ) else -1) * k)
    rw [hT, heq', smul_smul]
  have hg : ContDiff ℝ 2 (c r) := (h.2.2.2.1 r).2.2.1.of_le (by simp)
  simpa only [hderiv] using
    transverse_arc_cut_cap (c r) f hg hf s hs hreg hmeet hdet e (hsource s hs) heq hV hV0

#print axioms drawing_adjacent_cut_cap

end ThrackleGeometry
