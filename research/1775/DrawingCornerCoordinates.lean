import CutCornerAngle
import OutwardArc

open Set SmoothCrossings ContinuousLinearMap

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

/-- The strict chart derivatives of an incident edge give the same
counterclockwise separation from the cut edge as the drawing tangents. -/
theorem drawing_corner_coordinates (h : drawing30 p a b c) (r i : Fin m) (v : Fin n)
    (hi : incident a b v i) (hr : incident a b v r) (hir : i ≠ r)
    (e : OpenPartialHomeomorph Plane Plane)
    (hsource : ∀ t ∈ Icc (0 : ℝ) 1, (t,0) ∈ e.source)
    (heq : (e : Plane → Plane) = normalCoordinates (c r)) :
    let s : ℝ := if a r = v then 0 else 1
    let f := outwardArc a c v i
    ∃ z : Plane,
      z.2 ≠ 0 ∧
      e.symm (f 0) = (s,0) ∧
      HasStrictDerivAt (fun t => (e.symm (f t)).1) z.1 0 ∧
      HasStrictDerivAt (fun t => (e.symm (f t)).2) z.2 0 ∧
      ccwSeparation (outgoingAngle a c v r) (outgoingAngle a c v i) =
        ccwSeparation (if a r = v then 0 else Real.pi) (planeToComplex z).arg := by
  dsimp only
  let s : ℝ := if a r = v then 0 else 1
  let f := outwardArc a c v i
  let g := c r
  have hs : s ∈ Icc 0 1 := by unfold s; split <;> norm_num
  have hregular : deriv g s ≠ 0 := (h.2.2.2.1 r).2.2.2.2.1 _ hs
  have hg : ContDiff ℝ 2 g := (h.2.2.2.1 r).2.2.1.of_le (by simp)
  have hc : g s = p v := by
    by_cases ht : a r = v
    · simpa [g,s,ht] using (h.2.2.2.1 r).1.trans (congrArg p ht)
    · simpa [g,s,ht] using (h.2.2.2.1 r).2.1.trans (congrArg p (hr.resolve_left ht))
  have hmeet : f 0 = g s := (outwardArc_zero h hi).trans hc.symm
  have hf : HasStrictDerivAt f (deriv f 0) 0 :=
    ((outwardArc_contDiff h v i).contDiffAt.hasStrictFDerivAt (by decide)).hasStrictDerivAt
  obtain ⟨E,hE,hderiv⟩ := normalCoordinates_hasStrictFDerivAt g hg s hregular
  have hz : e (s,0) = f 0 := by
    rw [heq,normalCoordinates,hmeet]
    simp [g]
  have hft : f 0 ∈ e.target := hz ▸ e.map_source (hsource s hs)
  have heinv : e.symm (f 0) = (s,0) := hz ▸ e.left_inv (hsource s hs)
  have hinv : HasStrictFDerivAt e.symm (E.symm : Plane →L[ℝ] Plane) (f 0) := by
    apply e.hasStrictFDerivAt_symm hft
    rw [heinv,heq]
    exact hderiv
  let z := E.symm (deriv f 0)
  have hxy : HasStrictDerivAt (e.symm ∘ f) z 0 := hinv.comp_hasStrictDerivAt 0 hf
  have hdz : z.1 • deriv g s + z.2 • quarterTurn (deriv g s) = outgoingTangent a c v i := by
    rw [← hE, show E z = deriv f 0 from E.apply_symm_apply _]
    exact outwardArc_deriv_zero v i
  have hrT : outgoingTangent a c v r = if a r = v then deriv g s else -deriv g s := by
    change (if a r = v then (1 : ℝ) else -1) • deriv g s = _
    split <;> simp
  have hzne : z.2 ≠ 0 := by
    intro hz0
    rw [hz0,zero_smul,add_zero] at hdz
    by_cases hh : a r = v
    · apply outgoingTangent_transverse h hi hr hir z.1
      simpa [hrT,hh] using hdz.symm
    · apply outgoingTangent_transverse h hi hr hir (-z.1)
      simpa [hrT,hh,neg_smul,smul_neg] using hdz.symm
  have hnz : z ≠ 0 := fun h => hzne (congrArg Prod.snd h)
  have hx := ((fst ℝ ℝ ℝ).hasStrictFDerivAt (x := e.symm (f 0))).comp_hasStrictDerivAt 0 hxy
  have hy := ((snd ℝ ℝ ℝ).hasStrictFDerivAt (x := e.symm (f 0))).comp_hasStrictDerivAt 0 hxy
  refine ⟨z,hzne,heinv,hx,hy,?_⟩
  change ccwSeparation (planeToComplex (outgoingTangent a c v r)).arg
    (planeToComplex (outgoingTangent a c v i)).arg = _
  rw [hrT,← hdz]
  simpa using cut_corner_angle_separation (decide (a r = v)) hregular hnz

#print axioms drawing_corner_coordinates

end ThrackleGeometry
