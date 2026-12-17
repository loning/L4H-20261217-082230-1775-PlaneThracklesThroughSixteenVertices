import ExteriorLegNormalChart
import ExteriorLegCrossing
import OrientedRegionJump

open Set SmoothCrossings Thrackle
open scoped Topology

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

open Classical in
/-- A crossing in the open legs contributes the author's signed term
to the change in the indicator of the selected region. -/
theorem exterior_leg_crossing_jump
    (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ)
    {r : Fin m} {l j : DrawingLeg a b r} {w δ : ℝ}
    {e : OpenPartialHomeomorph Plane Plane} (x : CutLegExit l c w δ e) (y : CutLegExit j c w δ e)
    (hij : l.edge ≠ j.edge) (hi : independent a b l.edge j.edge)
    (hl : l.edge ≠ j.edge → independent a b l.edge j.edge →
      (meetsLeg (tangentialDrawingPattern h hgp) r.val l.edge.val l.vertex.val j.edge.val = true ↔
        outwardParameter a l.vertex l.edge (meeting h l.edge j.edge).1 ∈ Ioo 0 x.parameter))
    (hj : j.edge ≠ l.edge → independent a b j.edge l.edge →
      (meetsLeg (tangentialDrawingPattern h hgp) r.val j.edge.val j.vertex.val l.edge.val = true ↔
        outwardParameter a j.vertex j.edge (meeting h j.edge l.edge).1 ∈ Ioo 0 y.parameter))
    {J W V : Set Schoenflies.Plane} (hJ : Schoenflies.IsSeparating J) (hWV : Schoenflies.IsRegionPair J W V)
    (E : OpenPartialHomeomorph Plane Plane)
    (heq : (E : Plane → Plane) = normalCoordinates (outwardArc a c l.vertex l.edge))
    (outgoing : Bool)
    (hs : outwardParameter a l.vertex l.edge (meeting h l.edge j.edge).1 ∈ Ioo 0 x.parameter)
    (ht : outwardParameter a j.vertex j.edge (meeting h j.edge l.edge).1 ∈ Ioo 0 y.parameter)
    (hsE : let s := outwardParameter a l.vertex l.edge (meeting h l.edge j.edge).1
      (s,0) ∈ E.source)
    (hlocal : let s := outwardParameter a l.vertex l.edge (meeting h l.edge j.edge).1
      ∀ᶠ z : Plane in 𝓝 (s,0), euclideanHomeomorph (E z) ∈ J ↔ z.2 = 0)
    (hpositive : let s := outwardParameter a l.vertex l.edge (meeting h l.edge j.edge).1
      ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
        euclideanHomeomorph (normalCoordinates (outwardArc a c l.vertex l.edge) (s,u)) ∈
          if outgoing then W else V) :
    let G := drawingInstance a b (drawingRotations h)
    let t := outwardParameter a j.vertex j.edge (meeting h j.edge l.edge).1
    let value (u : ℝ) : ℤ := if euclideanHomeomorph (outwardArc a c j.vertex j.edge u) ∈ V then 1 else 0
    let term := k2term (tangentialDrawingPattern h hgp) r.val l.vertex.val j.vertex.val l.edge.val
      (if outgoing then epsOut G l.edge.val l.vertex.val else epsIn G l.edge.val l.vertex.val)
      j.edge.val (epsOut G j.edge.val j.vertex.val)
    ∃ η > 0, ∀ u ∈ Ioo (t-η) t, ∀ v ∈ Ioo t (t+η), term = value u - value v := by
  let s := outwardParameter a l.vertex l.edge (meeting h l.edge j.edge).1
  let t := outwardParameter a j.vertex j.edge (meeting h j.edge l.edge).1
  let f := outwardArc a c l.vertex l.edge
  let g := outwardArc a c j.vertex j.edge
  have heq' : f s = g t := by
    dsimp only [s,t,f,g]
    rw [outwardArc_at_meeting h,outwardArc_at_meeting h,meeting_swap h hij]
    exact (meeting_spec h hij).2.2
  have hreg : deriv f s ≠ 0 := outwardArc_regular h _ _ ⟨hs.1.le,hs.2.le.trans x.parameter_mem.2.le⟩
  have hvreg : deriv g t ≠ 0 := outwardArc_regular h _ _ ⟨ht.1.le,ht.2.le.trans y.parameter_mem.2.le⟩
  have hdet : crossingDet (deriv f s) (deriv g t) ≠ 0 := by
    apply det_ne_zero_of_transverse hvreg
    intro d he
    have hL : (if a l.edge = l.vertex then 1 else -1 : ℝ) ≠ 0 := by split <;> norm_num
    have hL' : ∀ v : Plane, (if a l.edge = l.vertex then 1 else -1 : ℝ)⁻¹ •
        ((if a l.edge = l.vertex then 1 else -1 : ℝ) • v) = v := by
      intro v
      rw [smul_smul,inv_mul_cancel₀ hL,one_smul]
    have he' := congrArg (fun v : Plane => (if a l.edge = l.vertex then 1 else -1 : ℝ)⁻¹ • v) he
    change _ • deriv (outwardArc a c l.vertex l.edge) s =
      _ • (d • deriv (outwardArc a c j.vertex j.edge) t) at he'
    rw [outwardArc_deriv_at,outwardArc_deriv_at,hL',smul_smul,smul_smul] at he'
    dsimp only [s,t] at he'
    rw [outwardParameter_involutive,outwardParameter_involutive,meeting_swap h hij] at he'
    obtain ⟨hp,hq,hmeet⟩ := meeting_spec h hij
    exact (h.2.2.2.2 _ _ hij).2 _ hp _ hq hmeet _ he'
  have hnorm : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), euclideanHomeomorph (E (s,u)) ∈
      if outgoing then W else V := by
    rw [heq]
    exact hpositive
  obtain ⟨η,hη,hjump⟩ := named_region_indicator_jump f g (outwardArc_contDiff_two h _ _)
    hreg (outwardArc_contDiff h _ _).contDiffAt heq'.symm E hsE heq hdet hJ hWV hlocal outgoing hnorm
  have hterm := x.k2term_eq h hgp y outgoing true hl hj
  dsimp only at hterm
  rw [ite_eq_left (show l.edge ≠ j.edge ∧ independent a b l.edge j.edge ∧
    s ∈ Ioo 0 x.parameter ∧ t ∈ Ioo 0 y.parameter from ⟨hij,hi,hs,ht⟩)] at hterm
  refine ⟨η,hη,fun u hu v hv => ?_⟩
  have hcount := (hjump u hu v hv).symm
  refine hterm.trans (Eq.trans ?_ hcount)
  cases outgoing
  · change (if 0 < crossingDet (-deriv f s) (deriv g t) then (1 : ℤ) else -1) =
      -1 * (if 0 < crossingDet (deriv f s) (deriv g t) then 1 else -1)
    have hneg : crossingDet (-deriv f s) (deriv g t) =
        -crossingDet (deriv f s) (deriv g t) := by simp [crossingDet]; ring
    rw [hneg]
    rcases lt_or_gt_of_ne hdet with hn | hp
    · simp [hn,hn.not_gt]
    · simp [hp,hp.not_gt]
  · change (if 0 < crossingDet (deriv f s) (deriv g t) then (1 : ℤ) else -1) =
      1 * (if 0 < crossingDet (deriv f s) (deriv g t) then 1 else -1)
    rw [one_mul]

#print axioms exterior_leg_crossing_jump

end ThrackleGeometry
