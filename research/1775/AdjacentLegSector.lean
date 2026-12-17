import OutgoingArcSector
import ExteriorLegMeet

open Set SmoothCrossings
open scoped Topology

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

/-- At the common vertex of the crosscut, every third leg in the
counterclockwise sector enters the positive normal region of the first leg. -/
theorem third_leg_enters_ccw_region
    (h : drawing30 p a b c) {r : Fin m} {l k j : DrawingLeg a b r} {w δ : ℝ}
    {e : OpenPartialHomeomorph Plane Plane}
    (x : CutLegExit l c w δ e) (y : CutLegExit k c w δ e)
    (hQ : cutRectangleWithCaps w δ ⊆ e.source)
    (hlk : l.edge ≠ k.edge) (hlj : l.edge ≠ j.edge) (hjk : j.edge ≠ k.edge)
    (hvk : l.vertex = k.vertex) (hvj : l.vertex = j.vertex)
    (hccw : ccwSeparation (outgoingAngle a c l.vertex l.edge) (outgoingAngle a c l.vertex j.edge) <
      ccwSeparation (outgoingAngle a c l.vertex l.edge) (outgoingAngle a c l.vertex k.edge))
    (A : Set Schoenflies.Plane) (hA : IsClosed A)
    (hAC : A ⊆ frontier (euclideanHomeomorph '' (e '' cutRectangleWithCaps w δ))) :
    let f (q : DrawingLeg a b r) := outwardArc a c q.vertex q.edge
    let J := A ∪ ((euclideanHomeomorph ∘ f l) '' Icc 0 x.parameter ∪
      (euclideanHomeomorph ∘ f k) '' Icc 0 y.parameter)
    ∀ {V : Set Schoenflies.Plane}, Schoenflies.IsSeparating J →
      Schoenflies.IsRegionOf J V →
      (∀ s ∈ Ioo 0 x.parameter, ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
        euclideanHomeomorph (normalCoordinates (f l) (s,u)) ∈ V) →
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), euclideanHomeomorph (f j t) ∈ V := by
  let f (q : DrawingLeg a b r) := outwardArc a c q.vertex q.edge
  let J := A ∪ ((euclideanHomeomorph ∘ f l) '' Icc 0 x.parameter ∪
    (euclideanHomeomorph ∘ f k) '' Icc 0 y.parameter)
  change ∀ {V : Set Schoenflies.Plane}, Schoenflies.IsSeparating J →
    Schoenflies.IsRegionOf J V → _
  intro V hJ hV hnormal
  let B := euclideanHomeomorph ⁻¹' A
  have hB : IsClosed B := hA.preimage euclideanHomeomorph.continuous
  have hK : IsClosed (euclideanHomeomorph '' (e '' cutRectangleWithCaps w δ)) :=
    (((isCompact_Icc.prod isCompact_Icc : IsCompact (cutRectangleWithCaps w δ)).image_of_continuousOn
      (e.continuousOn.mono hQ)).image euclideanHomeomorph.continuous).isClosed
  have hB₀ : f l 0 ∉ B := by
    intro hz
    have hp := hK.closure_eq ▸ frontier_subset_closure (hAC hz)
    exact x.parameter_mem.1.ne' ((x.closedCut _ ⟨le_rfl,x.parameter_mem.1.le⟩).mp
      (euclideanHomeomorph.injective.mem_set_image.mp hp)).symm
  have hEq : J = euclideanHomeomorph '' (f l '' Icc 0 x.parameter ∪ f k '' Icc 0 y.parameter ∪ B) := by
    dsimp only [J,B]
    rw [image_union, image_union, image_preimage_eq _ euclideanHomeomorph.surjective,
      image_image,image_image,union_comm]
    rfl
  have hzero (q : DrawingLeg a b r) : f q 0 = p q.vertex := outwardArc_zero h q.incidence
  have hfg : f l 0 = f k 0 := (hzero l).trans ((congrArg p hvk).trans (hzero k).symm)
  have hjf : f j 0 = f l 0 := (hzero j).trans ((congrArg p hvj.symm).trans (hzero l).symm)
  have hD (q : DrawingLeg a b r) : ContDiff ℝ 1 (f q) := outwardArc_contDiff h q.vertex q.edge
  have hder (q : DrawingLeg a b r) (hv : l.vertex = q.vertex) :
      deriv (f q) 0 = outgoingTangent a c l.vertex q.edge := by
    exact (outwardArc_deriv_zero q.vertex q.edge).trans
      (congrArg (fun v => outgoingTangent a c v q.edge) hv.symm)
  have hreg (q : DrawingLeg a b r) : deriv (f q) 0 ≠ 0 := by
    rw [outwardArc_deriv_zero]
    exact outgoingTangent_nonzero h q.vertex q.edge
  have hk : incident a b l.vertex k.edge := hvk.symm ▸ k.incidence
  have hj : incident a b l.vertex j.edge := hvj.symm ▸ j.incidence
  have htrans : ∀ d : ℝ, deriv (f l) 0 ≠ d • deriv (f k) 0 := by
    rw [hder l rfl,hder k hvk]
    exact outgoingTangent_transverse h l.incidence hk hlk
  have hdet₁ : crossingDet (deriv (f l) 0) (deriv (f j) 0) ≠ 0 := by
    rw [hder l rfl,hder j hvj]
    exact det_ne_zero_of_transverse (outgoingTangent_nonzero h l.vertex j.edge)
      (outgoingTangent_transverse h l.incidence hj hlj)
  have hdet₂ : crossingDet (deriv (f j) 0) (deriv (f k) 0) ≠ 0 := by
    rw [hder j hvj,hder k hvk]
    exact det_ne_zero_of_transverse (outgoingTangent_nonzero h l.vertex k.edge)
      (outgoingTangent_transverse h hj hk hjk)
  obtain ⟨R,L,hRL,hR,hLeg⟩ := outgoing_arc_jordan_sector (f l) (f k) (f j) x.parameter y.parameter
    x.parameter_mem.1 y.parameter_mem.1 (hD l) (hD k) (hD j) (x.arc_injOn h) (y.arc_injOn h)
    hfg hjf (hreg l) (hreg k) (hreg j) htrans hdet₁ hdet₂ B hB hB₀ J hJ hEq
  have hnear : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 x.parameter :=
    Ioo_mem_nhdsGT x.parameter_mem.1
  obtain ⟨s,hs,hsR⟩ := (hnear.and hR).exists
  obtain ⟨t,htR,htV⟩ := (hsR.and (hnormal s hs)).exists
  have hVR : R = V := by
    rcases hRL.left with (rfl | rfl) <;> rcases hV with (rfl | rfl)
    · rfl
    · exact (disjoint_left.mp Schoenflies.disjoint_inside_outside htR htV).elim
    · exact (disjoint_left.mp Schoenflies.disjoint_inside_outside htV htR).elim
    · rfl
  have hcmp : ccwSeparation (planeToComplex (deriv (f l) 0)).arg (planeToComplex (deriv (f j) 0)).arg <
      ccwSeparation (planeToComplex (deriv (f l) 0)).arg (planeToComplex (deriv (f k) 0)).arg := by
    rw [hder l rfl,hder j hvj,hder k hvk]
    exact hccw
  simpa only [ite_eq_left hcmp,hVR] using hLeg

#print axioms third_leg_enters_ccw_region

end ThrackleGeometry
