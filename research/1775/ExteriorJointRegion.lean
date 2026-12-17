import TwoRayJointSides
import ExteriorLegNormalChart
import NormalSideTransport

open Set SmoothCrossings
open scoped Topology

namespace ThrackleGeometry

/-- The region on the positive normal side of the first outgoing leg is on
the negative normal side of the second when both meet at the vertex. -/
theorem second_leg_opposite_normal_region
    {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}
    (h : drawing30 p a b c) {r : Fin m} {l k : DrawingLeg a b r} {w δ : ℝ}
    {e : OpenPartialHomeomorph Plane Plane} (x : CutLegExit l c w δ e) (y : CutLegExit k c w δ e)
    (hQ : cutRectangleWithCaps w δ ⊆ e.source) (hlk : l.edge ≠ k.edge) (hvk : l.vertex = k.vertex)
    (A : Set Schoenflies.Plane) (hA : IsClosed A)
    (hAC : A ⊆ frontier (euclideanHomeomorph '' (e '' cutRectangleWithCaps w δ)))
    (W V : Set Schoenflies.Plane) :
    let f := outwardArc a c l.vertex l.edge
    let g := outwardArc a c k.vertex k.edge
    let J := A ∪ ((euclideanHomeomorph ∘ f) '' Icc 0 x.parameter ∪
      (euclideanHomeomorph ∘ g) '' Icc 0 y.parameter)
    Schoenflies.IsSeparating J → Schoenflies.IsRegionPair J W V →
    (∀ s ∈ Ioo 0 x.parameter, ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
      euclideanHomeomorph (normalCoordinates f (s,u)) ∈ V) →
    ∀ s ∈ Ioo 0 y.parameter,
      (∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), euclideanHomeomorph (normalCoordinates g (s,-u)) ∈ V) ∧
      (∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), euclideanHomeomorph (normalCoordinates g (s,u)) ∈ W) := by
  let f := outwardArc a c l.vertex l.edge
  let g := outwardArc a c k.vertex k.edge
  let J := A ∪ ((euclideanHomeomorph ∘ f) '' Icc 0 x.parameter ∪
    (euclideanHomeomorph ∘ g) '' Icc 0 y.parameter)
  change Schoenflies.IsSeparating J → Schoenflies.IsRegionPair J W V → _
  intro hJ hWV hnormal
  let K := euclideanHomeomorph ⁻¹' A
  have hK : IsClosed K := hA.preimage euclideanHomeomorph.continuous
  have hCut : IsClosed (euclideanHomeomorph '' (e '' cutRectangleWithCaps w δ)) :=
    (((isCompact_Icc.prod isCompact_Icc : IsCompact (cutRectangleWithCaps w δ)).image_of_continuousOn
      (e.continuousOn.mono hQ)).image euclideanHomeomorph.continuous).isClosed
  have hK₀ : f 0 ∉ K := by
    intro hz
    have hp := hCut.closure_eq ▸ frontier_subset_closure (hAC hz)
    exact x.parameter_mem.1.ne' ((x.closedCut _ ⟨le_rfl,x.parameter_mem.1.le⟩).mp
      (euclideanHomeomorph.injective.mem_set_image.mp hp)).symm
  have hEq : J = euclideanHomeomorph '' (f '' Icc 0 x.parameter ∪ g '' Icc 0 y.parameter ∪ K) := by
    dsimp only [J,K]
    rw [image_union,image_union,image_preimage_eq _ euclideanHomeomorph.surjective,
      image_image,image_image,union_comm]
    rfl
  have hfg : f 0 = g 0 :=
    (outwardArc_zero h l.incidence).trans ((congrArg p hvk).trans (outwardArc_zero h k.incidence).symm)
  have hd : crossingDet (deriv f 0) (deriv g 0) ≠ 0 := by
    change crossingDet (deriv (outwardArc a c l.vertex l.edge) 0)
      (deriv (outwardArc a c k.vertex k.edge) 0) ≠ 0
    rw [outwardArc_deriv_zero,outwardArc_deriv_zero,← hvk]
    exact det_ne_zero_of_transverse (outgoingTangent_nonzero h l.vertex k.edge)
      (outgoingTangent_transverse h l.incidence (hvk.symm ▸ k.incidence) hlk)
  obtain ⟨R,L,hRL,hR,hL⟩ := two_ray_joint_normal_regions f g x.parameter y.parameter
    x.parameter_mem.1 y.parameter_mem.1 (outwardArc_contDiff h _ _) (outwardArc_contDiff h _ _)
    (x.arc_injOn h) (y.arc_injOn h) hfg hd K hK hK₀ hJ hEq
  have hnear : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 x.parameter :=
    Ioo_mem_nhdsGT x.parameter_mem.1
  obtain ⟨s,hs,hsR⟩ := (hnear.and hR).exists
  obtain ⟨_,htR,htV⟩ := (hsR.and (hnormal s hs)).exists
  have hLW : L = W := by
    rcases hRL with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases hWV with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (disjoint_left.mp Schoenflies.disjoint_inside_outside htR htV).elim
    · rfl
    · rfl
    · exact (disjoint_left.mp Schoenflies.disjoint_inside_outside htV htR).elim
  have hnear' : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 y.parameter :=
    Ioo_mem_nhdsGT y.parameter_mem.1
  obtain ⟨q,hq,hqL⟩ := (hnear'.and hL).exists
  obtain ⟨E,hE,hsE,hloc⟩ := first_leg_normal_chart h y x hQ hlk.symm hvk.symm A hA hAC
  have hloc' : ∀ s ∈ Ioo 0 y.parameter, ∀ᶠ z : Plane in 𝓝 (s,0),
      euclideanHomeomorph (E z) ∈ J ↔ z.2 = 0 := by
    intro t ht
    change ∀ᶠ z : Plane in 𝓝 (t,0), euclideanHomeomorph (E z) ∈
      A ∪ ((euclideanHomeomorph ∘ f) '' Icc 0 x.parameter ∪
        (euclideanHomeomorph ∘ g) '' Icc 0 y.parameter) ↔ z.2 = 0
    rw [union_comm ((euclideanHomeomorph ∘ f) '' Icc 0 x.parameter)]
    exact hloc t ht
  have hqw : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), euclideanHomeomorph (E (q,u)) ∈ W := by
    rw [hE]
    exact hLW ▸ hqL
  have hprop := normal_chart_transport_sides E J V W hJ hWV.symm
    (Ioo 0 y.parameter) isPreconnected_Ioo hsE hloc' hq (Or.inr hqw)
  rw [← hE]
  exact hprop

#print axioms second_leg_opposite_normal_region

end ThrackleGeometry
