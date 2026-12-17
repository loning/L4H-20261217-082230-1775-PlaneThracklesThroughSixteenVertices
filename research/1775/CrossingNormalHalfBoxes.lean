import NormalSideConstant
import NormalCrossingSign

open Set SmoothCrossings Metric
open scoped Topology

namespace ThrackleGeometry

private theorem point_normal_coordinate {g : ℝ → Plane}
    (e : OpenPartialHomeomorph Plane Plane) (heq : (e : Plane → Plane) = normalCoordinates g)
    {s : ℝ} (hs : (s,0) ∈ e.source) :
    e.symm (g s) = (s,0) ∧ g s ∈ e.target := by
  have h : e (s,0) = g s := by rw [heq]; simp [normalCoordinates]
  exact ⟨h ▸ e.left_inv hs,h ▸ e.map_source hs⟩

/-- In the chart of the first arc, a transverse second arc visits the
negative and positive normal half-boxes in the order of its determinant. -/
theorem crossing_normal_half_boxes (g f : ℝ → Plane)
    (hg : ContDiff ℝ 2 g) {s t : ℝ} (hreg : deriv g s ≠ 0)
    (hf : ContDiffAt ℝ 1 f t) (hgf : f t = g s)
    (e : OpenPartialHomeomorph Plane Plane) (he : (s,0) ∈ e.source)
    (heq : (e : Plane → Plane) = normalCoordinates g)
    (hne : crossingDet (deriv g s) (deriv f t) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, let lower := Ioo (s-ε) (s+ε) ×ˢ Ioo (-ε) 0
      let upper := Ioo (s-ε) (s+ε) ×ˢ Ioo 0 ε
      let E := euclideanHomeomorph ∘ (e : Plane → Plane)
      let F := euclideanHomeomorph ∘ f
      if 0 < crossingDet (deriv g s) (deriv f t) then
        F '' Ioo (t-η) t ⊆ E '' lower ∧ F '' Ioo t (t+η) ⊆ E '' upper
      else F '' Ioo (t-η) t ⊆ E '' upper ∧ F '' Ioo t (t+η) ⊆ E '' lower := by
  let N := fun u => e.symm (f u)
  let D := crossingDet (deriv g s) (deriv f t)
  let denominator := (deriv g s).1 ^ 2 + (deriv g s).2 ^ 2
  obtain ⟨hN,hT⟩ := point_normal_coordinate e heq he
  rw [← hgf] at hN hT
  have hden : 0 < denominator := by
    by_contra! h
    have h₁ : (deriv g s).1 = 0 := by nlinarith [sq_nonneg (deriv g s).1,sq_nonneg (deriv g s).2]
    have h₂ : (deriv g s).2 = 0 := by nlinarith [sq_nonneg (deriv g s).1,sq_nonneg (deriv g s).2]
    exact hreg (Prod.ext h₁ h₂)
  have hD : HasDerivAt (fun u => (N u).2) (D / denominator) t :=
    normalCoordinate_crossing_derivative g f hg s t hreg hf hgf e he heq
  have hzero : (N t).2 = 0 := congrArg Prod.snd hN
  have hc : ContinuousAt N t := (e.symm.continuousAt hT).comp hf.continuousAt
  have hbox : ∀ᶠ u in 𝓝 t,
      N u ∈ Ioo (s-ε) (s+ε) ×ˢ Ioo (-ε) ε ∧ f u ∈ e.target := by
    have hb : (s,0) ∈ Ioo (s-ε) (s+ε) ×ˢ Ioo (-ε) ε :=
      ⟨⟨by dsimp; linarith,by dsimp; linarith⟩,⟨by dsimp; linarith,by dsimp; linarith⟩⟩
    change N t = (s,0) at hN
    have hl : ∀ᶠ u in 𝓝 t, N u ∈ Ioo (s-ε) (s+ε) ×ˢ Ioo (-ε) ε :=
      hc ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (hN.symm ▸ hb))
    exact hl.and (hf.continuousAt (e.open_target.mem_nhds hT))
  by_cases hd : 0 < D
  · have hs := crossing_sides_of_positive_derivative hD hzero (div_pos hd hden)
    obtain ⟨η,hη,hsmall⟩ := eventually_nhds_iff_ball.mp (hbox.and hs)
    refine ⟨η,hη,?_⟩
    change 0 < D at hd
    rw [ite_eq_left hd]
    constructor
    · rintro _ ⟨u,hu,rfl⟩
      have hb : u ∈ ball t η := by rw [Real.ball_eq_Ioo]; exact ⟨hu.1,by linarith [hu.2]⟩
      obtain ⟨⟨huQ,huT⟩,hneg,_⟩ := hsmall u hb
      exact ⟨N u,⟨huQ.1,huQ.2.1,hneg hu.2⟩,congrArg euclideanHomeomorph (e.right_inv huT)⟩
    · rintro _ ⟨u,hu,rfl⟩
      have hb : u ∈ ball t η := by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hu.1],hu.2⟩
      obtain ⟨⟨huQ,huT⟩,_,hpos⟩ := hsmall u hb
      exact ⟨N u,⟨huQ.1,hpos hu.1,huQ.2.2⟩,congrArg euclideanHomeomorph (e.right_inv huT)⟩
  · have hd' : D < 0 := lt_of_le_of_ne (le_of_not_gt hd) hne
    have hs := crossing_sides_of_positive_derivative hD.neg (by change -(N t).2 = 0; rw [hzero, neg_zero])
      (neg_pos.mpr (div_neg_of_neg_of_pos hd' hden))
    obtain ⟨η,hη,hsmall⟩ := eventually_nhds_iff_ball.mp (hbox.and hs)
    refine ⟨η,hη,?_⟩
    rw [ite_eq_right hd]
    constructor
    · rintro _ ⟨u,hu,rfl⟩
      have hb : u ∈ ball t η := by rw [Real.ball_eq_Ioo]; exact ⟨hu.1,by linarith [hu.2]⟩
      obtain ⟨⟨huQ,huT⟩,hneg,_⟩ := hsmall u hb
      exact ⟨N u,⟨huQ.1,neg_lt_zero.mp (hneg hu.2),huQ.2.2⟩,
        congrArg euclideanHomeomorph (e.right_inv huT)⟩
    · rintro _ ⟨u,hu,rfl⟩
      have hb : u ∈ ball t η := by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hu.1],hu.2⟩
      obtain ⟨⟨huQ,huT⟩,_,hpos⟩ := hsmall u hb
      exact ⟨N u,⟨huQ.1,huQ.2.1,neg_pos.mp (hpos hu.1)⟩,
        congrArg euclideanHomeomorph (e.right_inv huT)⟩

#print axioms crossing_normal_half_boxes

end ThrackleGeometry
