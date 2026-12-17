import NormalChartOrientation
import ExteriorLegArc

open Set SmoothCrossings ContinuousLinearMap
open scoped Topology

namespace ThrackleGeometry

/-- At the first exit the forward boundary tangent lies to the right
of the outgoing crosscut, and the continuation of the leg beyond the
exit enters the cut interior. -/
theorem CutLegExit.clockwise_tangent
    {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}
    (h : drawing30 p a b c) {r : Fin m} {l : DrawingLeg a b r} {w δ : ℝ}
    {e : OpenPartialHomeomorph Plane Plane}
    (x : CutLegExit l c w δ e) (hδ : 0 < δ)
    (hQ : cutRectangleWithCaps w δ ⊆ e.source)
    (he : (e : Plane → Plane) = normalCoordinates (c r))
    (hJ : 0 < crossingDet (fderiv ℝ e x.point (1,0)) (fderiv ℝ e x.point (0,1))) :
    let σ : ℝ := if 0 < x.point.2 then 1 else -1
    crossingDet (-deriv (outwardArc a c l.vertex l.edge) x.parameter)
      (fderiv ℝ e x.point (σ,0)) < 0 ∧
    ∀ᶠ t : ℝ in 𝓝[>] x.parameter,
      outwardArc a c l.vertex l.edge t ∈ e '' cutRectangleInteriorWithCaps w δ := by
  let f := outwardArc a c l.vertex l.edge
  let u := x.parameter
  let z := x.point
  let L := fderiv ℝ e z
  let F := e.symm ∘ f
  have hz : z ∈ cutRectangleWithCaps w δ := ⟨Ioo_subset_Icc_self x.horizontal, by
    change -δ ≤ z.2 ∧ z.2 ≤ δ
    rcases x.vertical with hu | hl
    · change z.2 = δ at hu
      constructor <;> linarith
    · change z.2 = -δ at hl
      constructor <;> linarith⟩
  have hzu : f u = e z := (x.exit_maps hQ).symm
  have hD : ContDiff ℝ 2 (c r) := (h.2.2.2.1 r).2.2.1.of_le (by simp)
  have hF : ContDiffAt ℝ 1 F u := by
    have hi := normal_chart_contDiffAt_symm_of_jacobian hD e he (hQ hz) hJ.ne'
    rw [← hzu] at hi
    exact hi.comp u (outwardArc_contDiff h l.vertex l.edge).contDiffAt
  have hFy : HasDerivAt (fun t => (F t).2) (deriv F u).2 u :=
    (snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u
      (hF.differentiableAt (by decide)).hasDerivAt
  have hne : (deriv F u).2 ≠ 0 := hFy.deriv ▸ x.transverse
  have hE : DifferentiableAt ℝ e z := by
    rw [he]
    exact (normalCoordinates_contDiff_one (c r) hD).differentiable (by decide) z
  have hloc : ∀ᶠ t in 𝓝 u, f t ∈ e.target :=
    (outwardArc_contDiff h l.vertex l.edge).continuous.continuousAt
      (e.open_target.mem_nhds (show f u ∈ e.target by rw [hzu]; exact e.map_source (hQ hz)))
  have hchain : L (deriv F u) = deriv f u := by
    have hder := hE.hasFDerivAt.comp_hasDerivAt u
      (hF.differentiableAt (by decide)).hasDerivAt
    have hEq : (e ∘ F) =ᶠ[𝓝 u] f :=
      hloc.mono fun _ ht => e.right_inv ht
    exact (hder.congr_of_eventuallyEq hEq.symm).deriv.symm
  have hxClose : ∀ᶠ t in 𝓝 u, (F t).1 ∈ Ioo (-w) (1+w) :=
    hF.continuousAt.fst (Ioo_mem_nhds x.horizontal.1 x.horizontal.2)
  have ht : ∀ᶠ t : ℝ in 𝓝[<] u, t ∈ Ioo 0 u := Ioo_mem_nhdsLT x.parameter_mem.1
  have hout : ∀ᶠ t : ℝ in 𝓝[<] u, F t ∉ cutRectangleWithCaps w δ := by
    filter_upwards [hloc.filter_mono nhdsWithin_le_nhds,ht] with t htT ht hFmem
    exact ht.2.ne ((x.closedCut _ (Ioo_subset_Icc_self ht)).mp
      ⟨F t,hFmem,e.right_inv htT⟩)
  have hsideTop (hy : z.2 = δ) : 0 < -(deriv F u).2 := by
    by_contra! hp
    have hp' : 0 < (deriv F u).2 := lt_of_le_of_ne (by linarith) (Ne.symm hne)
    have hd := hFy.sub_const δ
    have hneg := crossing_sides_of_positive_derivative hd (by change z.2 - δ = 0; rw [hy,sub_self]) hp'
    have hlower : ∀ᶠ t in 𝓝 u, -δ < (F t).2 :=
      hF.continuousAt.snd (Ioi_mem_nhds (show -δ < z.2 by linarith))
    have hbad : ∀ᶠ t : ℝ in 𝓝[<] u, False := by
      filter_upwards [hout,ht,hneg.filter_mono nhdsWithin_le_nhds,
        hxClose.filter_mono nhdsWithin_le_nhds,hlower.filter_mono nhdsWithin_le_nhds]
        with t ho htt hn hx hl
      exact ho ⟨Ioo_subset_Icc_self hx,hl.le,by linarith [hn.1 htt.2]⟩
    exact hbad.exists.choose_spec
  have hsideBottom (hy : z.2 = -δ) : -(deriv F u).2 < 0 := by
    by_contra! hp
    have hp' : 0 < -(deriv F u).2 := lt_of_le_of_ne hp (neg_ne_zero.mpr hne).symm
    have hd := hFy.neg.sub_const δ
    have hneg := crossing_sides_of_positive_derivative hd (by change -z.2 - δ = 0; linarith) hp'
    have hupper : ∀ᶠ t in 𝓝 u, (F t).2 < δ :=
      hF.continuousAt.snd (Iio_mem_nhds (show z.2 < δ by linarith))
    have hbad : ∀ᶠ t : ℝ in 𝓝[<] u, False := by
      filter_upwards [hout,ht,hneg.filter_mono nhdsWithin_le_nhds,
        hxClose.filter_mono nhdsWithin_le_nhds,hupper.filter_mono nhdsWithin_le_nhds]
        with t ho htt hn hx hu
      have hlow := hn.1 htt.2
      change -(F t).2 - δ < 0 at hlow
      exact ho ⟨Ioo_subset_Icc_self hx,by linarith,hu.le⟩
    exact hbad.exists.choose_spec
  constructor
  · change crossingDet (-deriv f u) (L (if 0 < z.2 then 1 else -1,0)) < 0
    rw [← hchain,← map_neg,crossingDet_map_plane]
    rcases x.vertical with htop | hbot
    · change z.2 = δ at htop
      rw [ite_eq_left (htop.symm ▸ hδ)]
      apply mul_neg_of_neg_of_pos _ hJ
      simpa [crossingDet] using (show 0 < -(deriv F u).2 from hsideTop htop)
    · change z.2 = -δ at hbot
      rw [ite_eq_right (hbot.symm ▸ (neg_nonpos.mpr hδ.le).not_gt)]
      apply mul_neg_of_neg_of_pos _ hJ
      simpa [crossingDet] using hsideBottom hbot
  · rcases x.vertical with htop | hbot
    · change z.2 = δ at htop
      have hneg := crossing_sides_of_positive_derivative (hFy.neg.add_const δ)
        (by change -z.2 + δ = 0; linarith) (hsideTop htop)
      have hlower : ∀ᶠ t in 𝓝 u, -δ < (F t).2 :=
        hF.continuousAt.snd (Ioi_mem_nhds (show -δ < z.2 by linarith))
      filter_upwards [hneg.filter_mono nhdsWithin_le_nhds,hlower.filter_mono nhdsWithin_le_nhds,
        hxClose.filter_mono nhdsWithin_le_nhds,hloc.filter_mono nhdsWithin_le_nhds,
        (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] u, u < t)] with t hn hl hx hT ht
      have hh := hn.2 ht
      change 0 < -(F t).2 + δ at hh
      exact ⟨F t,⟨hx,hl,by linarith⟩,e.right_inv hT⟩
    · change z.2 = -δ at hbot
      have hneg := crossing_sides_of_positive_derivative (hFy.add_const δ)
        (by change z.2 + δ = 0; linarith) (by linarith [hsideBottom hbot])
      have hupper : ∀ᶠ t in 𝓝 u, (F t).2 < δ :=
        hF.continuousAt.snd (Iio_mem_nhds (show z.2 < δ by linarith))
      filter_upwards [hneg.filter_mono nhdsWithin_le_nhds,hupper.filter_mono nhdsWithin_le_nhds,
        hxClose.filter_mono nhdsWithin_le_nhds,hloc.filter_mono nhdsWithin_le_nhds,
        (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] u, u < t)] with t hn hu hx hT ht
      have hh := hn.2 ht
      change 0 < (F t).2 + δ at hh
      exact ⟨F t,⟨hx,by linarith,hu⟩,e.right_inv hT⟩

#print axioms CutLegExit.clockwise_tangent

end ThrackleGeometry
