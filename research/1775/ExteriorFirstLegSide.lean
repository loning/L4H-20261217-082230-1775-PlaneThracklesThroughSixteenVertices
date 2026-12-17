import TwoRayExitRegion
import CutExitOrientation
import CutRectangleFrontier

open Set SmoothCrossings ContinuousLinearMap Metric
open scoped Topology

namespace ThrackleGeometry

/-- The side toward the cut interior anchors the region on the
negative normal side of the first exterior leg, measured from its
attached vertex. -/
theorem first_leg_region_at_exit
    {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}
    (h : drawing30 p a b c) {r : Fin m} {l k : DrawingLeg a b r} {w δ : ℝ}
    {e : OpenPartialHomeomorph Plane Plane}
    (x : CutLegExit l c w δ e) (y : CutLegExit k c w δ e) (hδ : 0 < δ)
    (hQ : cutRectangleWithCaps w δ ⊆ e.source)
    (he : (e : Plane → Plane) = normalCoordinates (c r))
    (hJpos : 0 < crossingDet (fderiv ℝ e x.point (1,0)) (fderiv ℝ e x.point (0,1)))
    (hne : euclideanHomeomorph (e x.point) ≠ euclideanHomeomorph (e y.point))
    {A W V : Set Schoenflies.Plane}
    (hA : Schoenflies.IsArcBetween A (euclideanHomeomorph (e x.point)) (euclideanHomeomorph (e y.point)))
    (hforward : let z := x.point
      let σ : ℝ := if 0 < z.2 then 1 else -1
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        euclideanHomeomorph (e (z.1 + t*σ,z.2)) ∈ A)
    (hW : euclideanHomeomorph '' (e '' cutRectangleInteriorWithCaps w δ) ⊆ W)
    (J : Set Schoenflies.Plane)
    (hJ : Schoenflies.IsSeparating J) (hWV : Schoenflies.IsRegionPair J W V)
    (hJeq : J = A ∪ ((euclideanHomeomorph ∘ outwardArc a c l.vertex l.edge) '' Icc 0 x.parameter ∪
      (euclideanHomeomorph ∘ outwardArc a c k.vertex k.edge) '' Icc 0 y.parameter)) :
    ∀ᶠ s : ℝ in 𝓝[<] x.parameter, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      euclideanHomeomorph (normalCoordinates (outwardArc a c l.vertex l.edge) (s,-t)) ∈ W := by
  let z := x.point
  let σ : ℝ := if 0 < z.2 then 1 else -1
  let f₁ := outwardArc a c l.vertex l.edge
  let f₂ := outwardArc a c k.vertex k.edge
  let f (t : ℝ) := f₁ (x.parameter-t)
  let B (t : ℝ) : Plane := (z.1+t*σ,z.2)
  let g := e ∘ B
  let K := f₂ '' Icc 0 y.parameter
  have hC : ContDiff ℝ 1 e := by
    rw [he]
    exact normalCoordinates_contDiff_one _ ((h.2.2.2.1 r).2.2.1.of_le (by simp))
  have hF₁ := outwardArc_contDiff h l.vertex l.edge
  have hf : ContDiff ℝ 1 f := hF₁.comp (contDiff_const.sub contDiff_id)
  have hB : ContDiff ℝ 1 B := (contDiff_const.add (contDiff_id.mul contDiff_const)).prodMk contDiff_const
  have hg : ContDiff ℝ 1 g := hC.comp hB
  have hB₀ : B 0 = z := by ext <;> simp [B]
  have hf₀ : f 0 = e z := by simpa [f] using (x.exit_maps hQ).symm
  have hfg : f 0 = g 0 := hf₀.trans (congrArg e hB₀).symm
  have hσ : σ ≠ 0 := by dsimp [σ]; split <;> norm_num
  have hB' : HasDerivAt B (σ,0) 0 := by
    have h₁ : HasDerivAt (fun t : ℝ => z.1+t*σ) σ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const σ).const_add z.1
    exact h₁.prodMk (hasDerivAt_const (0 : ℝ) z.2)
  have hg' : deriv g 0 = fderiv ℝ e z (σ,0) := by
    have hD₀ : DifferentiableAt ℝ e (B 0) := hC.differentiable (by decide) _
    simpa only [hB₀] using (hD₀.hasFDerivAt.comp_hasDerivAt 0 hB').deriv
  have hneg := x.clockwise_tangent h hδ hQ he hJpos
  change crossingDet (-deriv f₁ x.parameter) (fderiv ℝ e z (σ,0)) < 0 ∧
    (∀ᶠ t : ℝ in 𝓝[>] x.parameter, f₁ t ∈ e '' cutRectangleInteriorWithCaps w δ) at hneg
  have hd : crossingDet (deriv f 0) (deriv g 0) < 0 := by
    rw [hg',show deriv f 0 = -deriv f₁ x.parameter by simp [f,deriv_comp_const_sub]]
    exact hneg.1
  have hforward' : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), euclideanHomeomorph (g t) ∈ A := hforward
  have hzQ : z ∈ cutRectangleWithCaps w δ := ⟨Ioo_subset_Icc_self x.horizontal, by
    change -δ ≤ z.2 ∧ z.2 ≤ δ
    rcases x.vertical with hu | hl
    · change z.2 = δ at hu
      constructor <;> linarith
    · change z.2 = -δ at hl
      constructor <;> linarith⟩
  have hsource : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), B t ∈ e.source :=
    hB.continuous.continuousAt (by rw [hB₀]; exact e.open_source.mem_nhds (hQ hzQ))
  obtain ⟨v,hv,hs⟩ := eventually_nhds_iff_ball.mp
    (eventually_nhdsWithin_iff.mp
      (hforward'.and (hsource.filter_mono nhdsWithin_le_nhds)))
  let d := v/2
  have hd₀ : 0 < d := by dsimp [d]; linarith
  have hb (t : ℝ) (ht : t ∈ Icc 0 d) : t ∈ ball (0 : ℝ) v := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt (by dsimp [d]; linarith)
  have hBS (t : ℝ) (ht : t ∈ Icc 0 d) : B t ∈ e.source := by
    rcases ht.1.lt_or_eq with hlt | he'
    · exact (hs t (hb t ht) hlt).2
    · rw [← he',hB₀]
      exact hQ hzQ
  have hgI : InjOn g (Icc 0 d) := by
    intro s hs t ht hst
    have hh := congrArg Prod.fst (e.injOn (hBS s hs) (hBS t ht) hst)
    change z.1+s*σ = z.1+t*σ at hh
    exact mul_right_cancel₀ hσ (add_left_cancel hh)
  let G := (euclideanHomeomorph ∘ g) '' Icc 0 d
  have hAG : G ⊆ A := by
    rintro _ ⟨t,ht,rfl⟩
    rcases ht.1.lt_or_eq with hlt | he'
    · exact (hs t (hb t ht) hlt).1
    · rw [← he',Function.comp_apply,← hfg,hf₀]
      exact hA.left_mem
  have hAc : ∀ᶠ q in 𝓝 (euclideanHomeomorph (f 0)), q ∈ A ↔ q ∈ G := by
    rw [hf₀]
    apply hA.eventually_mem_initial_piece
    · exact isPreconnected_Icc.image _ (euclideanHomeomorph.continuous.comp hg.continuous).continuousOn
    · exact hAG
    · rw [← hf₀,hfg]
      exact mem_image_of_mem _ ⟨le_rfl,hd₀.le⟩
    · refine ⟨euclideanHomeomorph (g d),mem_image_of_mem _ ⟨hd₀.le,le_rfl⟩,?_⟩
      intro he'
      exact hd₀.ne' (hgI ⟨hd₀.le,le_rfl⟩ ⟨le_rfl,hd₀.le⟩
        (euclideanHomeomorph.injective (he'.trans (congrArg euclideanHomeomorph (hf₀.symm.trans hfg)))))
  have hK : IsClosed K := (isCompact_Icc.image (outwardArc_contDiff h k.vertex k.edge).continuous).isClosed
  have hK₀ : f 0 ∉ K := by
    rintro ⟨u,hu,huEq⟩
    have huCut : f₂ u ∈ e '' cutRectangleWithCaps w δ := by
      rw [huEq,hf₀]
      exact mem_image_of_mem _ hzQ
    have hu' := (y.closedCut _ hu).mp huCut
    rw [hu'] at huEq
    change outwardArc a c k.vertex k.edge y.parameter = f 0 at huEq
    rw [← y.exit_maps hQ,hf₀] at huEq
    exact hne (congrArg euclideanHomeomorph huEq.symm)
  have hFi : InjOn f (Icc 0 x.parameter) := by
    intro s hs t ht he'
    have hrev (u : ℝ) (hu : u ∈ Icc 0 x.parameter) : x.parameter-u ∈ Icc 0 x.parameter :=
      ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩
    have hEq := x.arc_injOn h (hrev s hs) (hrev t ht) he'
    linarith
  have hFimage : f '' Icc 0 x.parameter = f₁ '' Icc 0 x.parameter := by
    ext u
    constructor <;> rintro ⟨t,ht,rfl⟩ <;>
      refine ⟨x.parameter-t,⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩,?_⟩
    · rfl
    · simp [f]
  have hLoc : ∀ᶠ u : Plane in 𝓝 (f 0),
      euclideanHomeomorph u ∈ J ↔ u ∈ f '' Icc 0 x.parameter ∪ g '' Icc 0 d ∪ K := by
    have hh : ∀ᶠ u : Plane in 𝓝 (f 0), euclideanHomeomorph u ∈ A ↔ euclideanHomeomorph u ∈ G :=
      euclideanHomeomorph.continuous.continuousAt hAc
    filter_upwards [hh] with u hu
    rw [hJeq,mem_union,hu]
    have hh (q : Plane → Schoenflies.Plane) (v : ℝ → Plane) (U : Set ℝ)
        (hq : Function.Injective q) :
        q u ∈ (q ∘ v) '' U ↔ u ∈ v '' U := by
      rw [show (q ∘ v) '' U = q '' (v '' U) from (image_image q v U).symm]
      exact hq.mem_set_image
    change (euclideanHomeomorph u ∈ (euclideanHomeomorph ∘ g) '' Icc 0 d ∨ _) ↔ _
    rw [mem_union,hh _ _ _ euclideanHomeomorph.injective,
      hh _ _ _ euclideanHomeomorph.injective,hh _ _ _ euclideanHomeomorph.injective,hFimage]
    change (u ∈ g '' Icc 0 d ∨ u ∈ f₁ '' Icc 0 x.parameter ∨ u ∈ K) ↔
      u ∈ f₁ '' Icc 0 x.parameter ∪ g '' Icc 0 d ∪ K
    simp only [mem_union]
    tauto
  have hsub : Continuous (fun t : ℝ => x.parameter - t) := continuous_const.sub continuous_id
  have hsMap : Filter.Tendsto (fun t : ℝ => x.parameter - t) (𝓝[<] (0 : ℝ))
      (𝓝[>] x.parameter) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc : Filter.Tendsto (fun t : ℝ => x.parameter-t) (𝓝 (0 : ℝ)) (𝓝 (x.parameter-0)) :=
        hsub.continuousAt
      rw [sub_zero] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · exact (show ∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ), t < 0 from self_mem_nhdsWithin).mono
        fun _ ht => by change x.parameter < x.parameter - _; linarith
  have hAnchor : ∀ᶠ t : ℝ in 𝓝[<] (0 : ℝ), euclideanHomeomorph (f t) ∈ W :=
    (hsMap.eventually hneg.2).mono fun _ ht => hW (mem_image_of_mem _ ht)
  have hCorn := clockwise_corner_normal_region f g x.parameter d x.parameter_mem.1 hd₀ hf hg
    hFi hgI hfg hd K hK hK₀ hJ hWV hLoc hAnchor
  have hMap : Filter.Tendsto (fun s : ℝ => x.parameter-s) (𝓝[<] x.parameter) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc : Filter.Tendsto (fun s : ℝ => x.parameter-s) (𝓝 x.parameter) (𝓝 (x.parameter-x.parameter)) :=
        hsub.continuousAt
      rw [sub_self] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · exact (show ∀ᶠ s : ℝ in 𝓝[<] x.parameter, s < x.parameter from self_mem_nhdsWithin).mono
        fun _ ht => sub_pos.mpr ht
  filter_upwards [hMap.eventually hCorn] with s hs
  filter_upwards [hs] with t ht
  have heNorm : normalCoordinates f (x.parameter-s,t) = normalCoordinates f₁ (s,-t) := by
    change f (x.parameter-s) + t • quarterTurn (deriv f (x.parameter-s)) = _
    have hf' : deriv f (x.parameter-s) = -deriv f₁ s := by
      simp [f,deriv_comp_const_sub]
    rw [hf']
    simp [f,normalCoordinates,quarterTurn,neg_smul]
  rwa [heNorm] at ht

#print axioms first_leg_region_at_exit

end ThrackleGeometry
