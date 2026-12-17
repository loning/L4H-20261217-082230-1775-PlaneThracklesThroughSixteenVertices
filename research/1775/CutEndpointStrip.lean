import CrossingCutStrip
import CutEndpointDisplacement

open Set SmoothCrossings
open scoped Topology

namespace ThrackleGeometry

/-- An increasing normal coordinate starting at zero reaches a small positive
level at exactly one interior parameter. -/
theorem strip_parameters_from_zero {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hcont : ContinuousOn f (Icc 0 b)) (hmono : StrictMonoOn f (Icc 0 b))
    (hzero : f 0 = 0) :
    ∃ ε > 0, ∀ δ ∈ Ioo (0 : ℝ) ε, ∃ x ∈ Ioo 0 b,
      f x = δ ∧
      (∀ u ∈ Icc 0 b, f u ∈ Icc (-δ) δ ↔ u ∈ Icc 0 x) ∧
      (∀ u ∈ Icc 0 b, f u ∈ Ioo (-δ) δ ↔ u ∈ Ico 0 x) := by
  have h0 : (0 : ℝ) ∈ Icc 0 b := left_mem_Icc.mpr hb.le
  have h1 : b ∈ Icc 0 b := right_mem_Icc.mpr hb.le
  have hε : 0 < f b := hzero ▸ hmono h0 h1 hb
  refine ⟨f b,hε,?_⟩
  rintro δ ⟨hδ,hδb⟩
  obtain ⟨x,hx,hxval⟩ := intermediate_value_Icc hb.le hcont
    (show δ ∈ Icc (f 0) (f b) from ⟨by rw [hzero]; exact hδ.le,hδb.le⟩)
  have hxi : x ∈ Ioo 0 b := by
    refine ⟨hx.1.lt_of_ne (fun he => ?_),hx.2.lt_of_ne (fun he => ?_)⟩
    · rw [← he,hzero] at hxval
      exact hδ.ne' hxval.symm
    · rw [he] at hxval
      exact hδb.ne hxval.symm
  refine ⟨x,hxi,hxval,?_,?_⟩
  · intro u hu
    have hval : 0 ≤ f u := hzero ▸ hmono.monotoneOn h0 hu hu.1
    change -δ ≤ f u ∧ f u ≤ δ ↔ 0 ≤ u ∧ u ≤ x
    rw [← hxval, hmono.le_iff_le hu hx]
    exact and_congr (iff_of_true (by linarith) hu.1) Iff.rfl
  · intro u hu
    have hval : 0 ≤ f u := hzero ▸ hmono.monotoneOn h0 hu hu.1
    change -δ < f u ∧ f u < δ ↔ 0 ≤ u ∧ u < x
    rw [← hxval, hmono.lt_iff_lt hu hx]
    exact and_congr (iff_of_true (by linarith) hu.1) Iff.rfl

/-- A rectangle with a sufficiently long cap has one exit on a horizontal
side for an adjacent arc based on the cut edge. -/
theorem capped_strip_parameters_from_zero {x y : ℝ → ℝ} {b M : ℝ}
    (hb : 0 < b) (hM : 0 < M)
    (hcont : ContinuousOn y (Icc 0 b)) (hmono : StrictMonoOn y (Icc 0 b))
    (s : ℝ) (hs : s ∈ Icc 0 1)
    (hzero : y 0 = 0) (hx : ∀ u ∈ Icc 0 b, |x u - s| ≤ M * |y u|) :
    ∃ ε > 0, ∀ δ ∈ Ioo (0 : ℝ) ε, ∀ C > M,
      ∃ v ∈ Ioo 0 b, y v = δ ∧ x v ∈ Ioo (-C * δ) (1 + C * δ) ∧ |x v - s| < C * δ ∧
        (∀ u ∈ Icc 0 b,
          (x u, y u) ∈ Icc (-C * δ) (1+C*δ) ×ˢ Icc (-δ) δ ↔ u ∈ Icc 0 v) ∧
        (∀ u ∈ Icc 0 b,
          (x u, y u) ∈ Ioo (-C * δ) (1+C*δ) ×ˢ Ioo (-δ) δ ↔ u ∈ Ico 0 v) := by
  obtain ⟨ε,hε,hsmall⟩ := strip_parameters_from_zero hb hcont hmono hzero
  refine ⟨ε,hε,?_⟩
  intro δ hδ C hC
  obtain ⟨v,hv,hvδ,hclosed,hopen⟩ := hsmall δ hδ
  have inside (u : ℝ) (hu : u ∈ Icc 0 b) (hy : y u ∈ Icc (-δ) δ) :
      x u ∈ Ioo (-C * δ) (1 + C * δ) ∧ |x u - s| < C * δ := by
    have hscaled : |x u - s| < C * δ := calc
      |x u - s| ≤ M * |y u| := hx u hu
      _ ≤ M * δ := mul_le_mul_of_nonneg_left (abs_le.mpr hy) hM.le
      _ < C * δ := mul_lt_mul_of_pos_right hC hδ.1
    exact ⟨⟨by linarith [hs.1,(abs_lt.mp hscaled).1],
      by linarith [hs.2,(abs_lt.mp hscaled).2]⟩,hscaled⟩
  have hvb := Ioo_subset_Icc_self hv
  have hvV : y v ∈ Icc (-δ) δ := by
    rw [hvδ]
    exact ⟨by linarith [hδ.1],le_rfl⟩
  refine ⟨v,hv,hvδ,(inside v hvb hvV).1,(inside v hvb hvV).2,?_,?_⟩
  · intro u hu
    exact ⟨fun h => (hclosed u hu).mp h.2,fun h =>
      let hy := (hclosed u hu).mpr h
      ⟨Ioo_subset_Icc_self (inside u hu hy).1,hy⟩⟩
  · intro u hu
    exact ⟨fun h => (hopen u hu).mp h.2,fun h =>
      let hy := (hopen u hu).mpr h
      ⟨(inside u hu (Ioo_subset_Icc_self hy)).1,hy⟩⟩

#print axioms capped_strip_parameters_from_zero

/-- Positive normal velocity gives a unique exit from a sufficiently wide cap
near either end, for all sufficiently small positive widths. -/
theorem cutEndpoint_cap_of_positive_normal
    {x y : ℝ → ℝ} {dx dy s : ℝ}
    (hs : s ∈ Icc 0 1) (hx : HasDerivAt x dx 0) (hy : HasStrictDerivAt y dy 0)
    {U : Set ℝ} (hU : IsOpen U) (h0U : 0 ∈ U) (hUcont : ContinuousOn y U)
    (hdy : 0 < dy) (hx0 : x 0 = s) (hy0 : y 0 = 0) :
    ∃ b M : ℝ, 0 < b ∧ b < 1 ∧ 0 < M ∧ Icc 0 b ⊆ U ∧
      ∃ ε > 0, ∀ δ ∈ Ioo (0 : ℝ) ε, ∀ C > M,
        ∃ v ∈ Ioo 0 b, y v = δ ∧ x v ∈ Ioo (-C * δ) (1 + C * δ) ∧ |x v - s| < C * δ ∧
          (∀ u ∈ Icc 0 b,
            (x u, y u) ∈ Icc (-C * δ) (1+C*δ) ×ˢ Icc (-δ) δ ↔ u ∈ Icc 0 v) ∧
          (∀ u ∈ Icc 0 b,
            (x u, y u) ∈ Ioo (-C * δ) (1+C*δ) ×ˢ Ioo (-δ) δ ↔ u ∈ Ico 0 v) := by
  obtain ⟨M,hM,hbound⟩ := local_displacement_le_vertical hx hy.hasDerivAt hdy.ne'
  obtain ⟨κ,hκ,hκb⟩ := Metric.eventually_nhds_iff_ball.mp hbound
  obtain ⟨η,hη,hmono⟩ := strictMonoOn_of_positive_strict_derivative hy hdy
  obtain ⟨σ,hσ,hσU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0U)
  let b := min 1 (min κ (min η σ)) / 2
  have hbase : 0 < min 1 (min κ (min η σ)) := lt_min zero_lt_one (lt_min hκ (lt_min hη hσ))
  have hb : 0 < b := by dsimp [b]; positivity
  have hb_lt (z : ℝ) (hz : min 1 (min κ (min η σ)) ≤ z) : b < z := by dsimp [b]; linarith
  have hb1 := hb_lt 1 (min_le_left ..)
  have hbκ := hb_lt κ ((min_le_right ..).trans (min_le_left ..))
  have hbη := hb_lt η ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hbσ := hb_lt σ ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  have hbnd (u : ℝ) (hu : u ∈ Icc 0 b) : |x u - s| ≤ M * |y u| := by
    have hu' : u ∈ Metric.ball 0 κ := by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
    simpa [hx0,hy0] using hκb u hu'
  have hmono' : StrictMonoOn y (Icc 0 b) := hmono.mono fun u hu =>
    ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hsub : Icc 0 b ⊆ U := by
    intro u hu
    apply hσU
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  exact ⟨b,M,hb,hb1,hM,hsub,capped_strip_parameters_from_zero hb hM (hUcont.mono hsub) hmono' s hs hy0 hbnd⟩

#print axioms cutEndpoint_cap_of_positive_normal


/-- A nonzero normal velocity places the unique endpoint on the side whose
sign agrees with that velocity. -/
theorem cutEndpoint_cap_of_normal_ne_zero
    {x y : ℝ → ℝ} {dx dy s : ℝ}
    (hs : s ∈ Icc 0 1) (hx : HasDerivAt x dx 0) (hy : HasStrictDerivAt y dy 0)
    {U : Set ℝ} (hU : IsOpen U) (h0U : 0 ∈ U) (hUcont : ContinuousOn y U)
    (hdy : dy ≠ 0) (hx0 : x 0 = s) (hy0 : y 0 = 0) :
    ∃ b M : ℝ, 0 < b ∧ b < 1 ∧ 0 < M ∧ Icc 0 b ⊆ U ∧
      ∃ ε > 0, ∀ δ ∈ Ioo (0 : ℝ) ε, ∀ C > M,
        ∃ v ∈ Ioo 0 b, y v = (if 0 < dy then δ else -δ) ∧
          x v ∈ Ioo (-C * δ) (1 + C * δ) ∧ |x v - s| < C * δ ∧
          (∀ u ∈ Icc 0 b,
            (x u, y u) ∈ Icc (-C * δ) (1+C*δ) ×ˢ Icc (-δ) δ ↔ u ∈ Icc 0 v) ∧
          (∀ u ∈ Icc 0 b,
            (x u, y u) ∈ Ioo (-C * δ) (1+C*δ) ×ˢ Ioo (-δ) δ ↔ u ∈ Ico 0 v) := by
  rcases lt_or_gt_of_ne hdy with hneg | hpos
  · obtain ⟨b,M,hb,hb1,hM,hsub,ε,hε,h⟩ := cutEndpoint_cap_of_positive_normal
      hs hx hy.neg hU h0U hUcont.neg (neg_pos.mpr hneg) hx0 (by simp [hy0])
    refine ⟨b,M,hb,hb1,hM,hsub,ε,hε,?_⟩
    intro δ hδ C hCM
    obtain ⟨v,hv,hvδ,hvx,hvclose,hclosed,hopen⟩ := h δ hδ C hCM
    have hreflect (u : ℝ) :
        (y u ∈ Icc (-δ) δ ↔ -y u ∈ Icc (-δ) δ) ∧
        (y u ∈ Ioo (-δ) δ ↔ -y u ∈ Ioo (-δ) δ) := by
      simp only [mem_Icc,mem_Ioo]
      constructor <;> constructor <;> intro hv <;> constructor <;> linarith [hv.1,hv.2]
    refine ⟨v,hv,?_,hvx,hvclose,?_,?_⟩
    · simpa [hneg.not_gt] using congrArg Neg.neg hvδ
    · intro u hu
      exact (and_congr Iff.rfl (hreflect u).1).trans (hclosed u hu)
    · intro u hu
      exact (and_congr Iff.rfl (hreflect u).2).trans (hopen u hu)
  · obtain ⟨b,M,hb,hb1,hM,hsub,ε,hε,h⟩ := cutEndpoint_cap_of_positive_normal
      hs hx hy hU h0U hUcont hpos hx0 hy0
    refine ⟨b,M,hb,hb1,hM,hsub,ε,hε,?_⟩
    simpa [hpos] using h

#print axioms cutEndpoint_cap_of_normal_ne_zero

/-- Both coordinates of an arc in a normal chart have strict derivatives at
the centre arc. The normal component is the signed planar determinant divided
by the squared speed of the centre arc. -/
theorem cutEndpoint_coordinate_derivatives
    (g f : ℝ → Plane) (hg : ContDiff ℝ 2 g) (s t : ℝ) (hs : deriv g s ≠ 0)
    (hf : ContDiffAt ℝ 1 f t) (hmeet : f t = g s)
    (e : OpenPartialHomeomorph Plane Plane) (he : (s, 0) ∈ e.source)
    (heq : (e : Plane → Plane) = normalCoordinates g) :
    ∃ dx : ℝ, HasStrictDerivAt (fun u => (e.symm (f u)).1) dx t ∧
      HasStrictDerivAt (fun u => (e.symm (f u)).2)
        (crossingDet (deriv g s) (deriv f t) /
          ((deriv g s).1 ^ 2 + (deriv g s).2 ^ 2)) t := by
  have hf' := (hf.hasStrictFDerivAt (by decide)).hasStrictDerivAt
  obtain ⟨E,_,hderiv⟩ := normalCoordinates_hasStrictFDerivAt g hg s hs
  have hz : e (s, 0) = f t := by rw [heq, normalCoordinates, hmeet]; simp
  have hmem : f t ∈ e.target := hz ▸ e.map_source he
  have heinv : e.symm (f t) = (s, 0) := hz ▸ e.left_inv he
  have hinv : HasStrictFDerivAt e.symm (E.symm : Plane →L[ℝ] Plane) (f t) := by
    apply e.hasStrictFDerivAt_symm hmem
    rw [heinv, heq]
    exact hderiv
  have hxy := hinv.comp_hasStrictDerivAt t hf'
  have hx := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt (x := e.symm (f t))).comp_hasStrictDerivAt t hxy
  exact ⟨_,hx,normalCoordinate_crossing_strict_derivative g f hg s t hs hf' hmeet e he heq⟩

#print axioms cutEndpoint_coordinate_derivatives

/-- In normal coordinates an arc starting at either end of the cut edge
has one local exit from each sufficiently small rectangle with long caps. -/
theorem transverse_arc_cut_cap
    (g f : ℝ → Plane) (hg : ContDiff ℝ 2 g) (hf : ContDiff ℝ 1 f)
    (s : ℝ) (hs : s ∈ Icc 0 1) (hregular : deriv g s ≠ 0)
    (hmeet : f 0 = g s) (htrans : crossingDet (deriv g s) (deriv f 0) ≠ 0)
    (e : OpenPartialHomeomorph Plane Plane) (he : (s,0) ∈ e.source)
    (heq : (e : Plane → Plane) = normalCoordinates g)
    {V : Set ℝ} (hV : IsOpen V) (hV0 : 0 ∈ V) :
    ∃ b M : ℝ, 0 < b ∧ b < 1 ∧ 0 < M ∧
      MapsTo f (Icc 0 b) e.target ∧ Icc 0 b ⊆ V ∧
      (∀ u ∈ Icc 0 b, deriv (fun t => (e.symm (f t)).2) u ≠ 0) ∧
      ∃ ε > 0, ∀ δ ∈ Ioo (0 : ℝ) ε, ∀ C > M,
        ∃ v ∈ Ioo 0 b,
          (e.symm (f v)).2 = (if 0 < crossingDet (deriv g s) (deriv f 0) then δ else -δ) ∧
          (e.symm (f v)).1 ∈ Ioo (-C * δ) (1 + C * δ) ∧
          |(e.symm (f v)).1 - s| < C * δ ∧
          (∀ u ∈ Icc 0 b,
            e.symm (f u) ∈ Icc (-C * δ) (1+C*δ) ×ˢ Icc (-δ) δ ↔ u ∈ Icc 0 v) ∧
          (∀ u ∈ Icc 0 b,
            e.symm (f u) ∈ Ioo (-C * δ) (1+C*δ) ×ˢ Ioo (-δ) δ ↔ u ∈ Ico 0 v) := by
  let x (u : ℝ) := (e.symm (f u)).1
  let y (u : ℝ) := (e.symm (f u)).2
  let U := (f ⁻¹' e.target) ∩ V ∩ {u | ∀ᶠ v in 𝓝 u, deriv y v ≠ 0}
  let d := crossingDet (deriv g s) (deriv f 0)
  let v := deriv g s
  let S := v.1 ^ 2 + v.2 ^ 2
  have hS : 0 < S := (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne
    (fun h => hregular (Prod.ext (sq_add_sq_eq_zero.mp h.symm).1 (sq_add_sq_eq_zero.mp h.symm).2))
  have hz : e (s,0) = f 0 := by rw [heq,normalCoordinates,hmeet]; simp
  have hs0 : e.symm (f 0) = (s,0) := hz ▸ e.left_inv he
  have hU : IsOpen U := ((e.open_target.preimage hf.continuous).inter hV).inter isOpen_setOfPred_eventually_nhds
  have htransNear : ∀ᶠ v in 𝓝 (0 : ℝ), deriv y v ≠ 0 :=
    (normal_crossing_derivative_nearby g f hg hregular hf.contDiffAt hmeet e he heq htrans).mono
      (fun _ h => h.2.1)
  have h0U : (0 : ℝ) ∈ U := by
    refine ⟨⟨?_,hV0⟩,htransNear⟩
    change f 0 ∈ e.target
    rw [← hz]
    exact e.map_source he
  have hycont : ContinuousOn y U :=
    (e.symm.continuousOn.comp hf.continuous.continuousOn (fun u hu => hu.1.1)).snd
  obtain ⟨dx,hx,hy⟩ := cutEndpoint_coordinate_derivatives g f hg s 0 hregular hf.contDiffAt hmeet e he heq
  have hdx : HasDerivAt x dx 0 := hx.hasDerivAt
  have hdy : HasStrictDerivAt y (d / S) 0 := hy
  have hdyne : d / S ≠ 0 := div_ne_zero htrans hS.ne'
  obtain ⟨b,M,hb,hb1,hM,hsub,ε,hε,hcap⟩ := cutEndpoint_cap_of_normal_ne_zero hs hdx hdy
    hU h0U hycont hdyne (congrArg Prod.fst hs0) (congrArg Prod.snd hs0)
  have hsign : (0 < d / S) ↔ 0 < d := div_pos_iff_of_pos_right hS
  refine ⟨b,M,hb,hb1,hM,fun u hu => (hsub hu).1.1,
    fun u hu => (hsub hu).1.2,fun u hu => (hsub hu).2.self_of_nhds,ε,hε,?_⟩
  simpa only [hsign, x, y, d] using hcap

#print axioms transverse_arc_cut_cap

end ThrackleGeometry
