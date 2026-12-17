import StripParameters
import CutExitDerivativeNear
import CutRectangle

open Set SmoothCrossings Filter
open scoped Topology

namespace ThrackleGeometry

/-- In the fixed normal chart of a cut, an edge crossing the interior meets
every sufficiently thin strip in one local subarc and has one end on each side. -/
theorem crossing_cut_strip_with_caps
    (g f : ℝ → Plane) (hg : ContDiff ℝ 2 g) (hf : ContDiff ℝ 1 f)
    (s t : ℝ) (τ : ℝ) (hτ : 0 < τ) (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1) (hreg : deriv g s ≠ 0)
    (hmeet : f t = g s) (htrans : crossingDet (deriv g s) (deriv f t) ≠ 0)
    (e : OpenPartialHomeomorph Plane Plane) (he : (s, 0) ∈ e.source)
    (heq : (e : Plane → Plane) = normalCoordinates g) :
    ∃ a b : ℝ, a ∈ Ioo 0 t ∧ b ∈ Ioo t 1 ∧
      (∀ u ∈ Icc a b, f u ∈ e.target ∧ (e.symm (f u)).1 ∈ Ioo 0 1 ∧ |(e.symm (f u)).1 - s| < τ ∧
        deriv (fun t => (e.symm (f t)).2) u ≠ 0) ∧
      ∃ ε > 0, ∀ δ ∈ Ioo (0 : ℝ) ε, ∀ w > 0,
        ∃ x ∈ Ioo a t, ∃ y ∈ Ioo t b,
          (e.symm (f x)).2 =
            (if 0 < crossingDet (deriv g s) (deriv f t) then -δ else δ) ∧
          (e.symm (f y)).2 =
            (if 0 < crossingDet (deriv g s) (deriv f t) then δ else -δ) ∧
          (∀ u ∈ Icc a b, e.symm (f u) ∈ cutRectangleWithCaps w δ ↔ u ∈ Icc x y) ∧
          (∀ u ∈ Icc a b, e.symm (f u) ∈ cutRectangleInteriorWithCaps w δ ↔ u ∈ Ioo x y) := by
  let F := fun u => (e.symm (f u)).2
  have hz : e (s, 0) = f t := by rw [heq, normalCoordinates, hmeet]; simp
  have hft : f t ∈ e.target := hz ▸ e.map_source he
  have hzero : e.symm (f t) = (s, 0) := hz ▸ e.left_inv he
  have hc : ContinuousAt (fun u => e.symm (f u)) t :=
    (e.symm.continuousAt hft).comp hf.continuous.continuousAt
  have hl : ∀ᶠ u in 𝓝 t, f u ∈ e.target ∧ (e.symm (f u)).1 ∈ Ioo 0 1 ∧ |(e.symm (f u)).1 - s| < τ ∧
      deriv F u ≠ 0 := by
    have ho : ∀ᶠ u in 𝓝 t, f u ∈ e.target := hf.continuous.continuousAt (e.open_target.mem_nhds hft)
    have hmem : (e.symm (f t)).1 ∈ Ioo (0 : ℝ) 1 := by rw [hzero]; exact hs
    have heps : (e.symm (f t)).1 ∈ Metric.ball s τ := by rw [hzero]; exact Metric.mem_ball_self hτ
    have hclose := hc.fst (Metric.isOpen_ball.mem_nhds heps)
    have hder := normal_crossing_derivative_nearby g f hg hreg hf.contDiffAt hmeet e he heq htrans
    filter_upwards [ho, hc.fst (isOpen_Ioo.mem_nhds hmem), hclose, hder] with u hu hmid hdist hdu
    change (e.symm (f u)).1 ∈ Metric.ball s τ at hdist
    exact ⟨hu,hmid,by simpa only [Metric.mem_ball,Real.dist_eq] using hdist,hdu.2.1⟩
  obtain ⟨κ,hκ,hκb⟩ := Metric.eventually_nhds_iff_ball.mp hl
  obtain ⟨η,hη,hmon⟩ := normalCoordinate_crossing_monotone g f hg s t hreg
    hf.contDiffAt hmeet e he heq htrans
  let ρ := min (min κ η) (min t (1 - t)) / 2
  have hbase : 0 < min (min κ η) (min t (1 - t)) :=
    lt_min (lt_min hκ hη) (lt_min ht.1 (sub_pos.mpr ht.2))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρlt (x : ℝ) (hx : min (min κ η) (min t (1 - t)) ≤ x) : ρ < x := by
    dsimp [ρ]
    linarith
  have hρκ := hρlt κ ((min_le_left ..).trans (min_le_left ..))
  have hρη := hρlt η ((min_le_left ..).trans (min_le_right ..))
  have hρt := hρlt t ((min_le_right ..).trans (min_le_left ..))
  have hρ1 := hρlt (1-t) ((min_le_right ..).trans (min_le_right ..))
  let a := t - ρ
  let b := t + ρ
  have hat : a < t := by dsimp [a]; linarith
  have htb : t < b := by dsimp [b]; linarith
  have habκ : Icc a b ⊆ Metric.ball t κ := by
    intro u hu
    rw [Real.ball_eq_Ioo]
    exact ⟨by dsimp [a] at hu; linarith [hu.1],by dsimp [b] at hu; linarith [hu.2]⟩
  have habη : Icc a b ⊆ Ioo (t-η) (t+η) := by
    intro u hu
    exact ⟨by dsimp [a] at hu; linarith [hu.1],by dsimp [b] at hu; linarith [hu.2]⟩
  have hlocal : ∀ u ∈ Icc a b, f u ∈ e.target ∧ (e.symm (f u)).1 ∈ Ioo 0 1 ∧
      |(e.symm (f u)).1 - s| < τ ∧ deriv F u ≠ 0 :=
    fun u hu => hκb u (habκ hu)
  have hF : ContinuousOn F (Icc a b) :=
    (e.symm.continuousOn.comp hf.continuous.continuousOn (fun u hu => (hlocal u hu).1)).snd
  have hFzero : F t = 0 := congrArg Prod.snd hzero
  refine ⟨a,b,⟨by dsimp [a]; linarith,hat⟩,⟨htb,by dsimp [b]; linarith⟩,hlocal,?_⟩
  have hstrip (δ w : ℝ) (hw : 0 < w) (u : ℝ) (hu : u ∈ Icc a b) :
      (e.symm (f u) ∈ cutRectangleWithCaps w δ ↔ F u ∈ Icc (-δ) δ) ∧
      (e.symm (f u) ∈ cutRectangleInteriorWithCaps w δ ↔ F u ∈ Ioo (-δ) δ) := by
    have hz' := (hlocal u hu).2.1
    have hq : (e.symm (f u)).1 ∈ Ioo (-w) (1 + w) :=
      ⟨by linarith [hz'.1],by linarith [hz'.2]⟩
    have hq' := Ioo_subset_Icc_self hq
    change (_ ∧ F u ∈ Icc (-δ) δ ↔ F u ∈ Icc (-δ) δ) ∧
      (_ ∧ F u ∈ Ioo (-δ) δ ↔ F u ∈ Ioo (-δ) δ)
    exact ⟨⟨And.right, fun h => ⟨hq',h⟩⟩,⟨And.right, fun h => ⟨hq,h⟩⟩⟩
  rcases hmon with ⟨hmono,hpos⟩ | ⟨hanti,hneg⟩
  · obtain ⟨ε,hε,h⟩ := monotone_strip_parameters hat htb hF (hmono.mono habη) hFzero
    refine ⟨ε,hε,?_⟩
    intro δ hδ w hw
    obtain ⟨x,hx,y,hy,hx',hy',hc',ho'⟩ := h δ hδ
    exact ⟨x,hx,y,hy, by simpa [hpos,F], by simpa [hpos,F],
      fun u hu => (hstrip δ w hw u hu).1.trans (hc' u hu),
      fun u hu => (hstrip δ w hw u hu).2.trans (ho' u hu)⟩
  · have hmono : StrictMonoOn (fun u => -F u) (Icc a b) :=
      fun x hx y hy hxy => neg_lt_neg (hanti (habη hx) (habη hy) hxy)
    obtain ⟨ε,hε,h⟩ := monotone_strip_parameters hat htb hF.neg hmono (neg_eq_zero.mpr hFzero)
    refine ⟨ε,hε,?_⟩
    intro δ hδ w hw
    obtain ⟨x,hx,y,hy,hx',hy',hc',ho'⟩ := h δ hδ
    have hcmp (u : ℝ) : (F u ∈ Icc (-δ) δ ↔ -F u ∈ Icc (-δ) δ) ∧
        (F u ∈ Ioo (-δ) δ ↔ -F u ∈ Ioo (-δ) δ) := by
      simp only [mem_Icc,mem_Ioo]
      constructor <;> constructor <;> intro hz <;> constructor <;> linarith [hz.1,hz.2]
    exact ⟨x,hx,y,hy, by simpa [hneg.not_gt,F] using congrArg Neg.neg hx',
      by simpa [hneg.not_gt,F] using congrArg Neg.neg hy',
      fun u hu => (hstrip δ w hw u hu).1.trans ((hcmp u).1.trans (hc' u hu)),
      fun u hu => (hstrip δ w hw u hu).2.trans ((hcmp u).2.trans (ho' u hu))⟩

theorem crossing_cut_strip
    (g f : ℝ → Plane) (hg : ContDiff ℝ 2 g) (hf : ContDiff ℝ 1 f)
    (s t : ℝ) (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1) (hreg : deriv g s ≠ 0)
    (hmeet : f t = g s) (htrans : crossingDet (deriv g s) (deriv f t) ≠ 0)
    (e : OpenPartialHomeomorph Plane Plane) (he : (s, 0) ∈ e.source)
    (heq : (e : Plane → Plane) = normalCoordinates g) :
    ∃ a b : ℝ, a ∈ Ioo 0 t ∧ b ∈ Ioo t 1 ∧
      (∀ u ∈ Icc a b, f u ∈ e.target ∧ (e.symm (f u)).1 ∈ Ioo 0 1) ∧
      ∃ ε > 0, ∀ δ ∈ Ioo (0 : ℝ) ε,
        ∃ x ∈ Ioo a t, ∃ y ∈ Ioo t b,
          (e.symm (f x)).2 =
            (if 0 < crossingDet (deriv g s) (deriv f t) then -δ else δ) ∧
          (e.symm (f y)).2 =
            (if 0 < crossingDet (deriv g s) (deriv f t) then δ else -δ) ∧
          (∀ u ∈ Icc a b, e.symm (f u) ∈ cutRectangle δ ↔ u ∈ Icc x y) ∧
          (∀ u ∈ Icc a b, e.symm (f u) ∈ cutRectangleInterior δ ↔ u ∈ Ioo x y) := by
  obtain ⟨a,b,ha,hb,hloc,ε,hε,h⟩ :=
    crossing_cut_strip_with_caps g f hg hf s t 1 zero_lt_one hs ht hreg hmeet htrans e he heq
  exact ⟨a,b,ha,hb,fun u hu => ⟨(hloc u hu).1,(hloc u hu).2.1⟩,ε,hε,fun δ hδ => h δ hδ δ hδ.1⟩

#print axioms crossing_cut_strip

end ThrackleGeometry
