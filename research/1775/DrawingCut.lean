import DrawingAdjacentCut
import DrawingCutCrossings
import NormalChartOrientation

open Set Metric SmoothCrossings Filter
open scoped Topology

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

theorem shared_vertex_of_not_independent {i r : Fin m} (h : ¬ independent a b i r) :
    ∃ v, incident a b v i ∧ incident a b v r := by
  classical
  unfold independent at h
  by_cases h₁ : a i = a r
  · exact ⟨a i,Or.inl rfl,Or.inl h₁.symm⟩
  by_cases h₂ : a i = b r
  · exact ⟨a i,Or.inl rfl,Or.inr h₂.symm⟩
  by_cases h₃ : b i = a r
  · exact ⟨b i,Or.inr rfl,Or.inl h₃.symm⟩
  by_cases h₄ : b i = b r
  · exact ⟨b i,Or.inr rfl,Or.inr h₄.symm⟩
  exact (h ⟨h₁,h₂,h₃,h₄⟩).elim

/-- The original parameter corresponding to distance in parameter space from
an incident vertex. -/
def outwardParameter (a : Fin m → Fin n) (v : Fin n) (i : Fin m) (t : ℝ) :=
  if a i = v then t else 1 - t

theorem outwardParameter_involutive (v : Fin n) (i : Fin m) :
    Function.Involutive (outwardParameter a v i) := by
  intro t
  by_cases he : a i = v <;> simp [outwardParameter,he]

theorem outwardParameter_maps (v : Fin n) (i : Fin m) :
    MapsTo (outwardParameter a v i) (Icc (0 : ℝ) 1) (Icc 0 1) := by
  intro t ht
  by_cases he : a i = v
  · simpa [outwardParameter,he] using ht
  · have hz : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
    simpa [outwardParameter,he] using hz

theorem outwardParameter_continuous (v : Fin n) (i : Fin m) :
    Continuous (outwardParameter a v i) := by
  by_cases he : a i = v
  · have hfun : outwardParameter a v i = id := by funext t; simp [outwardParameter,he]
    exact hfun ▸ continuous_id
  · have hfun : outwardParameter a v i = fun t => 1 - t := by
      funext t
      simp [outwardParameter,he]
    exact hfun ▸ continuous_const.sub continuous_id

theorem outwardArc_eq_parameter (v : Fin n) (i : Fin m) (t : ℝ) :
    outwardArc a c v i t = c i (outwardParameter a v i t) := by
  by_cases he : a i = v <;> simp [outwardParameter,outwardArc,he]

theorem meeting_of_shared_vertex (h : drawing30 p a b c) {i r : Fin m} (hir : i ≠ r)
    {v : Fin n} (hi : incident a b v i) (hr : incident a b v r) :
    meeting h i r = (outwardParameter a v i 0, outwardParameter a v r 0) := by
  symm
  apply meeting_unique h hir
  · exact outwardParameter_maps v i (left_mem_Icc.mpr zero_le_one)
  · exact outwardParameter_maps v r (left_mem_Icc.mpr zero_le_one)
  · calc
      c i (outwardParameter a v i 0) = outwardArc a c v i 0 :=
        (outwardArc_eq_parameter (a := a) (c := c) v i 0).symm
      _ = p v := outwardArc_zero h hi
      _ = outwardArc a c v r 0 := (outwardArc_zero h hr).symm
      _ = c r (outwardParameter a v r 0) := outwardArc_eq_parameter (a := a) (c := c) v r 0


#print axioms meeting_of_shared_vertex

/-- A single cut neighborhood gives the exact parameter interval on every
edge, including edges adjacent to the two ends of the cut. -/
theorem drawing_cut_neighborhood (h : drawing30 p a b c) (r : Fin m)
    (τ : ℝ) (hτ : 0 < τ) {O : Set Plane} (hO : IsOpen O)
    (hgO : c r '' Icc 0 1 ⊆ O)
    (V : OpenPartialHomeomorph Plane Plane → Fin m → Fin n → Set ℝ)
    (hV : ∀ (e : OpenPartialHomeomorph Plane Plane),
      (e : Plane → Plane) = normalCoordinates (c r) →
      (∀ t ∈ Icc (0 : ℝ) 1, (t,0) ∈ e.source) →
      ∀ i v, IsOpen (V e i v) ∧ 0 ∈ V e i v) :
    ∃ (w δ : ℝ) (e : OpenPartialHomeomorph Plane Plane),
      0 < w ∧ 0 < δ ∧ (e : Plane → Plane) = normalCoordinates (c r) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (t,0) ∈ e.source) ∧
      cutRectangleWithCaps w δ ⊆ e.source ∧
      (∀ z ∈ cutRectangleWithCaps w δ, 0 <
        crossingDet (fderiv ℝ e z (1,0)) (fderiv ℝ e z (0,1))) ∧
      IsCompact (e '' cutRectangleWithCaps w δ) ∧
      IsOpen (e '' cutRectangleInteriorWithCaps w δ) ∧
      c r '' Icc 0 1 ⊆ e '' cutRectangleInteriorWithCaps w δ ∧
      e '' cutRectangleWithCaps w δ ⊆ O ∧
      (∀ i, i ≠ r → independent a b i r →
        ∃ x ∈ Ioo 0 (meeting h i r).1, ∃ y ∈ Ioo (meeting h i r).1 1,
          (e.symm (c i x)).2 = (if crossingSign h i r = 1 then δ else -δ) ∧
          (e.symm (c i y)).2 = (if crossingSign h i r = 1 then -δ else δ) ∧
          deriv (fun t => (e.symm (c i t)).2) x ≠ 0 ∧
          deriv (fun t => (e.symm (c i t)).2) y ≠ 0 ∧
          (e.symm (c i x)).1 ∈ Ioo 0 1 ∧ (e.symm (c i y)).1 ∈ Ioo 0 1 ∧
          |(e.symm (c i x)).1 - (meeting h i r).2| < τ ∧
          |(e.symm (c i y)).1 - (meeting h i r).2| < τ ∧
          (∀ t ∈ Icc (0 : ℝ) 1, c i t ∈ e '' cutRectangleWithCaps w δ ↔ t ∈ Icc x y) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, c i t ∈ e '' cutRectangleInteriorWithCaps w δ ↔ t ∈ Ioo x y)) ∧
      ∀ i v, i ≠ r → incident a b v i → incident a b v r →
        let f := outwardArc a c v i
        let s : ℝ := if a r = v then 0 else 1
        ∃ x ∈ Ioo (0 : ℝ) 1, x ∈ V e i v ∧
          (e.symm (f x)).2 =
            (if 0 < crossingDet (deriv (c r) s) (outgoingTangent a c v i) then δ else -δ) ∧
          deriv (fun t => (e.symm (f t)).2) x ≠ 0 ∧
          (e.symm (f x)).1 ∈ Ioo (-w) (1+w) ∧
          |(e.symm (f x)).1 - s| < τ ∧
          (∀ t ∈ Icc (0 : ℝ) 1, f t ∈ e '' cutRectangleWithCaps w δ ↔ t ∈ Icc 0 x) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, f t ∈ e '' cutRectangleInteriorWithCaps w δ ↔ t ∈ Ico 0 x) := by
  classical
  let g := c r
  have hg : ContDiff ℝ 2 g := (h.2.2.2.1 r).2.2.1.of_le (by simp)
  have hgI := (h.2.2.2.1 r).2.2.2.1
  have hgR := (h.2.2.2.1 r).2.2.2.2.1
  obtain ⟨e,heq,hsource,_⟩ :=
    normal_cut_rectangle_with_caps g hg hgI hgR (O := univ) isOpen_univ (subset_univ _)
  let J := {i : Fin m // i ≠ r ∧ independent a b i r}
  let A := {j : Fin m × Fin n // j.1 ≠ r ∧ incident a b j.2 j.1 ∧ incident a b j.2 r}
  have hJ (i : J) := cut_crossing_data h r i.1 i.2.1 i.2.2 τ hτ e hsource heq
  choose l u hl hu hloc ε hε hstrip using hJ
  have hA (j : A) := drawing_adjacent_cut_cap h r j.1.1 j.1.2 j.2.1 j.2.2.1
    j.2.2.2 e hsource heq (hV e heq hsource j.1.1 j.1.2).1 (hV e heq hsource j.1.1 j.1.2).2
  choose bcap M hbcap hbcap1 hM htarget hcloseV hderiv θ hθ hcap using hA
  let U (i : Fin m) : Set ℝ :=
    if hi : i ≠ r ∧ independent a b i r then Ioo (l ⟨i,hi⟩) (u ⟨i,hi⟩)
    else ⋂ j : A, if j.1.1 = i then (outwardParameter a j.1.2 i) ⁻¹' Iio (bcap j) else univ
  have hU (i : Fin m) : IsOpen (U i) := by
    unfold U
    split
    · exact isOpen_Ioo
    · apply isOpen_iInter_of_finite
      intro j
      split
      · exact isOpen_Iio.preimage (outwardParameter_continuous j.1.2 i)
      · exact isOpen_univ
  have hmeet (i : Fin m) (hi : i ≠ r) : (meeting h i r).1 ∈ U i := by
    unfold U
    split
    · rename_i hh
      exact ⟨(hl ⟨i,hh⟩).2,(hu ⟨i,hh⟩).1⟩
    · apply mem_iInter.mpr
      intro j
      by_cases hj : j.1.1 = i
      · rw [ite_eq_left hj]
        have hvi : incident a b j.1.2 i := hj ▸ j.2.2.1
        rw [meeting_of_shared_vertex h hi hvi j.2.2.2]
        change outwardParameter a j.1.2 i (outwardParameter a j.1.2 i 0) < bcap j
        rw [outwardParameter_involutive j.1.2 i 0]
        exact hbcap j
      · rw [ite_eq_right hj]
        exact mem_univ _
  obtain ⟨κ,hκ,hnear⟩ := cut_edge_neighborhood_localizes_meetings h r U hU hmeet
  obtain ⟨η,hη,hbox⟩ := normal_chart_cut_neighborhood g e heq hsource
    (O := thickening κ (g '' Icc 0 1) ∩ O) (isOpen_thickening.inter hO)
    (subset_inter (self_subset_thickening hκ _) hgO)
  obtain ⟨ρ,hρ,hJac⟩ := normal_chart_positive_jacobian_near_arc g hg hgR
  let C := 1 + ∑ j : A, M j
  have hC : 0 < C := by
    have hsum : 0 ≤ ∑ j : A, M j := Finset.sum_nonneg fun _ _ => (hM _).le
    dsimp [C]
    linarith
  have hCM (j : A) : M j < C := by
    have hsum : M j ≤ ∑ k : A, M k :=
      Finset.single_le_sum (fun k _ => (hM k).le) (Finset.mem_univ j)
    dsimp [C]
    linarith
  have hbound (b : ℝ) (hb : 0 < b) : ∀ᶠ d in 𝓝[>] (0 : ℝ), d ∈ Ioo (0 : ℝ) b :=
    Ioo_mem_nhdsGT hb
  have hJall : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ i : J, d ∈ Ioo (0 : ℝ) (ε i) :=
    eventually_all.mpr fun i => hbound (ε i) (hε i)
  have hAall : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ j : A, d ∈ Ioo (0 : ℝ) (θ j) :=
    eventually_all.mpr fun j => hbound (θ j) (hθ j)
  obtain ⟨δ,hδη,hδC,hδJ,hδA⟩ :=
    ((hbound (min η ρ) (lt_min hη hρ)).and
      ((hbound (min η (min τ ρ) / C) (div_pos (lt_min hη (lt_min hτ hρ)) hC)).and
      (hJall.and hAall))).exists
  let w := C * δ
  have hw : 0 < w := mul_pos hC hδη.1
  have hwSmall : w < min η (min τ ρ) := by
    dsimp [w]
    rw [mul_comm]
    exact (lt_div_iff₀ hC).mp hδC.2
  obtain ⟨hQ,hcompact,hopen,hcovers,hN⟩ := hbox w ⟨hw,hwSmall.trans_le (min_le_left ..)⟩ δ ⟨hδη.1,hδη.2.trans_le (min_le_left ..)⟩
  have hI : cutRectangleInteriorWithCaps w δ ⊆ cutRectangleWithCaps w δ :=
    fun _ hz => ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
  have hwρ : w < ρ := hwSmall.trans_le ((min_le_right ..).trans (min_le_right ..))
  have hhJac : ∀ z ∈ cutRectangleWithCaps w δ, 0 <
      crossingDet (fderiv ℝ e z (1,0)) (fderiv ℝ e z (0,1)) := by
    rw [heq]
    intro z hz
    exact hJac z ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,
      ⟨by linarith [hz.2.1,hδη.2.trans_le (min_le_right ..)],
       by linarith [hz.2.2,hδη.2.trans_le (min_le_right ..)]⟩⟩
  refine ⟨w,δ,e,hw,hδη.1,heq,hsource,hQ,hhJac,hcompact,hopen,hcovers,hN.trans inter_subset_right,?_,?_⟩
  · intro i hi hir
    let j : J := ⟨i,hi,hir⟩
    obtain ⟨x,hx,y,hy,hx',hy',hc,ho⟩ := hstrip j δ (hδJ j) w hw
    have hxB : x ∈ Icc (l j) (u j) := ⟨hx.1.le,(hx.2.trans (hu j).1).le⟩
    have hyB : y ∈ Icc (l j) (u j) := ⟨((hl j).2.trans hy.1).le,hy.2.le⟩
    have near (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
        (hm : c i t ∈ e '' cutRectangleWithCaps w δ) : t ∈ Icc (l j) (u j) := by
      have hj : i ≠ r ∧ independent a b i r := ⟨hi,hir⟩
      have ht' := hnear i hi t ht ((hN hm).1)
      unfold U at ht'
      rw [dite_eq_left hj] at ht'
      exact Ioo_subset_Icc_self ht'
    refine ⟨x,⟨(hl j).1.trans hx.1,hx.2⟩,y,⟨hy.1,hy.2.trans (hu j).2⟩,
      hx',hy',(hloc j x hxB).2.2.2,(hloc j y hyB).2.2.2,
      (hloc j x hxB).2.1,(hloc j y hyB).2.1,(hloc j x hxB).2.2.1,(hloc j y hyB).2.2.1,?_,?_⟩
    · intro t ht
      constructor
      · intro hm
        have hb := near t ht hm
        exact (hc _ hb).mp ((in_chart_image_iff hQ (hloc j t hb).1).mp hm)
      · intro hm
        have hb := Icc_subset_Icc hx.1.le hy.2.le hm
        exact (in_chart_image_iff hQ (hloc j t hb).1).mpr ((hc _ hb).mpr hm)
    · intro t ht
      constructor
      · intro hm
        have hb := near t ht (image_mono hI hm)
        exact (ho _ hb).mp ((in_chart_image_iff (hI.trans hQ) (hloc j t hb).1).mp hm)
      · intro hm
        have hb := Icc_subset_Icc hx.1.le hy.2.le (Ioo_subset_Icc_self hm)
        exact (in_chart_image_iff (hI.trans hQ) (hloc j t hb).1).mpr ((ho _ hb).mpr hm)
  · intro i v hi hvi hvr
    let j : A := ⟨(i,v),hi,hvi,hvr⟩
    let f := outwardArc a c v i
    have hnot : ¬ (i ≠ r ∧ independent a b i r) := by
      rintro ⟨_,hInd⟩
      rcases hvi with hv | hv <;> rcases hvr with hr | hr
      · exact hInd.1 (hv.trans hr.symm)
      · exact hInd.2.1 (hv.trans hr.symm)
      · exact hInd.2.2.1 (hv.trans hr.symm)
      · exact hInd.2.2.2 (hv.trans hr.symm)
    obtain ⟨x,hx,hxy,hxx,hclose,hclosed,hinterior⟩ := hcap j δ (hδA j) C (hCM j)
    have hleft : -(C * δ) = -C * δ := by ring
    have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (bcap j)) :
        e.symm (f t) ∈ cutRectangleWithCaps w δ ↔ t ∈ Icc 0 x := by
      simpa only [cutRectangleWithCaps,w,hleft] using hclosed t ht
    have ho (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (bcap j)) :
        e.symm (f t) ∈ cutRectangleInteriorWithCaps w δ ↔ t ∈ Ico 0 x := by
      simpa only [cutRectangleInteriorWithCaps,w,hleft] using hinterior t ht
    have near (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
        (hm : f t ∈ e '' cutRectangleWithCaps w δ) : t ∈ Icc 0 (bcap j) := by
      let t' := outwardParameter a v i t
      have ht' : t' ∈ Icc (0 : ℝ) 1 := outwardParameter_maps v i ht
      have heq' : f t = c i t' := outwardArc_eq_parameter v i t
      have hm' := hnear i hi t' ht' ((hN (heq' ▸ hm)).1)
      unfold U at hm'
      rw [dite_eq_right hnot] at hm'
      have hparam := mem_iInter.mp hm' j
      rw [ite_eq_left (show j.1.1 = i from rfl)] at hparam
      change outwardParameter a v i (outwardParameter a v i t) < bcap j at hparam
      rw [outwardParameter_involutive v i t] at hparam
      exact ⟨ht.1,hparam.le⟩
    refine ⟨x,⟨hx.1,hx.2.trans (hbcap1 j)⟩,hcloseV j (Ioo_subset_Icc_self hx),hxy,hderiv j x (Ioo_subset_Icc_self hx),?_,hclose.trans (hwSmall.trans_le ((min_le_right ..).trans (min_le_left ..))),?_,?_⟩
    · simpa only [w,hleft] using hxx
    · intro t ht
      constructor
      · intro hm
        have hb := near t ht hm
        exact (hc _ hb).mp ((in_chart_image_iff hQ (htarget j hb)).mp hm)
      · intro hm
        have hb := Icc_subset_Icc_right hx.2.le hm
        exact (in_chart_image_iff hQ (htarget j hb)).mpr ((hc _ hb).mpr hm)
    · intro t ht
      constructor
      · intro hm
        have hb := near t ht (image_mono hI hm)
        exact (ho _ hb).mp ((in_chart_image_iff (hI.trans hQ) (htarget j hb)).mp hm)
      · intro hm
        have hb := Icc_subset_Icc_right hx.2.le (Ico_subset_Icc_self hm)
        exact (in_chart_image_iff (hI.trans hQ) (htarget j hb)).mpr ((ho _ hb).mpr hm)

#print axioms drawing_cut_neighborhood

end ThrackleGeometry
