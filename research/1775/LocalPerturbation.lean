import SmoothCrossings

open Set SmoothCrossings

namespace SmoothCrossings

/-- A perturbation that is a translation near the original crossing and uniformly
small elsewhere preserves exactly one crossing of the two arcs. -/
theorem interior_crossing_stable_in_neighborhoods
    (f g : ℝ → Plane) (s t : ℝ) (A W : Set ℝ)
    (hA : IsOpen A) (hsA : s ∈ A) (hW : IsOpen W) (htW : t ∈ W)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1)
    (hnz : deriv g t ≠ 0)
    (htrans : ∀ r : ℝ, deriv f s ≠ r • deriv g t)
    (hmeet : f s = g t)
    (huniq : ∀ z : Plane, z.1 ∈ Icc 0 1 → z.2 ∈ Icc 0 1 →
      f z.1 = g z.2 → z = (s,t)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (d : ℝ → Plane) (v : Plane),
      (∀ u ∈ Icc (0 : ℝ) 1, ‖d u‖ < ε) → (∀ u ∈ W, d u = v) →
      ∃ z : Plane, (z.1 ∈ Ioo 0 1 ∩ A ∧ z.2 ∈ Ioo 0 1 ∩ W) ∧
        f z.1 = g z.2 + d z.2 ∧
        ∀ w : Plane, w.1 ∈ Icc 0 1 → w.2 ∈ Icc 0 1 →
          f w.1 = g w.2 + d w.2 → w = z := by
  obtain ⟨e, hsource, he⟩ := local_homeomorphism_at_crossing f g s t
    hf.contDiffAt hg.contDiffAt hnz htrans
  let square := (Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1
  let V := e.source ∩ ((Ioo (0 : ℝ) 1 ∩ A) ×ˢ (Ioo (0 : ℝ) 1 ∩ W))
  let delta (z : Plane) := f z.1 - g z.2
  have hV : IsOpen V := e.open_source.inter ((isOpen_Ioo.inter hA).prod (isOpen_Ioo.inter hW))
  have hzV : (s,t) ∈ V := ⟨hsource, ⟨hs,hsA⟩, ht, htW⟩
  have hδ : (e : Plane → Plane) = delta := he
  have hδ0 : delta (s,t) = 0 := sub_eq_zero.mpr hmeet
  have compact : IsCompact square := isCompact_Icc.prod isCompact_Icc
  have closed : IsClosed (delta '' (square \ V)) :=
    ((compact.diff hV).image ((hf.continuous.comp continuous_fst).sub
      (hg.continuous.comp continuous_snd))).isClosed
  have zeroOutside : (0 : Plane) ∉ delta '' (square \ V) := by
    rintro ⟨z,hz,hδz⟩
    exact hz.2 (huniq z hz.1.1 hz.1.2 (sub_eq_zero.mp hδz) ▸ hzV)
  let U := (e '' V) ∩ (delta '' (square \ V))ᶜ
  have zeroImage : (0 : Plane) ∈ e '' V := ⟨(s,t), hzV, by rw [hδ, hδ0]⟩
  have hU : IsOpen U :=
    (e.isOpen_image_of_subset_source hV inter_subset_left).inter closed.isOpen_compl
  obtain ⟨ε,heps,hball⟩ := Metric.isOpen_iff.mp hU _ ⟨zeroImage, zeroOutside⟩
  refine ⟨ε,heps,fun d v hd hv => ?_⟩
  have hmem (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : d u ∈ U := by
    apply hball
    simpa only [Metric.mem_ball, dist_zero_right] using hd u hu
  have hvU : v ∈ U := by rw [← hv t htW]; exact hmem t (Ioo_subset_Icc_self ht)
  obtain ⟨z,hz,hzv⟩ := hvU.1
  have ez : delta z = v := by simpa only [← hδ] using hzv
  have zd := hv z.2 hz.2.2.2
  refine ⟨z, hz.2, ?_, ?_⟩
  · simpa only [zd, add_comm] using
      (sub_eq_iff_eq_add.mp (show f z.1 - g z.2 = v from ez))
  intro w hws hwt hw
  have hwd : delta w = d w.2 :=
    sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using hw)
  have hwV : w ∈ V := by
    by_contra h
    exact (hmem w.2 hwt).2 ⟨w,⟨⟨hws,hwt⟩,h⟩,hwd⟩
  apply e.injOn hwV.1 hz.1
  rw [hδ, hwd, hv _ hwV.2.2.2, ez]

theorem interior_crossing_stable_under_local_perturbation
    (f g : ℝ → Plane) (s t : ℝ) (W : Set ℝ) (hW : IsOpen W) (htW : t ∈ W)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1)
    (hnz : deriv g t ≠ 0)
    (htrans : ∀ r : ℝ, deriv f s ≠ r • deriv g t)
    (hmeet : f s = g t)
    (huniq : ∀ z : Plane, z.1 ∈ Icc 0 1 → z.2 ∈ Icc 0 1 →
      f z.1 = g z.2 → z = (s,t)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (d : ℝ → Plane) (v : Plane),
      (∀ u ∈ Icc (0 : ℝ) 1, ‖d u‖ < ε) → (∀ u ∈ W, d u = v) →
      ∃! z : Plane, z.1 ∈ Icc 0 1 ∧ z.2 ∈ Icc 0 1 ∧ f z.1 = g z.2 + d z.2 := by
  obtain ⟨ε,hε,h⟩ := interior_crossing_stable_in_neighborhoods f g s t univ W
    isOpen_univ trivial hW htW hf hg hs ht hnz htrans hmeet huniq
  refine ⟨ε,hε, fun d v hd hv => ?_⟩
  obtain ⟨z,hz,he,hu⟩ := h d v hd hv
  exact ⟨z, ⟨Ioo_subset_Icc_self hz.1.1,Ioo_subset_Icc_self hz.2.1,he⟩,
    fun w hw => hu w hw.1 hw.2.1 hw.2.2⟩

#print axioms interior_crossing_stable_in_neighborhoods

#print axioms interior_crossing_stable_under_local_perturbation

end SmoothCrossings
