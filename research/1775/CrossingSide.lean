import CrossingSwitch

open Set Metric SmoothCrossings
open scoped Topology

namespace ThrackleGeometry

/-- Near a point in the interior of one side, the compact remainder of a
simple loop can be omitted when testing membership in the crossing chart. -/
theorem crossing_chart_straightens_side (f : ℝ → P30) (s t : ℝ)
    (I : Set ℝ) (hI : IsCompact I) (hsI : I ∈ 𝓝 s) (hi : InjOn f I)
    (hf : Continuous f) (K : Set P30) (hK : IsClosed K) (hsK : f s ∉ K)
    (e : OpenPartialHomeomorph P30 P30) (he : (s,t) ∈ e.source)
    (ef : ∀ u, e (u,t) = f u) :
    ∀ᶠ z : P30 in 𝓝 (s,t), e z ∈ (f '' I ∪ K) ↔ z.2 = t := by
  have hN : e.source ∈ 𝓝 (s,t) := e.open_source.mem_nhds he
  have hparam : (fun u : ℝ => (u,t)) ⁻¹' e.source ∈ 𝓝 s :=
    (continuous_id.prodMk continuous_const).continuousAt hN
  obtain ⟨r,hr,hrsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hsI hparam)
  let J := ball s r
  have hfar : IsClosed (f '' (I \ J) ∪ K) :=
    ((hI.diff isOpen_ball).image hf).isClosed.union hK
  have hnot : f s ∉ f '' (I \ J) ∪ K := by
    rintro (⟨u,hu,heq⟩ | hk)
    · exact hu.2 (hi hu.1 (mem_of_mem_nhds hsI) heq ▸ mem_ball_self hr)
    · exact hsK hk
  have havoid : ∀ᶠ z in 𝓝 (s,t), e z ∉ f '' (I \ J) ∪ K :=
    (e.continuousAt he) (hfar.isOpen_compl.mem_nhds (by rwa [ef s]))
  have hnear : ∀ᶠ z : P30 in 𝓝 (s,t), z.1 ∈ J :=
    continuous_fst.continuousAt (ball_mem_nhds s hr)
  filter_upwards [hN,havoid,hnear] with z hz hav hn
  constructor
  · rintro (⟨u,hu,heu⟩ | hk)
    · have huJ : u ∈ J := by
        by_contra h
        exact hav (Or.inl ⟨u,⟨hu,h⟩,heu⟩)
      have hus : (u,t) ∈ e.source := (hrsub huJ).2
      have heq : e (u,t) = e z := (ef u).trans heu
      exact (congrArg Prod.snd (e.injOn hus hz heq)).symm
    · exact (hav (Or.inr hk)).elim
  · intro hzt
    exact Or.inl ⟨z.1,(hrsub hn).1, (ef z.1).symm.trans (congrArg e (Prod.ext rfl hzt.symm))⟩

theorem transverse_crossing_of_side_switches_regions (f g : ℝ → P30) (s t : ℝ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hnz : deriv g t ≠ 0) (htrans : ∀ r : ℝ, deriv f s ≠ r • deriv g t)
    (heq : f s = g t)
    (I : Set ℝ) (hI : IsCompact I) (hsI : I ∈ 𝓝 s) (hi : InjOn f I)
    (K : Set P30) (hK : IsClosed K) (hsK : f s ∉ K)
    (C : Set Schoenflies.Plane) (hC : Schoenflies.IsSeparating C)
    (hc : C = euclideanHomeomorph '' (f '' I ∪ K)) :
    ∃ δ : ℝ, 0 < δ ∧
      (((fun v => euclideanHomeomorph (g v)) '' Ioo (t-δ) t) ⊆ Schoenflies.inside C ∧
        ((fun v => euclideanHomeomorph (g v)) '' Ioo t (t+δ)) ⊆ Schoenflies.outside C ∨
       ((fun v => euclideanHomeomorph (g v)) '' Ioo (t-δ) t) ⊆ Schoenflies.outside C ∧
        ((fun v => euclideanHomeomorph (g v)) '' Ioo t (t+δ)) ⊆ Schoenflies.inside C) := by
  obtain ⟨e,he,ef,eg⟩ := crossing_axis_chart f g s t hf hg hnz htrans heq
  refine transverse_crossing_switches_regions f g s t C hC e he (ef s) eg ?_
  filter_upwards [crossing_chart_straightens_side f s t I hI hsI hi hf.continuous K hK hsK
    e he ef] with z hz
  rw [hc, euclideanHomeomorph.injective.mem_set_image]
  exact hz

#print axioms transverse_crossing_of_side_switches_regions

end ThrackleGeometry
