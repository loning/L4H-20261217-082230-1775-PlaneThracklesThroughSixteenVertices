import JordanTwoRays
import CrossingSide

open Set SmoothCrossings Metric
open scoped Topology

namespace ThrackleGeometry

/-- Near the joining point of two arcs with distinct tangent lines, the
union of their outgoing pieces is carried to two positive coordinate rays. -/
theorem two_arcs_straighten_at_start (f g : ℝ → Plane) (u v : ℝ)
    (hu : 0 < u) (hv : 0 < v)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfi : InjOn f (Icc 0 u)) (hgi : InjOn g (Icc 0 v))
    (h0 : f 0 = g 0) (hreg : deriv g 0 ≠ 0)
    (htrans : ∀ c : ℝ, deriv f 0 ≠ c • deriv g 0)
    (K : Set Plane) (hK : IsClosed K) (hP : f 0 ∉ K) :
    ∃ e : OpenPartialHomeomorph Plane Plane,
      (0,0) ∈ e.source ∧
      (e : Plane → Plane) = (fun z => f z.1 + (g z.2 - g 0)) ∧
      ∀ᶠ z : Plane in 𝓝 (0,0),
        e z ∈ f '' Icc 0 u ∪ g '' Icc 0 v ∪ K ↔
          (0 ≤ z.1 ∧ z.2 = 0) ∨ (z.1 = 0 ∧ 0 ≤ z.2) := by
  let g' : ℝ → Plane := fun t => g 0 - g t
  have hg' : ContDiff ℝ 1 g' := contDiff_const.sub hg
  have hderiv : deriv g' 0 = -deriv g 0 := deriv_const_sub _
  have hn' : deriv g' 0 ≠ 0 := hderiv ▸ neg_ne_zero.mpr hreg
  have ht' (r : ℝ) : deriv f 0 ≠ r • deriv g' 0 := by
    rw [hderiv,smul_neg,← neg_smul]
    exact htrans (-r)
  obtain ⟨e,he,heq⟩ := local_homeomorphism_at_crossing f g' 0 0 hf.contDiffAt hg'.contDiffAt hn' ht'
  have heq' : (e : Plane → Plane) = (fun z => f z.1 + (g z.2 - g 0)) := by
    rw [heq]
    funext z
    dsimp only [g']
    abel
  have ef (s : ℝ) : e (s,0) = f s := by rw [heq']; simp
  have eg (t : ℝ) : e (0,t) = g t := by rw [heq']; simp [h0]
  have hparam : ∀ᶠ s : ℝ in 𝓝 0, (s,0) ∈ e.source ∧ (0,s) ∈ e.source := by
    have h₁ : Continuous (fun s : ℝ => (s,(0:ℝ))) := continuous_id.prodMk continuous_const
    have h₂ : Continuous (fun s : ℝ => ((0:ℝ),s)) := continuous_const.prodMk continuous_id
    exact Filter.Eventually.and (h₁.continuousAt (e.open_source.mem_nhds he))
      (h₂.continuousAt (e.open_source.mem_nhds he))
  obtain ⟨ε,hε,hsrc⟩ := eventually_nhds_iff_ball.mp hparam
  let F := f '' (Icc 0 u \ ball 0 ε)
  let G := g '' (Icc 0 v \ ball 0 ε)
  have hF : IsClosed F := ((isCompact_Icc.diff isOpen_ball).image hf.continuous).isClosed
  have hG : IsClosed G := ((isCompact_Icc.diff isOpen_ball).image hg.continuous).isClosed
  have hnotF : f 0 ∉ F := by
    rintro ⟨s,hs,hsf⟩
    exact hs.2 (hfi hs.1 ⟨le_rfl,hu.le⟩ hsf ▸ mem_ball_self hε)
  have hnotG : f 0 ∉ G := by
    rw [h0]
    rintro ⟨s,hs,hsg⟩
    exact hs.2 (hgi hs.1 ⟨le_rfl,hv.le⟩ hsg ▸ mem_ball_self hε)
  have havoid : ∀ᶠ z : Plane in 𝓝 (0,0), e z ∉ F ∪ G ∪ K :=
    e.continuousAt he ((hF.union hG |>.union hK).isOpen_compl.mem_nhds
      (by rw [ef]; exact fun h => h.elim (fun hh => hh.elim hnotF hnotG) hP))
  have hnear : ∀ᶠ z : Plane in 𝓝 (0,0), z.1 < u ∧ z.2 < v :=
    Filter.Eventually.and (continuous_fst.continuousAt (Iio_mem_nhds hu))
      (continuous_snd.continuousAt (Iio_mem_nhds hv))
  refine ⟨e,he,heq',?_⟩
  filter_upwards [e.open_source.mem_nhds he,havoid,hnear] with z hz ha hn
  constructor
  · rintro ((⟨s,hs,es⟩ | ⟨t,ht,et⟩) | hK)
    · have hsb : s ∈ ball 0 ε := by
        by_contra hs'
        exact ha (Or.inl (Or.inl ⟨s,⟨hs,hs'⟩,es⟩))
      have hEq := e.injOn (hsrc s hsb).1 hz ((ef s).trans es)
      exact Or.inl ⟨(congrArg Prod.fst hEq) ▸ hs.1,(congrArg Prod.snd hEq).symm⟩
    · have htb : t ∈ ball 0 ε := by
        by_contra ht'
        exact ha (Or.inl (Or.inr ⟨t,⟨ht,ht'⟩,et⟩))
      have hEq := e.injOn (hsrc t htb).2 hz ((eg t).trans et)
      exact Or.inr ⟨(congrArg Prod.fst hEq).symm,(congrArg Prod.snd hEq) ▸ ht.1⟩
    · exact (ha (Or.inr hK)).elim
  · rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
    · exact Or.inl (Or.inl ⟨z.1,⟨h₁,hn.1.le⟩,(ef z.1).symm.trans (congrArg e (Prod.ext rfl h₂.symm))⟩)
    · exact Or.inl (Or.inr ⟨z.2,⟨h₂,hn.2.le⟩,(eg z.2).symm.trans (congrArg e (Prod.ext h₁.symm rfl))⟩)

#print axioms two_arcs_straighten_at_start

end ThrackleGeometry
