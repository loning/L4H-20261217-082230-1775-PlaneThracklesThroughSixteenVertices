import CoordinateSector
import TwoRayRegionSides

open Set SmoothCrossings ContinuousLinearMap Metric
open scoped Topology

namespace ThrackleGeometry

open Classical in
/-- The two outgoing arcs determine complementary Jordan regions. A third
arc enters the region corresponding to its tangent sector. -/
theorem outgoing_arc_jordan_sector (f g k : ℝ → Plane) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hk : ContDiff ℝ 1 k)
    (hfi : InjOn f (Icc 0 a)) (hgi : InjOn g (Icc 0 b))
    (hfg : f 0 = g 0) (hkf : k 0 = f 0)
    (hf₀ : deriv f 0 ≠ 0) (hg₀ : deriv g 0 ≠ 0) (hk₀ : deriv k 0 ≠ 0)
    (htrans : ∀ d : ℝ, deriv f 0 ≠ d • deriv g 0)
    (hfk : crossingDet (deriv f 0) (deriv k 0) ≠ 0)
    (hkg : crossingDet (deriv k 0) (deriv g 0) ≠ 0)
    (K : Set Plane) (hK : IsClosed K) (hK₀ : f 0 ∉ K)
    (J : Set Schoenflies.Plane) (hJ : Schoenflies.IsSeparating J)
    (hEq : J = euclideanHomeomorph '' (f '' Icc 0 a ∪ g '' Icc 0 b ∪ K)) :
    ∃ R L : Set Schoenflies.Plane, Schoenflies.IsRegionPair J R L ∧
      (∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        euclideanHomeomorph (normalCoordinates f (x,t)) ∈ R) ∧
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        if ccwSeparation (planeToComplex (deriv f 0)).arg (planeToComplex (deriv k 0)).arg <
          ccwSeparation (planeToComplex (deriv f 0)).arg (planeToComplex (deriv g 0)).arg
        then euclideanHomeomorph (k t) ∈ R
        else euclideanHomeomorph (k t) ∈ L := by
  obtain ⟨e,he,heq,hloc⟩ :=
    two_arcs_straighten_at_start f g a b ha hb hf hg hfi hgi hfg hg₀ htrans K hK hK₀
  have hloc' : ∀ᶠ z : Plane in 𝓝 (0,0), euclideanHomeomorph (e z) ∈ J ↔
      (0 ≤ z.1 ∧ z.2 = 0) ∨ (z.1 = 0 ∧ 0 ≤ z.2) := by
    rw [hEq]
    exact hloc.mono fun _ h => euclideanHomeomorph.injective.mem_set_image.trans h
  obtain ⟨ε,hε,hboxes⟩ := jordan_sectors_of_two_rays e he hJ hloc'
  obtain ⟨v,hv,hv₀,hderiv⟩ :=
    two_ray_chart_derivative f g k hf.contDiffAt hg.contDiffAt hk.contDiffAt hkf e he heq hg₀ htrans
  let u := deriv f 0
  let w := deriv g 0
  let d := deriv k 0
  have hdet : crossingDet u w ≠ 0 := det_ne_zero_of_transverse hg₀ htrans
  have hD := crossingDet_linear_coordinates u w v
  change v.1 • u + v.2 • w = d at hv
  rw [hv] at hD
  have hne₁ : v.1 ≠ 0 := by
    intro hn
    exact hkg (by change crossingDet d w ≠ 0 at hkg; rw [hD.2,hn,zero_mul])
  have hne₂ : v.2 ≠ 0 := by
    intro hn
    exact hfk (by change crossingDet u d ≠ 0 at hfk; rw [hD.1,hn,zero_mul])
  have hcmp := ccwSeparation_lt_iff_coordinate_sector u w d v hf₀ hg₀ hk₀ hv hdet hfk
  let N := e.symm ∘ k
  have hz₀ : N 0 = (0,0) := hv₀
  have hx : HasDerivAt (fun t => (N t).1) v.1 0 :=
    ((fst ℝ ℝ ℝ).hasStrictFDerivAt (x := N 0)).comp_hasStrictDerivAt 0 hderiv |>.hasDerivAt
  have hy : HasDerivAt (fun t => (N t).2) v.2 0 :=
    ((snd ℝ ℝ ℝ).hasStrictFDerivAt (x := N 0)).comp_hasStrictDerivAt 0 hderiv |>.hasDerivAt
  have hsign {F : ℝ → ℝ} {p : ℝ} (hF : HasDerivAt F p 0) (hzero : F 0 = 0) (hp : p ≠ 0) :
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (0 < p → 0 < F t) ∧ (p < 0 → F t < 0) := by
    have ht : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    rcases lt_or_gt_of_ne hp with hh | hh
    · have hneg := crossing_sides_of_positive_derivative hF.neg (by simp [hzero]) (neg_pos.mpr hh)
      filter_upwards [hneg.filter_mono nhdsWithin_le_nhds,ht] with t h ht'
      exact ⟨fun he => (hh.not_gt he).elim,fun _ => neg_pos.mp (h.2 ht')⟩
    · have hpos := crossing_sides_of_positive_derivative hF hzero hh
      filter_upwards [hpos.filter_mono nhdsWithin_le_nhds,ht] with t h ht'
      exact ⟨fun _ => h.2 ht',fun he => (hh.not_gt he).elim⟩
  have hsx := hsign hx (congrArg Prod.fst hz₀) hne₁
  have hsy := hsign hy (congrArg Prod.snd hz₀) hne₂
  have he₀ : e (0,0) = k 0 := by rw [heq,hkf]; simp
  have heT : k 0 ∈ e.target := he₀ ▸ e.map_source he
  have hT : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), k t ∈ e.target := by
    have h : ∀ᶠ t in 𝓝 (0 : ℝ), k t ∈ e.target :=
      hk.continuous.continuousAt (e.open_target.mem_nhds heT)
    exact h.filter_mono nhdsWithin_le_nhds
  have hN : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      N t ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε := by
    have hcont : ContinuousAt N 0 := (e.symm.continuousAt heT).comp hk.continuous.continuousAt
    have h0 : N 0 ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε := by
      rw [hz₀]
      exact ⟨⟨neg_neg_of_pos hε,hε⟩,⟨neg_neg_of_pos hε,hε⟩⟩
    have hn : ∀ᶠ t in 𝓝 (0 : ℝ), N t ∈ Ioo (-ε) ε ×ˢ Ioo (-ε) ε :=
      hcont ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds h0)
    exact hn.filter_mono nhdsWithin_le_nhds
  let Q := Ioo (0 : ℝ) ε ×ˢ Ioo (0 : ℝ) ε
  let R := (Ioo (-ε) 0 ×ˢ Ioo (-ε) ε) ∪ (Ioo (-ε) ε ×ˢ Ioo (-ε) 0)
  let E := euclideanHomeomorph ∘ (e : Plane → Plane)
  have hh : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (0 < v.1 ∧ 0 < v.2 → euclideanHomeomorph (k t) ∈ E '' Q) ∧
      (v.1 < 0 ∨ v.2 < 0 → euclideanHomeomorph (k t) ∈ E '' R) := by
    filter_upwards [hsx,hsy,hT,hN] with t htx hty htT htN
    have he' : E (N t) = euclideanHomeomorph (k t) :=
      congrArg euclideanHomeomorph (e.right_inv htT)
    constructor
    · rintro ⟨hx,hy⟩
      exact ⟨N t,⟨⟨htx.1 hx,htN.1.2⟩,hty.1 hy,htN.2.2⟩,he'⟩
    · rintro (hx | hy)
      · exact ⟨N t,Or.inl ⟨⟨htN.1.1,htx.2 hx⟩,htN.2⟩,he'⟩
      · exact ⟨N t,Or.inr ⟨htN.1,htN.2.1,hty.2 hy⟩,he'⟩
  have hneg : (¬ (0 < v.1 ∧ 0 < v.2)) ↔ v.1 < 0 ∨ v.2 < 0 := by
    rcases lt_or_gt_of_ne hne₁ with hx | hx <;>
      rcases lt_or_gt_of_ne hne₂ with hy | hy <;> simp [hx,hy,hx.not_gt,hy.not_gt]
  simp only [zero_add, zero_sub] at hboxes
  change (E '' Q ⊆ Schoenflies.inside J ∧ E '' R ⊆ Schoenflies.outside J) ∨
    (E '' Q ⊆ Schoenflies.outside J ∧ E '' R ⊆ Schoenflies.inside J) at hboxes
  let α := ccwSeparation (planeToComplex u).arg (planeToComplex d).arg <
    ccwSeparation (planeToComplex u).arg (planeToComplex w).arg
  have hchoose (U V : Set Schoenflies.Plane) (hU : E '' Q ⊆ U) (hV : E '' R ⊆ V) :
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), if α then
        euclideanHomeomorph (k t) ∈ (if 0 < crossingDet u w then U else V)
      else euclideanHomeomorph (k t) ∈ (if 0 < crossingDet u w then V else U) := by
    filter_upwards [hh] with t ht
    by_cases hs : 0 < crossingDet u w
    · rw [ite_eq_left hs] at hcmp
      by_cases hα : α
      · simp only [ite_eq_left hα,ite_eq_left hs]
        exact hU (ht.1 (hcmp.mp hα))
      · simp only [ite_eq_right hα,ite_eq_left hs]
        exact hV (ht.2 (hneg.mp (fun h => hα (hcmp.mpr h))))
    · rw [ite_eq_right hs] at hcmp
      by_cases hα : α
      · simp only [ite_eq_left hα,ite_eq_right hs]
        exact hV (ht.2 (hcmp.mp hα))
      · simp only [ite_eq_right hα,ite_eq_right hs]
        exact hU (ht.1 (by
          rcases lt_or_gt_of_ne hne₁ with hx | hx
          · exact (hα (hcmp.mpr (Or.inl hx))).elim
          rcases lt_or_gt_of_ne hne₂ with hy | hy
          · exact (hα (hcmp.mpr (Or.inr hy))).elim
          exact ⟨hx,hy⟩))
  rcases hboxes with hp | hp
  · refine ⟨_,_,?_,two_ray_first_normal_region f g hf hg e he heq hdet hε hp.1 hp.2,
      hchoose _ _ hp.1 hp.2⟩
    by_cases hs : 0 < crossingDet u w
    · rw [ite_eq_left hs,ite_eq_left hs]
      exact Or.inl ⟨rfl,rfl⟩
    · rw [ite_eq_right hs,ite_eq_right hs]
      exact Or.inr ⟨rfl,rfl⟩
  · refine ⟨_,_,?_,two_ray_first_normal_region f g hf hg e he heq hdet hε hp.1 hp.2,
      hchoose _ _ hp.1 hp.2⟩
    by_cases hs : 0 < crossingDet u w
    · rw [ite_eq_left hs,ite_eq_left hs]
      exact Or.inr ⟨rfl,rfl⟩
    · rw [ite_eq_right hs,ite_eq_right hs]
      exact Or.inl ⟨rfl,rfl⟩

#print axioms outgoing_arc_jordan_sector

end ThrackleGeometry
