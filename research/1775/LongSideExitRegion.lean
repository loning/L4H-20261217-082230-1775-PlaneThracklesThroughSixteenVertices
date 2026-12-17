import CutInsideRegion

open Set SmoothCrossings Schoenflies Metric
open scoped Topology

namespace ThrackleGeometry

private theorem local_exterior_region
    {C J W V U I O : Set Schoenflies.Plane} {z : Schoenflies.Plane}
    (hJ : IsSeparating J) (hz : z ∈ J) (hN : U ∈ 𝓝 z)
    (hLocal : U \ J = U \ C) (hSplit : I ∪ O = U \ C)
    (hI : IsPreconnected I) (hO : IsPreconnected O)
    (hW : I ⊆ W) (hIn : I.Nonempty)
    (hPair : IsRegionPair J W V) :
    O ⊆ V := by
  have hSplitJ : I ∪ O = U \ J := hSplit.trans hLocal.symm
  have hd := hPair.disjoint
  rcases jordan_local_regions hJ hz hN hSplitJ hI hO with hh | hh <;>
    rcases hPair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hh.2
  · obtain ⟨x,hx⟩ := hIn
    exact (disjoint_left.mp hd (hW hx) (hh.1 hx)).elim
  · obtain ⟨x,hx⟩ := hIn
    exact (disjoint_left.mp hd (hW hx) (hh.1 hx)).elim
  · exact hh.2

/-- A long side is locally a straight boundary in the chart. The exterior
half-neighborhood of an interior point of the chosen boundary arc belongs
to the region selected by that arc. -/
theorem longSide_exit_region
    {w δ : ℝ} (hδ : 0 < δ)
    (e : OpenPartialHomeomorph SmoothCrossings.Plane SmoothCrossings.Plane) (hQ : cutRectangleWithCaps w δ ⊆ e.source)
    {z : SmoothCrossings.Plane} (hx : z.1 ∈ Ioo (-w) (1+w)) (hy : z.2 = δ ∨ z.2 = -δ)
    {J W V : Set Schoenflies.Plane}
    (hJ : IsSeparating J) (hWV : IsRegionPair J W V)
    (hW : euclideanHomeomorph '' (e '' cutRectangleInteriorWithCaps w δ) ⊆ W)
    (hLocal : ∀ᶠ v in 𝓝 (euclideanHomeomorph (e z)),
      v ∈ J ↔ v ∈ euclideanHomeomorph '' frontier (e '' cutRectangleWithCaps w δ)) :
    ∀ᶠ v in 𝓝 (euclideanHomeomorph (e z)),
      v ∉ euclideanHomeomorph '' (e '' cutRectangleWithCaps w δ) → v ∈ V := by
  let Q := cutRectangleWithCaps w δ
  let Q₀ := cutRectangleInteriorWithCaps w δ
  let E := euclideanHomeomorph ∘ (e : SmoothCrossings.Plane → SmoothCrossings.Plane)
  let C := euclideanHomeomorph '' frontier (e '' Q)
  have hzc : z ∈ Q := ⟨Ioo_subset_Icc_self hx, by rcases hy with hy | hy <;> rw [hy] <;> constructor <;> linarith⟩
  have hze := hQ hzc
  have hzn : z ∉ Q₀ := by
    intro hz
    rcases hy with hy | hy
    · exact hz.2.2.ne hy
    · exact hz.2.1.ne hy.symm
  have hfront : C = E '' (Q \ Q₀) := by
    rw [show C = euclideanHomeomorph '' frontier (e '' Q) from rfl,chart_cutRectangle_frontier e hQ,
      cutRectangle_frontier,image_image]
    rfl
  have hzC : E z ∈ C := hfront.symm ▸ mem_image_of_mem E ⟨hzc,hzn⟩
  have hzJ : E z ∈ J := hLocal.self_of_nhds.mpr hzC
  have hloc : ∀ᶠ v : SmoothCrossings.Plane in 𝓝 z,
      (E v ∈ J ↔ E v ∈ C) ∧ v ∈ e.source ∧ v.1 ∈ Ioo (-w) (1+w) ∧
        (if 0 < z.2 then -δ < v.2 else v.2 < δ) := by
    have hE : ContinuousAt E z := euclideanHomeomorph.continuous.continuousAt.comp (e.continuousAt hze)
    have hxN : ∀ᶠ v : SmoothCrossings.Plane in 𝓝 z, v.1 ∈ Ioo (-w) (1+w) :=
      continuous_fst.continuousAt (Ioo_mem_nhds hx.1 hx.2)
    have hyN : ∀ᶠ v : SmoothCrossings.Plane in 𝓝 z, if 0 < z.2 then -δ < v.2 else v.2 < δ := by
      rcases hy with hy | hy
      · simp only [hy, hδ, ite_true]
        exact continuous_snd.continuousAt (Ioi_mem_nhds (by linarith))
      · simp only [hy, not_lt.mpr (neg_nonpos.mpr hδ.le), ite_false]
        exact continuous_snd.continuousAt (Iio_mem_nhds (by linarith))
    filter_upwards [hE hLocal,e.open_source.mem_nhds hze,hxN,hyN] with v hv hS hx' hy'
    exact ⟨hv,hS,hx',hy'⟩
  obtain ⟨ε,hε,he⟩ := eventually_nhds_iff_ball.mp hloc
  let B := ball z ε
  let lower := Ioo (z.1-ε) (z.1+ε) ×ˢ Ioo (z.2-ε) z.2
  let upper := Ioo (z.1-ε) (z.1+ε) ×ˢ Ioo z.2 (z.2+ε)
  have hB : B = Ioo (z.1-ε) (z.1+ε) ×ˢ Ioo (z.2-ε) (z.2+ε) := by
    change ball (z.1,z.2) ε = _
    rw [← ball_prod_same,Real.ball_eq_Ioo,Real.ball_eq_Ioo]
  have hbOpen : IsOpen B := isOpen_ball
  have hbTarget : B ⊆ e.source := fun _ hv => (he _ hv).2.1
  have hEcont : ContinuousOn E B := euclideanHomeomorph.continuous.comp_continuousOn (e.continuousOn.mono hbTarget)
  let U := E '' B
  have hU : IsOpen U := by
    rw [show U = euclideanHomeomorph '' (e '' B) from (image_image (euclideanHomeomorph : P30 → Schoenflies.Plane) (e : P30 → P30) B).symm]
    exact euclideanHomeomorph.isOpenMap _ (e.isOpen_image_of_subset_source hbOpen hbTarget)
  have hUN : U ∈ 𝓝 (E z) := hU.mem_nhds (mem_image_of_mem _ (mem_ball_self hε))
  have hSub₁ : lower ⊆ B := by
    rw [hB]
    exact fun _ hv => ⟨hv.1,hv.2.1,hv.2.2.trans (by linarith)⟩
  have hSub₂ : upper ⊆ B := by
    rw [hB]
    exact fun _ hv => ⟨hv.1,(by linarith [hv.2.1]),hv.2.2⟩
  have hConn₁ : IsPreconnected (E '' lower) :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image E (hEcont.mono hSub₁)
  have hConn₂ : IsPreconnected (E '' upper) :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image E (hEcont.mono hSub₂)
  have hn₁ : (E '' lower).Nonempty := by
    refine ⟨E (z.1,z.2-ε/2),mem_image_of_mem _ ?_⟩
    exact ⟨⟨by dsimp; linarith,by dsimp; linarith⟩,⟨by dsimp; linarith,by dsimp; linarith⟩⟩
  have hn₂ : (E '' upper).Nonempty := by
    refine ⟨E (z.1,z.2+ε/2),mem_image_of_mem _ ?_⟩
    exact ⟨⟨by dsimp; linarith,by dsimp; linarith⟩,⟨by dsimp; linarith,by dsimp; linarith⟩⟩
  have hE_mem (S : Set SmoothCrossings.Plane) (hS : S ⊆ e.source) {v : SmoothCrossings.Plane} (hv : v ∈ e.source) :
      E v ∈ E '' S ↔ v ∈ S := by
    constructor
    · rintro ⟨u,hu,he⟩
      have he' := e.injOn (hS hu) hv (euclideanHomeomorph.injective he)
      exact he' ▸ hu
    · exact fun hv => mem_image_of_mem _ hv
  have hC_mem {v : SmoothCrossings.Plane} (hv : v ∈ B) : E v ∈ C ↔ v.2 = z.2 := by
    rw [hfront,hE_mem _ (sdiff_subset.trans hQ) (hbTarget hv)]
    have hh := (he _ hv).2.2
    rcases hy with hy | hy
    · simp only [hy,hδ,ite_true] at hh
      constructor
      · rintro ⟨h,hn⟩
        by_contra hne
        exact hn ⟨hh.1,hh.2,lt_of_le_of_ne h.2.2 (fun he => hne (he.trans hy.symm))⟩
      · intro he
        refine ⟨⟨Ioo_subset_Icc_self hh.1, hh.2.le, ?_⟩,?_⟩
        · linarith [he,hy]
        · exact fun hn => hn.2.2.ne (he.trans hy)
    · simp only [hy,not_lt.mpr (neg_nonpos.mpr hδ.le),ite_false] at hh
      constructor
      · rintro ⟨h,hn⟩
        by_contra hne
        exact hn ⟨hh.1,lt_of_le_of_ne h.2.1 (Ne.symm (fun h => hne (h.trans hy.symm))),hh.2⟩
      · intro he
        refine ⟨⟨Ioo_subset_Icc_self hh.1,?_,hh.2.le⟩,?_⟩
        · linarith [he,hy]
        · exact fun hn => hn.2.1.ne (he.trans hy).symm
  have hSame : U \ J = U \ C := by
    ext v
    constructor
    · rintro ⟨⟨q,hq,rfl⟩,hn⟩
      exact ⟨mem_image_of_mem _ hq,fun h => hn ((he _ hq).1.mpr h)⟩
    · rintro ⟨⟨q,hq,rfl⟩,hn⟩
      exact ⟨mem_image_of_mem _ hq,fun h => hn ((he _ hq).1.mp h)⟩
  have hSplit : E '' lower ∪ E '' upper = U \ C := by
    ext v
    constructor
    · rintro (⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩)
      · exact ⟨mem_image_of_mem _ (hSub₁ hq),fun h => hq.2.2.ne ((hC_mem (hSub₁ hq)).mp h)⟩
      · exact ⟨mem_image_of_mem _ (hSub₂ hq),fun h => hq.2.1.ne ((hC_mem (hSub₂ hq)).mp h).symm⟩
    · rintro ⟨⟨q,hq,rfl⟩,hn⟩
      have hn' : q.2 ≠ z.2 := fun ht => hn ((hC_mem hq).mpr ht)
      rcases lt_or_gt_of_ne hn' with hh | hh
      · have hqb := hB ▸ hq
        exact Or.inl (mem_image_of_mem _ ⟨hqb.1,hqb.2.1,hh⟩)
      · have hqb := hB ▸ hq
        exact Or.inr (mem_image_of_mem _ ⟨hqb.1,hh,hqb.2.2⟩)
  filter_upwards [hUN] with v hv hvout
  obtain ⟨q,hq,rfl⟩ := hv
  have hh := (he _ hq).2.2
  have hqb := hB ▸ hq
  have hnot : q ∉ Q := fun h => hvout ⟨e q,mem_image_of_mem _ h,rfl⟩
  rcases hy with hy | hy
  · have sub : E '' lower ⊆ W := by
      rintro _ ⟨u,hu,rfl⟩
      have hh := (he _ (hSub₁ hu)).2.2
      simp only [hy,hδ,ite_true] at hh
      exact hW ⟨e u,mem_image_of_mem _ ⟨hh.1,hh.2,hu.2.2.trans_eq hy⟩,rfl⟩
    have hvV := local_exterior_region hJ hzJ hUN hSame hSplit hConn₁ hConn₂ sub hn₁ hWV
    simp only [hy,hδ,ite_true] at hh
    have hlt : z.2 < q.2 := by
      by_contra hn
      exact hnot ⟨Ioo_subset_Icc_self hh.1,hh.2.le,(le_of_not_gt hn).trans_eq hy⟩
    exact hvV (mem_image_of_mem _ ⟨hqb.1,hlt,hqb.2.2⟩)
  · have sub : E '' upper ⊆ W := by
      rintro _ ⟨u,hu,rfl⟩
      have hh := (he _ (hSub₂ hu)).2.2
      simp only [hy, not_lt.mpr (neg_nonpos.mpr hδ.le), ite_false] at hh
      exact hW ⟨e u,mem_image_of_mem _ ⟨hh.1,hy.symm.trans_lt hu.2.1,hh.2⟩,rfl⟩
    have hvV := local_exterior_region hJ hzJ hUN hSame (union_comm _ _ |>.trans hSplit) hConn₂ hConn₁ sub hn₂ hWV
    simp only [hy, not_lt.mpr (neg_nonpos.mpr hδ.le), ite_false] at hh
    have hlt : q.2 < z.2 := by
      by_contra hn
      exact hnot ⟨Ioo_subset_Icc_self hh.1,hy.symm.trans_le (le_of_not_gt hn),hh.2.le⟩
    exact hvV (mem_image_of_mem _ ⟨hqb.1,hqb.2.1,hlt⟩)

#print axioms longSide_exit_region

end ThrackleGeometry
