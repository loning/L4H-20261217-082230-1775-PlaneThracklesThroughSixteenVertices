import CrossingAxisChart
import Schoenflies.CrosscutCells

open Set SmoothCrossings Metric
open scoped Topology

namespace ThrackleGeometry

/-- A smooth arc with a normal chart contributes two half-boxes to
the local complement of a Jordan curve. -/
theorem normal_chart_jordan_half_boxes {s : ℝ}
    (e : OpenPartialHomeomorph Plane Plane) (he : (s,0) ∈ e.source)
    {J : Set Schoenflies.Plane} (hJ : Schoenflies.IsSeparating J)
    (hlocal : ∀ᶠ z : Plane in 𝓝 (s,0),
      euclideanHomeomorph (e z) ∈ J ↔ z.2 = 0) :
    ∃ ε > 0, let lower := Ioo (s-ε) (s+ε) ×ˢ Ioo (-ε) 0
      let upper := Ioo (s-ε) (s+ε) ×ˢ Ioo 0 ε
      let E := euclideanHomeomorph ∘ (e : Plane → Plane)
      (E '' lower ⊆ Schoenflies.inside J ∧ E '' upper ⊆ Schoenflies.outside J) ∨
      (E '' lower ⊆ Schoenflies.outside J ∧ E '' upper ⊆ Schoenflies.inside J) := by
  obtain ⟨ε,hε,hbox⟩ := eventually_nhds_iff_ball.mp (hlocal.and (e.open_source.mem_nhds he))
  let lower := Ioo (s-ε) (s+ε) ×ˢ Ioo (-ε) (0 : ℝ)
  let upper := Ioo (s-ε) (s+ε) ×ˢ Ioo (0 : ℝ) ε
  let box := Ioo (s-ε) (s+ε) ×ˢ Ioo (-ε) ε
  let E := euclideanHomeomorph ∘ (e : Plane → Plane)
  let U := E '' box
  have hb : box = ball (s,0) ε := by
    rw [← ball_prod_same,Real.ball_eq_Ioo,Real.ball_eq_Ioo]
    simp [box]
  have hsource : box ⊆ e.source := fun z hz => (hbox z (hb ▸ hz)).2
  have hsubL : lower ⊆ box := fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.trans hε⟩
  have hsubH : upper ⊆ box := fun _ hz => ⟨hz.1,(neg_neg_of_pos hε).trans hz.2.1,hz.2.2⟩
  have hcont : ContinuousOn E box :=
    euclideanHomeomorph.continuous.comp_continuousOn (e.continuousOn.mono hsource)
  have ho : IsOpen U := by
    change IsOpen ((euclideanHomeomorph ∘ (e : Plane → Plane)) '' box)
    rw [show (euclideanHomeomorph ∘ (e : Plane → Plane)) '' box = euclideanHomeomorph '' (e '' box)
      from (image_image (euclideanHomeomorph : Plane → Schoenflies.Plane) (e : Plane → Plane) box).symm]
    exact euclideanHomeomorph.isOpenMap _ (e.isOpen_image_of_subset_source
      (isOpen_Ioo.prod isOpen_Ioo) hsource)
  have hN : U ∈ 𝓝 (E (s,0)) := ho.mem_nhds (mem_image_of_mem _ (hb.symm ▸ mem_ball_self hε))
  have hm : E (s,0) ∈ J := hlocal.self_of_nhds.mpr rfl
  have hsplit : E '' lower ∪ E '' upper = U \ J := by
    ext z
    constructor
    · rintro (⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩)
      · exact ⟨mem_image_of_mem _ (hsubL hu),fun h =>
          hu.2.2.ne ((hbox u (hb ▸ hsubL hu)).1.mp h)⟩
      · exact ⟨mem_image_of_mem _ (hsubH hu),fun h =>
          hu.2.1.ne ((hbox u (hb ▸ hsubH hu)).1.mp h).symm⟩
    · rintro ⟨⟨u,hu,rfl⟩,hn⟩
      have hne : u.2 ≠ 0 := fun he => hn ((hbox u (hb ▸ hu)).1.mpr he)
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact Or.inl (mem_image_of_mem _ ⟨hu.1,hu.2.1,hlt⟩)
      · exact Or.inr (mem_image_of_mem _ ⟨hu.1,hlt,hu.2.2⟩)
  exact ⟨ε,hε,jordan_local_regions hJ hm hN hsplit
    ((isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (hcont.mono hsubL))
    ((isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (hcont.mono hsubH))⟩

#print axioms normal_chart_jordan_half_boxes

end ThrackleGeometry
