import NormalChartHalfBoxes

open Set SmoothCrossings Metric
open scoped Topology

namespace ThrackleGeometry

/-- The positive quadrant and the complementary sector of a two-ray
chart lie in different regions of the Jordan curve. -/
theorem jordan_sectors_of_two_rays {z : Plane}
    (e : OpenPartialHomeomorph Plane Plane) (he : z ∈ e.source)
    {J : Set Schoenflies.Plane} (hJ : Schoenflies.IsSeparating J)
    (hlocal : ∀ᶠ u : Plane in 𝓝 z, euclideanHomeomorph (e u) ∈ J ↔
      (z.1 ≤ u.1 ∧ u.2 = z.2) ∨ (u.1 = z.1 ∧ z.2 ≤ u.2)) :
    ∃ ε > 0, let Q := Ioo z.1 (z.1+ε) ×ˢ Ioo z.2 (z.2+ε)
      let R := (Ioo (z.1-ε) z.1 ×ˢ Ioo (z.2-ε) (z.2+ε)) ∪
        (Ioo (z.1-ε) (z.1+ε) ×ˢ Ioo (z.2-ε) z.2)
      let E := euclideanHomeomorph ∘ (e : Plane → Plane)
      (E '' Q ⊆ Schoenflies.inside J ∧ E '' R ⊆ Schoenflies.outside J) ∨
      (E '' Q ⊆ Schoenflies.outside J ∧ E '' R ⊆ Schoenflies.inside J) := by
  obtain ⟨ε,hε,hbox⟩ := eventually_nhds_iff_ball.mp
    (hlocal.and (e.open_source.mem_nhds he))
  let B := Ioo (z.1-ε) (z.1+ε) ×ˢ Ioo (z.2-ε) (z.2+ε)
  let Q := Ioo z.1 (z.1+ε) ×ˢ Ioo z.2 (z.2+ε)
  let L := Ioo (z.1-ε) z.1 ×ˢ Ioo (z.2-ε) (z.2+ε)
  let D := Ioo (z.1-ε) (z.1+ε) ×ˢ Ioo (z.2-ε) z.2
  let R := L ∪ D
  let E := euclideanHomeomorph ∘ (e : Plane → Plane)
  have hB : B = ball z ε := by
    change _ = ball (z.1,z.2) ε
    rw [← ball_prod_same,Real.ball_eq_Ioo,Real.ball_eq_Ioo]
  have hsrc : B ⊆ e.source := fun w hw => (hbox w (hB ▸ hw)).2
  have hQ : Q ⊆ B := fun w hw =>
    ⟨⟨by linarith [hw.1.1],hw.1.2⟩,by linarith [hw.2.1],hw.2.2⟩
  have hL : L ⊆ B := fun w hw => ⟨⟨hw.1.1,by linarith [hw.1.2]⟩,hw.2⟩
  have hD : D ⊆ B := fun w hw => ⟨hw.1,hw.2.1,by linarith [hw.2.2]⟩
  have hR := union_subset hL hD
  have hcont : ContinuousOn E B :=
    euclideanHomeomorph.continuous.comp_continuousOn (e.continuousOn.mono hsrc)
  have hConnR : IsPreconnected R := by
    let p : Plane := (z.1-ε/2,z.2-ε/2)
    have hpl : p ∈ L := by refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> dsimp [p] <;> linarith
    have hpd : p ∈ D := by refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> dsimp [p] <;> linarith
    exact IsPreconnected.union p hpl hpd (isPreconnected_Ioo.prod isPreconnected_Ioo)
      (isPreconnected_Ioo.prod isPreconnected_Ioo)
  let U := E '' B
  have hU : IsOpen U := by
    change IsOpen (E '' B)
    rw [show E '' B = euclideanHomeomorph '' (e '' B) from
      (image_image (euclideanHomeomorph : Plane → Schoenflies.Plane) (e : Plane → Plane) B).symm]
    exact euclideanHomeomorph.isOpenMap _ (e.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) hsrc)
  have hUz : U ∈ 𝓝 (E z) := hU.mem_nhds (mem_image_of_mem _ (hB.symm ▸ mem_ball_self hε))
  have hzJ : E z ∈ J := hlocal.self_of_nhds.mpr (Or.inl ⟨le_rfl,rfl⟩)
  have hSplit : E '' Q ∪ E '' R = U \ J := by
    ext w
    constructor
    · rintro (⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩)
      · refine ⟨mem_image_of_mem _ (hQ hu),fun hn => ?_⟩
        rcases (hbox u (hB ▸ hQ hu)).1.mp hn with h | h
        · exact hu.2.1.ne' h.2
        · exact hu.1.1.ne' h.1
      · refine ⟨mem_image_of_mem _ (hR hu),fun hn => ?_⟩
        rcases (hbox u (hB ▸ hR hu)).1.mp hn with h | h <;> rcases hu with hu | hu
        · exact hu.1.2.not_ge h.1
        · exact hu.2.2.ne h.2
        · exact hu.1.2.ne h.1
        · exact hu.2.2.not_ge h.2
    · rintro ⟨⟨u,hu,rfl⟩,hn⟩
      have hmiss := fun h => hn ((hbox u (hB ▸ hu)).1.mpr h)
      by_cases hx : u.1 < z.1
      · exact Or.inr (mem_image_of_mem _ (Or.inl ⟨⟨hu.1.1,hx⟩,hu.2⟩))
      by_cases hy : u.2 < z.2
      · exact Or.inr (mem_image_of_mem _ (Or.inr ⟨hu.1,hu.2.1,hy⟩))
      have hp : z.1 < u.1 := lt_of_le_of_ne (le_of_not_gt hx)
        (fun h => hmiss (Or.inr ⟨h.symm,le_of_not_gt hy⟩))
      have hq : z.2 < u.2 := lt_of_le_of_ne (le_of_not_gt hy)
        (fun h => hmiss (Or.inl ⟨le_of_not_gt hx,h.symm⟩))
      exact Or.inl (mem_image_of_mem _ ⟨⟨hp,hu.1.2⟩,hq,hu.2.2⟩)
  exact ⟨ε,hε,jordan_local_regions hJ hzJ hUz hSplit
    ((isPreconnected_Ioo.prod isPreconnected_Ioo).image E (hcont.mono hQ))
    (hConnR.image E (hcont.mono hR))⟩

#print axioms jordan_sectors_of_two_rays

end ThrackleGeometry
