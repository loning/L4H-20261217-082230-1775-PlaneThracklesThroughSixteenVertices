import LongSideExitRegion

open Set SmoothCrossings Schoenflies
open scoped Topology

namespace ThrackleGeometry

open Classical in
/-- For an exit on a long side, the selected boundary arc determines
the region reached immediately outside the cut. -/
theorem exterior_region_at_exit {w δ : ℝ} (hδ : 0 < δ)
    (e : OpenPartialHomeomorph P30 P30) (hQ : cutRectangleWithCaps w δ ⊆ e.source)
    {z : P30} (hx : z.1 ∈ Ioo (-w) (1+w)) (hy : z.2 = δ ∨ z.2 = -δ)
    {C P A B W V : Set Schoenflies.Plane} {p q : Schoenflies.Plane}
    (hC : C = euclideanHomeomorph '' frontier (e '' cutRectangleWithCaps w δ))
    (hAB : IsCutPair C p q A B) (hP : IsClosed P) (hPC : P ∩ C ⊆ {p,q})
    (hJ : IsSeparating (A ∪ P)) (hWV : IsRegionPair (A ∪ P) W V)
    (hW : euclideanHomeomorph '' (e '' cutRectangleInteriorWithCaps w δ) ⊆ W)
    (hother : C \ A ⊆ W)
    (hzC : euclideanHomeomorph (e z) ∈ C)
    (hzp : euclideanHomeomorph (e z) ≠ p) (hzq : euclideanHomeomorph (e z) ≠ q) :
    ∀ᶠ v in 𝓝 (euclideanHomeomorph (e z)),
      v ∉ euclideanHomeomorph '' (e '' cutRectangleWithCaps w δ) →
        if euclideanHomeomorph (e z) ∈ A then v ∈ V else v ∈ W := by
  classical
  by_cases hz : euclideanHomeomorph (e z) ∈ A
  · have hzP : euclideanHomeomorph (e z) ∉ P := by
      intro h
      exact (mem_insert_iff.mp (hPC ⟨h,hzC⟩)).elim hzp hzq
    have hzB : euclideanHomeomorph (e z) ∉ B := by
      intro h
      have hh := hAB.inter_eq ▸ (show euclideanHomeomorph (e z) ∈ A ∩ B from ⟨hz,h⟩)
      exact (mem_insert_iff.mp hh).elim hzp hzq
    have hN : ∀ᶠ v in 𝓝 (euclideanHomeomorph (e z)), v ∈ A ∪ P ↔ v ∈ C := by
      have hb : Bᶜ ∈ 𝓝 (euclideanHomeomorph (e z)) :=
        hAB.snd.isArc.isClosed.isOpen_compl.mem_nhds hzB
      have hp : Pᶜ ∈ 𝓝 (euclideanHomeomorph (e z)) := hP.isOpen_compl.mem_nhds hzP
      filter_upwards [hb,hp] with v hb hp
      rw [← hAB.union_eq]
      exact ⟨fun h => Or.inl (h.resolve_right hp),fun h => Or.inl (h.resolve_right hb)⟩
    have hN' : ∀ᶠ v in 𝓝 (euclideanHomeomorph (e z)),
        v ∈ A ∪ P ↔ v ∈ euclideanHomeomorph '' frontier (e '' cutRectangleWithCaps w δ) := hC ▸ hN
    filter_upwards [longSide_exit_region hδ e hQ hx hy hJ hWV hW hN'] with v hv hmiss
    rw [ite_eq_left hz]
    exact hv hmiss
  · have hw : euclideanHomeomorph (e z) ∈ W := hother ⟨hzC,hz⟩
    filter_upwards [(hWV.left.isOpen hJ).mem_nhds hw] with v hv _
    rwa [ite_eq_right hz]

#print axioms exterior_region_at_exit

end ThrackleGeometry
