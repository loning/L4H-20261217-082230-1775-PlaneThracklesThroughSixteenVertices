import DrawingCutInside
import JoinExteriorLegs

open Set SmoothCrossings Schoenflies

namespace ThrackleGeometry

/-- If an exterior crosscut meets a separating curve only at its ends,
joining it to a boundary arc gives a Jordan curve. Label its exterior-side
region by the selected boundary arc. -/
theorem exterior_crosscut_region
    {C P A : Set Schoenflies.Plane} {p q : Schoenflies.Plane}
    (hC : IsSeparating C) (hA : IsArcBetween A p q) (hP : IsArcBetween P p q)
    (hAC : A ⊆ C) (hPC : P ∩ C ⊆ {p,q})
    (hPi : Disjoint P (Schoenflies.inside C)) :
    ∃ W V : Set Schoenflies.Plane, IsSeparating (A ∪ P) ∧
      IsRegionPair (A ∪ P) W V ∧ Schoenflies.inside C ⊆ W ∧
      V ⊆ outside C \ P ∧ closure V ∩ C = A ∧ C \ A ⊆ W := by
  have hJ : IsSeparating (A ∪ P) :=
    jordan_curve_theorem (isJordanCurve_union hA hP (fun z hzA hzP =>
      mem_insert_iff.mp (hPC ⟨hzP,hAC hzA⟩)))
  have hd : Disjoint (Schoenflies.inside C) (A ∪ P) := by
    rw [disjoint_left]
    rintro z hz (hzA | hzP)
    · exact inside_subset_compl hz (hAC hzA)
    · exact disjoint_left.mp hPi hzP hz
  obtain ⟨W,V,hWV,hW⟩ := hJ.exists_isRegionPair_subset
    hC.isConnected_inside.isPreconnected hC.isConnected_inside.nonempty hd
  have hinter : (A ∪ P) ∩ C = A := by
    refine Subset.antisymm ?_ (fun z hz => ⟨Or.inl hz,hAC hz⟩)
    rintro z ⟨hz | hz, hzC⟩
    · exact hz
    · rcases mem_insert_iff.mp (hPC ⟨hz,hzC⟩) with rfl | rfl
      · exact hA.left_mem
      · exact hA.right_mem
  refine ⟨W,V,hJ,hWV,hW,
    cell_subset_region_diff hC hJ (Or.inr ⟨rfl,rfl⟩) hWV hW subset_union_right,?_,?_⟩
  · rw [closure_cell_inter_curve hC hJ (IsRegionOf.inside C) hWV hW,hinter]
  · intro z hz
    have hh : z ∈ C \ (A ∪ P) := by
      refine ⟨hz.1,fun h => hz.2 ?_⟩
      exact hinter ▸ ⟨h,hz.1⟩
    exact hC.absorption hJ (IsRegionOf.inside C) hWV.left hW hh

#print axioms exterior_crosscut_region

end ThrackleGeometry
