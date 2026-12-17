import ExteriorK2Term

open Set SmoothCrossings

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

/-- Between differently attached exterior legs, the only meeting is
the interior transverse crossing of distinct independent edges. -/
theorem exterior_legs_intersect_iff
    (h : drawing30 p a b c) {r : Fin m} {l k : DrawingLeg a b r} {w δ : ℝ}
    {e : OpenPartialHomeomorph Plane Plane} (x : CutLegExit l c w δ e) (y : CutLegExit k c w δ e)
    (hcover : c r '' Icc 0 1 ⊆ e '' cutRectangleInteriorWithCaps w δ)
    (hoff : ∀ i j, i ≠ r → j ≠ r → i ≠ j → independent a b i j →
      c i (meeting h i j).1 ∉ e '' cutRectangleWithCaps w δ)
    (hv : l.vertex ≠ k.vertex) {s t : ℝ}
    (hs : s ∈ Icc 0 x.parameter) (ht : t ∈ Icc 0 y.parameter) :
    outwardArc a c l.vertex l.edge s = outwardArc a c k.vertex k.edge t ↔
      l.edge ≠ k.edge ∧ independent a b l.edge k.edge ∧ s ∈ Ioo 0 x.parameter ∧ t ∈ Ioo 0 y.parameter ∧
        s = outwardParameter a l.vertex l.edge (meeting h l.edge k.edge).1 ∧
        t = outwardParameter a k.vertex k.edge (meeting h k.edge l.edge).1 := by
  constructor
  · intro heq
    have hne : l.edge ≠ k.edge := by
      intro he
      exact disjoint_left.mp (x.disjoint_same_edge h y hcover he hv)
        (mem_image_of_mem _ hs) ⟨t,ht,heq.symm⟩
    rcases x.meeting_cases h y hne hs ht heq with he | ⟨hi,hse,hte⟩
    · exact (hv he.1).elim
    have hm := meeting_interior h hne hi
    have hms : 0 < s := by rw [hse]; exact (outwardParameter_interior l.vertex l.edge hm.1).1
    have hmt : 0 < t := by
      rw [hte,meeting_swap h hne]
      exact (outwardParameter_interior k.vertex k.edge hm.2).1
    have hnot : outwardArc a c l.vertex l.edge s ∉ e '' cutRectangleWithCaps w δ := by
      rw [hse,outwardArc_at_meeting h]
      exact hoff _ _ l.edge_ne_cut k.edge_ne_cut hne hi
    have hsl : s < x.parameter := lt_of_le_of_ne hs.2 (fun he => hnot ((x.closedCut _ hs).mpr he))
    have htl : t < y.parameter := lt_of_le_of_ne ht.2 (fun he => hnot (heq.symm ▸ (y.closedCut _ ht).mpr he))
    exact ⟨hne,hi,⟨hms,hsl⟩,⟨hmt,htl⟩,hse,hte⟩
  · rintro ⟨hne,_,_,_,hse,hte⟩
    rw [hse,hte,outwardArc_at_meeting h,outwardArc_at_meeting h,meeting_swap h hne]
    exact (meeting_spec h hne).2.2

#print axioms exterior_legs_intersect_iff

end ThrackleGeometry
