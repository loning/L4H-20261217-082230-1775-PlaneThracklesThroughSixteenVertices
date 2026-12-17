import ExteriorK2Term
import Schoenflies.Concatenate

open Set SmoothCrossings

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

/-- Each exterior leg is a simple arc from its attached vertex to its exit. -/
theorem CutLegExit.isArcBetween (h : drawing30 p a b c) {r : Fin m} {l : DrawingLeg a b r}
    {w δ : ℝ} {e : OpenPartialHomeomorph Plane Plane} (x : CutLegExit l c w δ e)
    (hQ : cutRectangleWithCaps w δ ⊆ e.source) :
    Schoenflies.IsArcBetween
      (euclideanHomeomorph '' (outwardArc a c l.vertex l.edge '' Icc 0 x.parameter))
      (euclideanHomeomorph (p l.vertex)) (euclideanHomeomorph (e x.point)) := by
  let f (t : ℝ) := euclideanHomeomorph (outwardArc a c l.vertex l.edge (t * x.parameter))
  refine ⟨f,?_,?_,?_,?_,?_⟩
  · exact (euclideanHomeomorph.continuous.comp ((outwardArc_contDiff h l.vertex l.edge).continuous.comp
      (continuous_id.mul continuous_const))).continuousOn
  · intro s hs t ht hf
    have hparam (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : u * x.parameter ∈ Icc 0 x.parameter :=
      ⟨mul_nonneg hu.1 x.parameter_mem.1.le,
        mul_le_of_le_one_left x.parameter_mem.1.le hu.2⟩
    exact mul_right_cancel₀ x.parameter_mem.1.ne'
      (x.arc_injOn h (hparam s hs) (hparam t ht) (euclideanHomeomorph.injective hf))
  · ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      refine ⟨_,⟨t * x.parameter,⟨mul_nonneg ht.1 x.parameter_mem.1.le,
        mul_le_of_le_one_left x.parameter_mem.1.le ht.2⟩,rfl⟩,rfl⟩
    · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
      refine ⟨t / x.parameter,⟨div_nonneg ht.1 x.parameter_mem.1.le,
        (div_le_one₀ x.parameter_mem.1).mpr ht.2⟩,?_⟩
      dsimp only [f]
      rw [div_mul_cancel₀ _ x.parameter_mem.1.ne']
  · change euclideanHomeomorph (outwardArc a c l.vertex l.edge (0 * x.parameter)) = _
    rw [zero_mul,outwardArc_zero h l.incidence]
  · change euclideanHomeomorph (outwardArc a c l.vertex l.edge (1 * x.parameter)) = _
    rw [one_mul,x.exit_maps hQ]

/-- Two legs attached to the same vertex form a simple arc with both ends on
the cut boundary and with all other points outside the closed cut. -/
theorem CutLegExit.join_at_vertex (h : drawing30 p a b c) {r : Fin m}
    {l k : DrawingLeg a b r} {w δ : ℝ}
    {e : OpenPartialHomeomorph Plane Plane}
    (x : CutLegExit l c w δ e) (y : CutLegExit k c w δ e)
    (hQ : cutRectangleWithCaps w δ ⊆ e.source)
    (hij : l.edge ≠ k.edge) (hv : l.vertex = k.vertex) :
    let A := (outwardArc a c l.vertex l.edge '' Icc 0 x.parameter) ∪
      (outwardArc a c k.vertex k.edge '' Icc 0 y.parameter)
    Schoenflies.IsArcBetween (euclideanHomeomorph '' A)
      (euclideanHomeomorph (e x.point)) (euclideanHomeomorph (e y.point)) ∧
    A ∩ e '' cutRectangleWithCaps w δ = {e x.point, e y.point} := by
  dsimp only
  have hA := (x.isArcBetween h hQ).reverse
  have hB : Schoenflies.IsArcBetween
      (euclideanHomeomorph '' (outwardArc a c k.vertex k.edge '' Icc 0 y.parameter))
      (euclideanHomeomorph (p l.vertex)) (euclideanHomeomorph (e y.point)) :=
    (congrArg (fun v => euclideanHomeomorph (p v)) hv).symm ▸ y.isArcBetween h hQ
  have hs : ∀ z ∈ euclideanHomeomorph '' (outwardArc a c l.vertex l.edge '' Icc 0 x.parameter),
        z ∈ euclideanHomeomorph '' (outwardArc a c k.vertex k.edge '' Icc 0 y.parameter) →
        z = euclideanHomeomorph (p l.vertex) := by
    rintro _ ⟨_,⟨s,hs,rfl⟩,rfl⟩ ⟨_,⟨t,ht,rfl⟩,he⟩
    have hh := euclideanHomeomorph.injective he.symm
    rcases x.meeting_cases h y hij hs ht hh with ⟨_,h0,_⟩ | ⟨hind,_,_⟩
    · rw [h0, outwardArc_zero h l.incidence]
    · obtain hl | hl := l.incidence <;> obtain hk | hk := k.incidence
      · exact (hind.1 (hl.trans (hv.trans hk.symm))).elim
      · exact (hind.2.1 (hl.trans (hv.trans hk.symm))).elim
      · exact (hind.2.2.1 (hl.trans (hv.trans hk.symm))).elim
      · exact (hind.2.2.2 (hl.trans (hv.trans hk.symm))).elim
  constructor
  · rw [image_union]
    exact hA.concatenate hB hs
  · ext z
    constructor
    · rintro ⟨⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩,hcut⟩
      · have he := (x.closedCut _ ht).mp hcut
        rw [he, ← x.exit_maps hQ]
        exact mem_insert _ _
      · have he := (y.closedCut _ ht).mp hcut
        rw [he, ← y.exit_maps hQ]
        exact mem_insert_of_mem _ rfl
    · intro hz
      rcases mem_insert_iff.mp hz with rfl | hr
      · rw [x.exit_maps hQ]
        exact ⟨Or.inl (mem_image_of_mem _ ⟨x.parameter_mem.1.le,le_rfl⟩),
          (x.closedCut _ ⟨x.parameter_mem.1.le,le_rfl⟩).mpr rfl⟩
      · change z = e y.point at hr
        subst z
        rw [y.exit_maps hQ]
        exact ⟨Or.inr (mem_image_of_mem _ ⟨y.parameter_mem.1.le,le_rfl⟩),
          (y.closedCut _ ⟨y.parameter_mem.1.le,le_rfl⟩).mpr rfl⟩

#print axioms CutLegExit.join_at_vertex

end ThrackleGeometry
