import ExteriorLegArc

open Set SmoothCrossings Thrackle

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

theorem CutLegExit.at_vertex (h : drawing30 p a b c) {r : Fin m} {l : DrawingLeg a b r}
    {w δ : ℝ} {e : OpenPartialHomeomorph Plane Plane} (x : CutLegExit l c w δ e)
    {t : ℝ} (ht : t ∈ Icc 0 x.parameter) (v : Fin n)
    (he : outwardArc a c l.vertex l.edge t = p v) : t = 0 ∧ l.vertex = v := by
  have h0 : t = 0 := by
    by_contra hn
    have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm hn), ht.2.trans_lt x.parameter_mem.2⟩
    rw [outwardArc_eq_parameter] at he
    exact (h.2.2.2.1 l.edge).2.2.2.2.2 _ (outwardParameter_interior l.vertex l.edge ht') v he
  exact ⟨h0,h.1 ((outwardArc_zero h l.incidence).symm.trans (h0 ▸ he))⟩

theorem CutLegExit.disjoint_same_edge (h : drawing30 p a b c) {r : Fin m}
    {l k : DrawingLeg a b r} {w δ : ℝ}
    {e : OpenPartialHomeomorph Plane Plane}
    (x : CutLegExit l c w δ e) (y : CutLegExit k c w δ e)
    (hcover : c r '' Icc 0 1 ⊆ e '' cutRectangleInteriorWithCaps w δ)
    (hedge : l.edge = k.edge) (hvertex : l.vertex ≠ k.vertex) :
    Disjoint (outwardArc a c l.vertex l.edge '' Icc 0 x.parameter)
      (outwardArc a c k.vertex k.edge '' Icc 0 y.parameter) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨s,hs,hsz⟩ ⟨t,ht,htz⟩
  have hki : incident a b k.vertex l.edge := hedge.symm ▸ k.incidence
  have hyEquiv (v : ℝ) :
      outwardArc a c k.vertex k.edge v = outwardArc a c l.vertex l.edge (1-v) := by
    rw [← hedge]
    exact outwardArc_otherEnd h hki l.incidence hvertex.symm v
  have ht' : 1-t ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht.2,y.parameter_mem.2],by linarith [ht.1]⟩
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1,hs.2.trans x.parameter_mem.2.le⟩
  have he : outwardArc a c l.vertex l.edge s = outwardArc a c l.vertex l.edge (1-t) :=
    hsz.trans (htz.symm.trans (hyEquiv t))
  simp only [outwardArc_eq_parameter] at he
  have hEq : s = 1-t := outwardParameter_inj l.vertex l.edge
    ((h.2.2.2.1 l.edge).2.2.2.1 (outwardParameter_maps l.vertex l.edge hs')
      (outwardParameter_maps l.vertex l.edge ht') he)
  obtain ⟨hms,hmt,hm⟩ := meeting_spec h l.edge_ne_cut
  let q := outwardParameter a l.vertex l.edge (meeting h l.edge r).1
  have hq : q ∈ Icc (0 : ℝ) 1 := outwardParameter_maps l.vertex l.edge hms
  have hqCut : outwardArc a c l.vertex l.edge q ∈ e '' cutRectangleInteriorWithCaps w δ := by
    dsimp only [q]
    rw [outwardArc_eq_parameter, outwardParameter_involutive, hm]
    exact hcover (mem_image_of_mem _ hmt)
  by_cases hqx : q ≤ x.parameter
  · exact x.openCut q ⟨hq.1,hqx⟩ hqCut
  · have hqy : 1-q ∈ Icc 0 y.parameter :=
      ⟨by linarith [hq.2],by linarith [lt_of_not_ge hqx,hs.2,ht.2]⟩
    exact y.openCut _ hqy (by rwa [hyEquiv,sub_sub_cancel])

/-- For distinct edges, the only possible meeting of two exterior legs is
their common attached vertex or their unique transverse crossing. -/
theorem CutLegExit.meeting_cases (h : drawing30 p a b c) {r : Fin m}
    {l k : DrawingLeg a b r} {w δ : ℝ}
    {e : OpenPartialHomeomorph Plane Plane}
    (x : CutLegExit l c w δ e) (y : CutLegExit k c w δ e)
    (hij : l.edge ≠ k.edge)
    {s t : ℝ} (hs : s ∈ Icc 0 x.parameter) (ht : t ∈ Icc 0 y.parameter)
    (he : outwardArc a c l.vertex l.edge s = outwardArc a c k.vertex k.edge t) :
    (l.vertex = k.vertex ∧ s = 0 ∧ t = 0) ∨
      (independent a b l.edge k.edge ∧
        s = outwardParameter a l.vertex l.edge (meeting h l.edge k.edge).1 ∧
        t = outwardParameter a k.vertex k.edge (meeting h k.edge l.edge).1) := by
  by_cases hind : independent a b l.edge k.edge
  · right
    rw [outwardArc_eq_parameter,outwardArc_eq_parameter] at he
    have hp := meeting_unique h hij
      (outwardParameter a l.vertex l.edge s, outwardParameter a k.vertex k.edge t)
      (outwardParameter_maps l.vertex l.edge ⟨hs.1,hs.2.trans x.parameter_mem.2.le⟩)
      (outwardParameter_maps k.vertex k.edge ⟨ht.1,ht.2.trans y.parameter_mem.2.le⟩) he
    refine ⟨hind,?_,?_⟩
    · have h1 := congrArg Prod.fst hp
      change outwardParameter a l.vertex l.edge s = (meeting h l.edge k.edge).1 at h1
      rw [← h1, outwardParameter_involutive]
    · have h2 := congrArg Prod.snd hp
      change outwardParameter a k.vertex k.edge t = (meeting h l.edge k.edge).2 at h2
      rw [meeting_swap h hij]
      change t = outwardParameter a k.vertex k.edge (meeting h l.edge k.edge).2
      rw [← h2, outwardParameter_involutive]
  · left
    obtain ⟨v,hv,hv'⟩ := shared_vertex_of_not_independent hind
    have hmeet : (outwardParameter a l.vertex l.edge s,outwardParameter a k.vertex k.edge t) =
        meeting h l.edge k.edge := by
      apply meeting_unique h hij
      · exact outwardParameter_maps l.vertex l.edge ⟨hs.1,hs.2.trans x.parameter_mem.2.le⟩
      · exact outwardParameter_maps k.vertex k.edge ⟨ht.1,ht.2.trans y.parameter_mem.2.le⟩
      · simpa only [← outwardArc_eq_parameter] using he
    have hfirst := congrArg Prod.fst (hmeet.trans (meeting_of_shared_vertex h hij hv hv'))
    have hp : outwardArc a c l.vertex l.edge s = p v := by
      rw [outwardArc_eq_parameter]
      change outwardParameter a l.vertex l.edge s = outwardParameter a v l.edge 0 at hfirst
      rw [hfirst]
      exact (outwardArc_eq_parameter (a := a) (c := c) v l.edge 0).symm.trans (outwardArc_zero h hv)
    obtain ⟨hs₀,hl⟩ := x.at_vertex h hs v hp
    obtain ⟨ht₀,hk⟩ := y.at_vertex h ht v (he.symm.trans hp)
    exact ⟨hl.trans hk.symm,hs₀,ht₀⟩

#print axioms CutLegExit.disjoint_same_edge
#print axioms CutLegExit.meeting_cases

end ThrackleGeometry
