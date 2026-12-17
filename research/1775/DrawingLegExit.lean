import CutLegExit

open Set SmoothCrossings Thrackle

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

theorem independent_cut_leg_exit (l : DrawingLeg a b r)
    {w δ x y : ℝ} (hw : 0 < w)
    (e : OpenPartialHomeomorph Plane Plane) (sign : ℤ)
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (hxy : x < y)
    (hxs : (e.symm (c l.edge x)).2 = (if sign = 1 then δ else -δ))
    (hys : (e.symm (c l.edge y)).2 = (if sign = 1 then -δ else δ))
    (hxd : deriv (fun t => (e.symm (c l.edge t)).2) x ≠ 0)
    (hyd : deriv (fun t => (e.symm (c l.edge t)).2) y ≠ 0)
    (hxw : (e.symm (c l.edge x)).1 ∈ Ioo 0 1)
    (hyw : (e.symm (c l.edge y)).1 ∈ Ioo 0 1)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, c l.edge t ∈ e '' cutRectangleWithCaps w δ ↔ t ∈ Icc x y)
    (ho : ∀ t ∈ Icc (0 : ℝ) 1, c l.edge t ∈ e '' cutRectangleInteriorWithCaps w δ ↔ t ∈ Ioo x y) :
    ∃ z : CutLegExit l c w δ e,
      z.parameter = (if a l.edge = l.vertex then x else 1-y) ∧
      z.point = e.symm (c l.edge (if a l.edge = l.vertex then x else y)) := by
  by_cases hv : a l.edge = l.vertex
  · have hval : ∀ t, outwardArc a c l.vertex l.edge t = c l.edge t := by simp [outwardArc,hv]
    refine ⟨⟨x,hx,?_,?_,?_,?_,?_⟩,by rw [ite_eq_left hv],?_⟩
    · rw [hval]
      exact ⟨(neg_neg_of_pos hw).trans hxw.1, hxw.2.trans (by linarith)⟩
    · dsimp only
      rw [hval, hxs]
      split <;> simp
    · simpa only [hval] using hxd
    · intro t ht
      rw [hval, hc t ⟨ht.1,ht.2.trans hx.2.le⟩]
      constructor
      · exact fun h => le_antisymm ht.2 h.1
      · rintro rfl
        exact ⟨le_rfl,hxy.le⟩
    · intro t ht
      rw [hval, ho t ⟨ht.1,ht.2.trans hx.2.le⟩]
      exact fun ht' => ht'.1.not_ge ht.2
    · simp [CutLegExit.point,hval,hv]
  · have hval : ∀ t, outwardArc a c l.vertex l.edge t = c l.edge (1-t) := by simp [outwardArc,hv]
    have hmem (t : ℝ) (ht : t ∈ Icc 0 (1-y)) : 1 - t ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [ht.2,hy.1],by linarith [ht.1]⟩
    refine ⟨⟨1-y,⟨by linarith [hy.2],by linarith [hy.1]⟩,?_,?_,?_,?_,?_⟩,by rw [ite_eq_right hv],?_⟩
    · rw [hval,sub_sub_cancel]
      exact ⟨(neg_neg_of_pos hw).trans hyw.1, hyw.2.trans (by linarith)⟩
    · dsimp only
      rw [hval, sub_sub_cancel, hys]
      split <;> simp
    · have heq : (fun t => (e.symm (outwardArc a c l.vertex l.edge t)).2) =
          fun t => (e.symm (c l.edge (1-t))).2 := by funext t; rw [hval]
      rw [heq,deriv_comp_const_sub (f := fun t => (e.symm (c l.edge t)).2),sub_sub_cancel]
      exact neg_ne_zero.mpr hyd
    · intro t ht
      rw [hval, hc _ (hmem t ht)]
      constructor
      · intro hh
        linarith [ht.2,hh.2]
      · rintro rfl
        rw [sub_sub_cancel]
        exact ⟨hxy.le,le_rfl⟩
    · intro t ht
      rw [hval, ho _ (hmem t ht)]
      intro ht'
      linarith [ht.2,ht'.2]
    · simp [CutLegExit.point,hval,hv]

theorem adjacent_cut_leg_exit (h : drawing30 p a b c) (l : DrawingLeg a b r)
    {u : Fin n} (hu : incident a b u l.edge) (hur : incident a b u r)
    {w δ x : ℝ} (e : OpenPartialHomeomorph Plane Plane)
    (hx : x ∈ Ioo (0 : ℝ) 1)
    (hxs : (e.symm (outwardArc a c u l.edge x)).2 = δ ∨
      (e.symm (outwardArc a c u l.edge x)).2 = -δ)
    (hxd : deriv (fun t => (e.symm (outwardArc a c u l.edge t)).2) x ≠ 0)
    (hxw : (e.symm (outwardArc a c u l.edge x)).1 ∈ Ioo (-w) (1+w))
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, outwardArc a c u l.edge t ∈ e '' cutRectangleWithCaps w δ ↔ t ∈ Icc 0 x)
    (ho : ∀ t ∈ Icc (0 : ℝ) 1, outwardArc a c u l.edge t ∈ e '' cutRectangleInteriorWithCaps w δ ↔ t ∈ Ico 0 x) :
    ∃ z : CutLegExit l c w δ e,
      z.parameter = 1-x ∧ z.point = e.symm (outwardArc a c u l.edge x) := by
  have hne : l.vertex ≠ u := by
    intro he
    rcases hur with hh | hh
    · exact l.awayTail (he.trans hh.symm)
    · exact l.awayHead (he.trans hh.symm)
  have hval := outwardArc_otherEnd h l.incidence hu hne
  have hmem (t : ℝ) (ht : t ∈ Icc 0 (1-x)) : 1 - t ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht.2,hx.1],by linarith [ht.1]⟩
  refine ⟨⟨1-x,⟨by linarith [hx.2],by linarith [hx.1]⟩,?_,?_,?_,?_,?_⟩,rfl,?_⟩
  · rwa [hval,sub_sub_cancel]
  · dsimp only
    rwa [hval,sub_sub_cancel]
  · have heq : (fun t => (e.symm (outwardArc a c l.vertex l.edge t)).2) =
        fun t => (e.symm (outwardArc a c u l.edge (1-t))).2 := by funext t; rw [hval]
    rw [heq,deriv_comp_const_sub (f := fun t => (e.symm (outwardArc a c u l.edge t)).2),sub_sub_cancel]
    exact neg_ne_zero.mpr hxd
  · intro t ht
    rw [hval,hc _ (hmem t ht)]
    constructor
    · intro hh
      linarith [ht.2,hh.2]
    · rintro rfl
      rw [sub_sub_cancel]
      exact ⟨hx.1.le,le_rfl⟩
  · intro t ht
    rw [hval,ho _ (hmem t ht)]
    intro hh
    linarith [ht.2,hh.2]
  · simp [CutLegExit.point,hval]

end ThrackleGeometry
