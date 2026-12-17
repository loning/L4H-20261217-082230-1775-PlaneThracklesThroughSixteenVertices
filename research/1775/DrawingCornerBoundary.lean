import DrawingCutCornerOrder
import DrawingCCWFrom
import CutCornerBoundary

open Set SmoothCrossings

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

/-- On either end of one cut, actual boundary order agrees with the
reverse rank in the author's counterclockwise list. -/
theorem drawing_cut_corner_boundary_iff (h : drawing30 p a b c) (r : Fin m)
    (τ : ℝ) (hτ : 0 < τ) {O : Set Plane} (hO : IsOpen O)
    (hgO : c r '' Icc 0 1 ⊆ O) :
    ∃ (w δ : ℝ) (e : OpenPartialHomeomorph Plane Plane) (exit : Fin m → Fin n → ℝ),
      0 < w ∧ 0 < δ ∧ (e : Plane → Plane) = normalCoordinates (c r) ∧
      cutRectangleWithCaps w δ ⊆ e.source ∧
      (∀ z ∈ cutRectangleWithCaps w δ, 0 <
        crossingDet (fderiv ℝ e z (1,0)) (fderiv ℝ e z (0,1))) ∧
      c r '' Icc 0 1 ⊆ e '' cutRectangleInteriorWithCaps w δ ∧
      e '' cutRectangleWithCaps w δ ⊆ O ∧
      (∀ i, i ≠ r → independent a b i r →
        ∃ x ∈ Ioo 0 (meeting h i r).1, ∃ y ∈ Ioo (meeting h i r).1 1,
          (e.symm (c i x)).2 = (if crossingSign h i r = 1 then δ else -δ) ∧
          (e.symm (c i y)).2 = (if crossingSign h i r = 1 then -δ else δ) ∧
          deriv (fun t => (e.symm (c i t)).2) x ≠ 0 ∧
          deriv (fun t => (e.symm (c i t)).2) y ≠ 0 ∧
          (e.symm (c i x)).1 ∈ Ioo 0 1 ∧ (e.symm (c i y)).1 ∈ Ioo 0 1 ∧
          |(e.symm (c i x)).1 - (meeting h i r).2| < τ ∧
          |(e.symm (c i y)).1 - (meeting h i r).2| < τ ∧
          (∀ t ∈ Icc (0 : ℝ) 1, c i t ∈ e '' cutRectangleWithCaps w δ ↔ t ∈ Icc x y) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, c i t ∈ e '' cutRectangleInteriorWithCaps w δ ↔ t ∈ Ioo x y)) ∧
      (∀ i v, i ≠ r → incident a b v i → incident a b v r →
        let f := outwardArc a c v i
        let s : ℝ := if a r = v then 0 else 1
        let x := exit i v
        x ∈ Ioo (0 : ℝ) 1 ∧
        (e.symm (f x)).2 =
          (if 0 < crossingDet (deriv (c r) s) (outgoingTangent a c v i) then δ else -δ) ∧
        deriv (fun t => (e.symm (f t)).2) x ≠ 0 ∧
        (e.symm (f x)).1 ∈ Ioo (-w) (1+w) ∧
        |(e.symm (f x)).1 - s| < τ ∧
        (∀ t ∈ Icc (0 : ℝ) 1, f t ∈ e '' cutRectangleWithCaps w δ ↔ t ∈ Icc 0 x) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, f t ∈ e '' cutRectangleInteriorWithCaps w δ ↔ t ∈ Ico 0 x)) ∧
      ∀ i j v, i ≠ j → i ≠ r → j ≠ r →
        incident a b v i → incident a b v j → incident a b v r →
        let L := (drawingInstance a b (drawingRotations h)).ccwFrom v.val r.val
        let z := e.symm (outwardArc a c v i (exit i v))
        let u := e.symm (outwardArc a c v j (exit j v))
        cornerExitBefore (decide (a r = v)) z u ↔ L.idxOf j.val < L.idxOf i.val := by
  obtain ⟨w,δ,e,exit,hw,hδ,he,hQ,hJac,hcover,hO',hcross,hcap,horder⟩ := drawing_cut_corner_exit_order h r τ hτ hO hgO
  refine ⟨w,δ,e,exit,hw,hδ,he,hQ,hJac,hcover,hO',hcross,hcap,?_⟩
  intro i j v hij hir hjr hi hj hr
  dsimp only
  let L := (drawingInstance a b (drawingRotations h)).ccwFrom v.val r.val
  let z := e.symm (outwardArc a c v i (exit i v))
  let u := e.symm (outwardArc a c v j (exit j v))
  have hiL : i.val ∈ L := drawing_ccwFrom_mem h v r i hr hi hir
  have hjL : j.val ∈ L := drawing_ccwFrom_mem h v r j hr hj hjr
  have hnz (k : Fin m) (hkr : k ≠ r) (hk : incident a b v k) :
      (e.symm (outwardArc a c v k (exit k v))).2 ≠ 0 := by
    have hs := (hcap k v hkr hk hr).2.1
    rw [hs]
    by_cases hp : 0 < crossingDet (deriv (c r) (if a r = v then 0 else 1))
        (outgoingTangent a c v k)
    · simpa only [ite_eq_left hp] using hδ.ne'
    · simpa only [ite_eq_right hp] using (neg_neg_of_pos hδ).ne
  have hforward (i j : Fin m) (hir : i ≠ r) (hjr : j ≠ r)
      (hi : incident a b v i) (hj : incident a b v j)
      (hiL : i.val ∈ L) (hjL : j.val ∈ L) (hij : L.idxOf j.val < L.idxOf i.val) :
      cornerExitBefore (decide (a r = v))
        (e.symm (outwardArc a c v i (exit i v)))
        (e.symm (outwardArc a c v j (exit j v))) := by
    obtain ⟨hs,hd⟩ := horder i j v hir hjr hi hj hr hiL hjL hij
    exact cornerExitBefore_of_side_comparisons _ (hnz j hjr hj) hs hd
  refine ⟨fun h => ?_, hforward i j hir hjr hi hj hiL hjL⟩
  rcases lt_trichotomy (L.idxOf j.val) (L.idxOf i.val) with hlt | heq | hgt
  · exact hlt
  · have hj' := List.idxOf_lt_length_iff.mpr hjL
    have hi' := List.idxOf_lt_length_iff.mpr hiL
    have hEq : (⟨L.idxOf j.val,hj'⟩ : Fin L.length) = ⟨L.idxOf i.val,hi'⟩ := Fin.ext heq
    have hval := congrArg (fun t : Fin L.length => L[t.val]) hEq
    have hsame : j.val = i.val :=
      (List.getElem_idxOf hj').symm.trans (hval.trans (List.getElem_idxOf hi'))
    exact (hij (Fin.val_injective hsame.symm)).elim
  · exact (cornerExitBefore_asymm _ h (hforward j i hjr hir hj hi hjL hiL hgt)).elim

#print axioms drawing_cut_corner_boundary_iff

end ThrackleGeometry
