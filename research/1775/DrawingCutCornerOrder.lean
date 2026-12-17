import DrawingCornerNeighborhoods
import DrawingCornerRank
import DrawingCornerOppositeSides

open Set SmoothCrossings

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

/-- On a common cut, the clockwise order of the exits at either corner
agrees with the author’s rotated vertex list. The order follows the long
sides and the turn around the endpoint of the rectangle. -/
theorem drawing_cut_corner_exit_order (h : drawing30 p a b c) (r : Fin m)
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
      ∀ i j v, i ≠ r → j ≠ r → incident a b v i → incident a b v j → incident a b v r →
        let G := drawingInstance a b (drawingRotations h)
        let L := G.ccwFrom v.val r.val
        let z := e.symm (outwardArc a c v i (exit i v))
        let u := e.symm (outwardArc a c v j (exit j v))
        i.val ∈ L → j.val ∈ L → L.idxOf j.val < L.idxOf i.val →
        (z.2 = u.2 → (0 < u.2 → z.1 < u.1) ∧ (u.2 < 0 → u.1 < z.1)) ∧
        (z.2 ≠ u.2 → ¬ cornerExitOnSecondSide (decide (a r = v)) z.2 ∧
          cornerExitOnSecondSide (decide (a r = v)) u.2) := by
  classical
  let Valid (e : OpenPartialHomeomorph Plane Plane) :=
    (e : Plane → Plane) = normalCoordinates (c r) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (t,0) ∈ e.source
  have hneigh (e : OpenPartialHomeomorph Plane Plane) (he : Valid e) :=
    drawing_corner_exit_neighborhoods h r e he.2 he.1
  choose W hW hcompare using hneigh
  let V (e : OpenPartialHomeomorph Plane Plane) (i : Fin m) (v : Fin n) : Set ℝ :=
    if he : Valid e then W e he i v else univ
  have hV (e : OpenPartialHomeomorph Plane Plane)
      (he : (e : Plane → Plane) = normalCoordinates (c r))
      (hs : ∀ t ∈ Icc (0 : ℝ) 1, (t,0) ∈ e.source) (i : Fin m) (v : Fin n) :
      IsOpen (V e i v) ∧ 0 ∈ V e i v := by
    have hv : Valid e := ⟨he,hs⟩
    unfold V
    rw [dite_eq_left hv]
    exact hW e hv i v
  obtain ⟨w,δ,e,hw,hδ,he,hcentre,hQ,hJac,_,_,hcover,hO',hcross,hcap⟩ :=
    drawing_cut_neighborhood h r τ hτ hO hgO V hV
  have hv : Valid e := ⟨he,hcentre⟩
  let A := {j : Fin m × Fin n // j.1 ≠ r ∧ incident a b j.2 j.1 ∧ incident a b j.2 r}
  have hA (j : A) := hcap j.1.1 j.1.2 j.2.1 j.2.2.1 j.2.2.2
  choose x hx hxV hside hderiv hxbox hxclose hclosed hopen using hA
  let exit (i : Fin m) (v : Fin n) : ℝ :=
    if hj : i ≠ r ∧ incident a b v i ∧ incident a b v r then x ⟨(i,v),hj⟩ else 0
  have hxExit (j : A) : exit j.1.1 j.1.2 = x j := by
    dsimp [exit]
    rw [dite_eq_left j.2]
  refine ⟨w,δ,e,exit,hw,hδ,he,hQ,hJac,hcover,hO',hcross,?_,?_⟩
  · intro i v hi hvi hvr
    let j : A := ⟨(i,v),hi,hvi,hvr⟩
    dsimp only
    rw [show exit i v = x j from hxExit j]
    exact ⟨hx j,hside j,hderiv j,hxbox j,hxclose j,hclosed j,hopen j⟩
  · intro i j v hir hjr hi hj hr
    dsimp only
    intro hiL hjL hlt
    let ii : A := ⟨(i,v),hir,hi,hr⟩
    let jj : A := ⟨(j,v),hjr,hj,hr⟩
    rw [show exit i v = x ii from hxExit ii,show exit j v = x jj from hxExit jj]
    have hangle := (ccwFrom_rank_matches_separation h v r j i hr hjL hiL).mp hlt
    have hiW : x ii ∈ W e hv i v := by
      have hh := hxV ii
      change x ii ∈ V e i v at hh
      unfold V at hh
      rw [dite_eq_left hv] at hh
      exact hh
    have hjW : x jj ∈ W e hv j v := by
      have hh := hxV jj
      change x jj ∈ V e j v at hh
      unfold V at hh
      rw [dite_eq_left hv] at hh
      exact hh
    have hsi : (e.symm (outwardArc a c v i (x ii))).2 =
        (if 0 < crossingDet (deriv (c r) (if a r = v then 0 else 1))
          (outgoingTangent a c v i) then δ else -δ) := hside ii
    have hsj : (e.symm (outwardArc a c v j (x jj))).2 =
        (if 0 < crossingDet (deriv (c r) (if a r = v then 0 else 1))
          (outgoingTangent a c v j) then δ else -δ) := hside jj
    refine ⟨?_,?_⟩
    · intro hs
      have hsides := hs
      rw [hsi,hsj] at hsides
      have same :
          (0 < crossingDet (deriv (c r) (if a r = v then 0 else 1)) (outgoingTangent a c v i)) ↔
          (0 < crossingDet (deriv (c r) (if a r = v then 0 else 1)) (outgoingTangent a c v j)) := by
        constructor
        · intro h
          by_contra hn
          simp only [ite_eq_left h,ite_eq_right hn] at hsides
          linarith
        · intro h
          by_contra hn
          simp only [ite_eq_right hn,ite_eq_left h] at hsides
          linarith
      exact hcompare e hv i j v hi hj hr hir hjr hangle _ hiW _ hjW
        (hx ii).1 (hx jj).1 same hs
    · exact drawing_corner_opposite_side_order h r i j v hi hj hr hir hjr e hcentre he
        hangle hδ hsi hsj

#print axioms drawing_cut_corner_exit_order

end ThrackleGeometry
