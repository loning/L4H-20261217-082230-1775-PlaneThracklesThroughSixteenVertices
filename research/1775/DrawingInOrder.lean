import RotatedTriple

open Set SmoothCrossings Thrackle

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

/-- Translate the paper's list test into the angular interval at its vertex. -/
theorem drawing_inOrder_ccw (h : drawing30 p a b c) (v : Fin n) (i j l k : ℕ)
    (hOrder : let L := (drawingInstance a b (drawingRotations h)).rotAt v.val
      inOrder (L.drop k ++ L.take k) i j l = true) :
    ∃ x y z : IncidentEdge a b v, x.1.val = i ∧ y.1.val = j ∧ z.1.val = l ∧
      x.1 ≠ y.1 ∧ y.1 ≠ z.1 ∧ x.1 ≠ z.1 ∧
      ccwSeparation (outgoingAngle a c v x.1) (outgoingAngle a c v y.1) <
        ccwSeparation (outgoingAngle a c v x) (outgoingAngle a c v z.1) := by
  let L := vertexRotation h v
  let R := L.drop k ++ L.take k
  let lab (e : IncidentEdge a b v) := e.1.val
  change inOrder (((drawingInstance a b (drawingRotations h)).rotAt v.val).drop k ++
    ((drawingInstance a b (drawingRotations h)).rotAt v.val).take k) i j l = true at hOrder
  rw [drawingInstance_rotAt h v] at hOrder
  simp only [← List.map_drop, ← List.map_take, ← List.map_append] at hOrder
  change inOrder (R.map lab) i j l = true at hOrder
  simp only [inOrder, Bool.and_eq_true, decide_eq_true_eq, List.length_map] at hOrder
  obtain ⟨⟨hij,hjl⟩,hl⟩ := hOrder
  have hi := hij.trans (hjl.trans hl)
  have hj := hjl.trans hl
  let x := R[(R.map lab).idxOf i]
  let y := R[(R.map lab).idxOf j]
  let z := R[(R.map lab).idxOf l]
  have hlabel (t : ℕ) (ht : (R.map lab).idxOf t < R.length) :
      lab R[(R.map lab).idxOf t] = t := by
    have h := List.getElem_idxOf (show (R.map lab).idxOf t < (R.map lab).length from by simpa)
    simpa only [List.getElem_map] using h
  have ha : x.1.val = i := hlabel i hi
  have hb : y.1.val = j := hlabel j hj
  have hc : z.1.val = l := hlabel l hl
  refine ⟨x,y,z,ha,hb,hc,?_,?_,?_,?_⟩
  · intro he
    exact hij.ne (congrArg (R.map lab).idxOf (ha.symm.trans ((congrArg Fin.val he).trans hb)))
  · intro he
    exact hjl.ne (congrArg (R.map lab).idxOf (hb.symm.trans ((congrArg Fin.val he).trans hc)))
  · intro he
    exact (hij.trans hjl).ne (congrArg (R.map lab).idxOf (ha.symm.trans ((congrArg Fin.val he).trans hc)))
  exact ccw_of_rotated_sorted_getElem (fun q : IncidentEdge a b v => outgoingAngle a c v q.1)
    (vertexRotation_pairwise h v) (fun _ _ => Complex.arg_mem_Ioc _) k _ _ _ hi hj hl hij hjl

#print axioms drawing_inOrder_ccw

end ThrackleGeometry
