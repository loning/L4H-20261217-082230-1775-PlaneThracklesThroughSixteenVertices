import ExteriorLegMeet

open Set SmoothCrossings Thrackle

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

/-- The tangent in the direction from the attached vertex towards the cut,
or in the opposite direction when the crosscut enters the vertex. -/
noncomputable def orientedLegTangent (towardCut : Bool) (f : ℝ → Plane) (s : ℝ) : Plane :=
  if towardCut then deriv f s else -deriv f s

theorem outwardArc_at_meeting (h : drawing30 p a b c) (i j : Fin m) (v : Fin n) :
    outwardArc a c v i (outwardParameter a v i (meeting h i j).1) = c i (meeting h i j).1 := by
  rw [outwardArc_eq_parameter, outwardParameter_involutive]

private theorem det_sign_flip (u v : Plane) (h : crossingDet u v ≠ 0) :
    (if 0 < crossingDet (-u) v then (1 : ℤ) else -1) =
      -(if 0 < crossingDet u v then (1 : ℤ) else -1) := by
  have he : crossingDet (-u) v = -crossingDet u v := by
    simp [crossingDet]
    ring
  rw [he]
  rcases lt_or_gt_of_ne h with hn | hp
  · simp [hn, not_lt.mpr hn.le]
  · simp [hp, not_lt.mpr hp.le]

private theorem det_sign_right_flip (u v : Plane) (h : crossingDet u v ≠ 0) :
    (if 0 < crossingDet u (-v) then (1 : ℤ) else -1) =
      -(if 0 < crossingDet u v then (1 : ℤ) else -1) := by
  have he : crossingDet u (-v) = crossingDet (-u) v := by
    simp [crossingDet]
  rw [he]
  exact det_sign_flip u v h

private theorem det_sign_double_flip (u v : Plane) :
    crossingDet (-u) (-v) = crossingDet u v := by
  simp [crossingDet]

private theorem leg_oriented_direction (rot : List (ℕ × List ℕ)) {r : Fin m}
    (l : DrawingLeg a b r) (dir : Bool) (s : ℝ) :
    orientedLegTangent dir (outwardArc a c l.vertex l.edge) s =
      if (if dir then epsOut (drawingInstance a b rot) l.edge.val l.vertex.val
        else epsIn (drawingInstance a b rot) l.edge.val l.vertex.val) = 1
      then deriv (c l.edge) (outwardParameter a l.vertex l.edge s)
      else -deriv (c l.edge) (outwardParameter a l.vertex l.edge s) := by
  rw [orientedLegTangent, outwardArc_deriv_at]
  by_cases h : a l.edge = l.vertex <;> cases dir <;>
    simp [epsOut, epsIn, instance_tail, h, Fin.val_inj, Ne.symm, Ne, eq_comm]

theorem exterior_meeting_oriented_sign (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ)
    {r : Fin m} (l k : DrawingLeg a b r) (hij : l.edge ≠ k.edge) (dirL dirK : Bool) :
    let G := drawingInstance a b (drawingRotations h)
    let α := outwardParameter a l.vertex l.edge (meeting h l.edge k.edge).1
    let β := outwardParameter a k.vertex k.edge (meeting h k.edge l.edge).1
    let u := orientedLegTangent dirL (outwardArc a c l.vertex l.edge) α
    let v := orientedLegTangent dirK (outwardArc a c k.vertex k.edge) β
    (if 0 < crossingDet u v then (1 : ℤ) else -1) =
      (if dirL then epsOut G l.edge.val l.vertex.val else epsIn G l.edge.val l.vertex.val) *
      (if dirK then epsOut G k.edge.val k.vertex.val else epsIn G k.edge.val k.vertex.val) *
      (tangentialDrawingPattern h hgp).sgn l.edge.val k.edge.val := by
  dsimp only
  let G := drawingInstance a b (drawingRotations h)
  let dL := if dirL then epsOut G l.edge.val l.vertex.val else epsIn G l.edge.val l.vertex.val
  let dK := if dirK then epsOut G k.edge.val k.vertex.val else epsIn G k.edge.val k.vertex.val
  let u := deriv (c l.edge) (meeting h l.edge k.edge).1
  let v := deriv (c k.edge) (meeting h l.edge k.edge).2
  have hsign (q : DrawingLeg a b r) (d : Bool) :
      (if d then epsOut G q.edge.val q.vertex.val else epsIn G q.edge.val q.vertex.val) = 1 ∨
      (if d then epsOut G q.edge.val q.vertex.val else epsIn G q.edge.val q.vertex.val) = -1 := by
    cases d <;> by_cases hh : q.vertex.val = G.tail q.edge.val <;> simp [epsIn,epsOut,hh]
  have hnonzero : crossingDet u v ≠ 0 := by
    obtain ⟨hs,ht,he⟩ := meeting_spec h hij
    exact det_ne_zero_of_transverse ((h.2.2.2.1 k.edge).2.2.2.2.1 _ ht)
      ((h.2.2.2.2 l.edge k.edge hij).2 _ hs _ ht he)
  rw [leg_oriented_direction (drawingRotations h), leg_oriented_direction (drawingRotations h),
    outwardParameter_involutive, outwardParameter_involutive, meeting_swap h hij]
  rw [tangentialDrawingPattern,drawingPattern_sign]
  change (if 0 < crossingDet (if dL = 1 then u else -u) (if dK = 1 then v else -v)
    then (1 : ℤ) else -1) = dL * dK * (if 0 < crossingDet u v then (1 : ℤ) else -1)
  rcases hsign l dirL with hl | hl <;> rcases hsign k dirK with hk | hk
  · simp [dL, dK, hl, hk]
  · simpa [dL,dK,hl,hk, apply_ite (fun n : ℤ => -n)] using det_sign_right_flip u v hnonzero
  · simpa [dL,dK,hl,hk, apply_ite (fun n : ℤ => -n)] using det_sign_flip u v hnonzero
  · simp [dL,dK,hl,hk,det_sign_double_flip]

#print axioms exterior_meeting_oriented_sign

end ThrackleGeometry
