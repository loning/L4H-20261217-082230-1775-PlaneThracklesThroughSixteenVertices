import ExteriorLegSign

open Set SmoothCrossings Thrackle

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

open Classical in
/-- Realize one author k2term as a signed crossing of the specified legs. -/
theorem CutLegExit.k2term_eq (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ)
    {r : Fin m} {l k : DrawingLeg a b r} {w δ : ℝ}
    {e : OpenPartialHomeomorph Plane Plane}
    (x : CutLegExit l c w δ e) (y : CutLegExit k c w δ e) (dirL dirK : Bool)
    (hl : l.edge ≠ k.edge → independent a b l.edge k.edge →
      (meetsLeg (tangentialDrawingPattern h hgp) r.val l.edge.val l.vertex.val k.edge.val = true ↔
        outwardParameter a l.vertex l.edge (meeting h l.edge k.edge).1 ∈ Ioo 0 x.parameter))
    (hk : k.edge ≠ l.edge → independent a b k.edge l.edge →
      (meetsLeg (tangentialDrawingPattern h hgp) r.val k.edge.val k.vertex.val l.edge.val = true ↔
        outwardParameter a k.vertex k.edge (meeting h k.edge l.edge).1 ∈ Ioo 0 y.parameter)) :
    let G := drawingInstance a b (drawingRotations h)
    let dL := if dirL then epsOut G l.edge.val l.vertex.val else epsIn G l.edge.val l.vertex.val
    let dK := if dirK then epsOut G k.edge.val k.vertex.val else epsIn G k.edge.val k.vertex.val
    let s := outwardParameter a l.vertex l.edge (meeting h l.edge k.edge).1
    let t := outwardParameter a k.vertex k.edge (meeting h k.edge l.edge).1
    k2term (tangentialDrawingPattern h hgp) r.val l.vertex.val k.vertex.val l.edge.val dL k.edge.val dK =
      if l.edge ≠ k.edge ∧ independent a b l.edge k.edge ∧ s ∈ Ioo 0 x.parameter ∧ t ∈ Ioo 0 y.parameter
      then (if 0 < crossingDet (orientedLegTangent dirL (outwardArc a c l.vertex l.edge) s)
          (orientedLegTangent dirK (outwardArc a c k.vertex k.edge) t) then 1 else -1)
      else 0 := by
  classical
  dsimp only
  let G := drawingInstance a b (drawingRotations h)
  let P := tangentialDrawingPattern h hgp
  let s := outwardParameter a l.vertex l.edge (meeting h l.edge k.edge).1
  let t := outwardParameter a k.vertex k.edge (meeting h k.edge l.edge).1
  have hf : (G.indep l.edge.val k.edge.val &&
      meetsLeg P r.val l.edge.val l.vertex.val k.edge.val &&
      meetsLeg P r.val k.edge.val k.vertex.val l.edge.val) = true ↔
      l.edge ≠ k.edge ∧ independent a b l.edge k.edge ∧
        s ∈ Ioo 0 x.parameter ∧ t ∈ Ioo 0 y.parameter := by
    dsimp only [G]
    simp only [Bool.and_eq_true, drawingInstance_indep]
    constructor
    · rintro ⟨⟨⟨he,hi⟩,hL⟩,hK⟩
      have hI : independent a b k.edge l.edge := ⟨hi.1.symm,hi.2.2.1.symm,hi.2.1.symm,hi.2.2.2.symm⟩
      exact ⟨he,hi,(hl he hi).mp hL,(hk he.symm hI).mp hK⟩
    · rintro ⟨he,hi,hL,hK⟩
      have hI : independent a b k.edge l.edge := ⟨hi.1.symm,hi.2.2.1.symm,hi.2.1.symm,hi.2.2.2.symm⟩
      exact ⟨⟨⟨he,hi⟩,(hl he hi).mpr hL⟩,(hk he.symm hI).mpr hK⟩
  let dL := if dirL then epsOut G l.edge.val l.vertex.val else epsIn G l.edge.val l.vertex.val
  let dK := if dirK then epsOut G k.edge.val k.vertex.val else epsIn G k.edge.val k.vertex.val
  let Q := l.edge ≠ k.edge ∧ independent a b l.edge k.edge ∧
      s ∈ Ioo 0 x.parameter ∧ t ∈ Ioo 0 y.parameter
  change (if (G.indep l.edge.val k.edge.val && meetsLeg P r.val l.edge.val l.vertex.val k.edge.val &&
        meetsLeg P r.val k.edge.val k.vertex.val l.edge.val) = true
    then dL * dK * P.sgn l.edge.val k.edge.val else 0) =
      if Q then (if 0 < crossingDet (orientedLegTangent dirL (outwardArc a c l.vertex l.edge) s)
        (orientedLegTangent dirK (outwardArc a c k.vertex k.edge) t) then 1 else -1) else 0
  by_cases hq : Q
  · rw [ite_eq_left hq, ite_eq_left (hf.mpr hq)]
    exact (exterior_meeting_oriented_sign h hgp l k hq.1 dirL dirK).symm
  · rw [ite_eq_right hq, ite_eq_right (fun ht => hq (hf.mp ht))]

#print axioms CutLegExit.k2term_eq

end ThrackleGeometry
