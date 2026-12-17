import VertexAngles
import Mathlib.Data.Finset.Sort

open Set

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

abbrev IncidentEdge (a b : Fin m → Fin n) (v : Fin n) :=
  {i : Fin m // incident a b v i}

private noncomputable abbrev tangentOrder (h : drawing30 p a b c) (v : Fin n) :
    LinearOrder (IncidentEdge a b v) :=
  LinearOrder.lift' (fun i => outgoingAngle a c v i.1)
    (fun i j he => Subtype.ext (outgoingAngle_injective h v i.2 j.2 he))

noncomputable def vertexRotation (h : drawing30 p a b c) (v : Fin n) :
    List (IncidentEdge a b v) := by
  classical
  letI := tangentOrder h v
  exact (Finset.univ : Finset (IncidentEdge a b v)).sort
    (@LE.le _ (tangentOrder h v).toLE)

theorem vertexRotation_mem (h : drawing30 p a b c) (v : Fin n) (i : IncidentEdge a b v) :
    i ∈ vertexRotation h v := by
  simp [vertexRotation]

theorem vertexRotation_nodup (h : drawing30 p a b c) (v : Fin n) :
    (vertexRotation h v).Nodup := by
  simp [vertexRotation]

theorem vertexRotation_pairwise (h : drawing30 p a b c) (v : Fin n) :
    (vertexRotation h v).Pairwise (fun i j =>
      outgoingAngle a c v i.1 < outgoingAngle a c v j.1) := by
  have hle : (vertexRotation h v).Pairwise (fun i j =>
      outgoingAngle a c v i.1 ≤ outgoingAngle a c v j.1) := by
    classical
    letI := tangentOrder h v
    change (vertexRotation h v).Pairwise (@LE.le _ (tangentOrder h v).toLE)
    unfold vertexRotation
    exact Finset.pairwise_sort _ _
  apply (hle.and (vertexRotation_nodup h v)).imp
  intro i j hij
  exact lt_of_le_of_ne hij.1 (fun he => hij.2 (Subtype.ext
    (outgoingAngle_injective h v i.2 j.2 he)))

noncomputable def drawingRotations (h : drawing30 p a b c) : List (ℕ × List ℕ) :=
  (List.ofFn fun (v : Fin n) => (v.val, (vertexRotation h v).map (fun i => i.1.val)))

/-- A pattern on the exact author graph instance, with the rotations recorded in
order of the outgoing tangent angles at each vertex. -/
noncomputable def tangentialDrawingPattern
    (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ) :
    Thrackle.Pattern (drawingInstance a b (drawingRotations h)) :=
  drawingPattern h hgp (drawingRotations h)

#print axioms vertexRotation_pairwise
#print axioms tangentialDrawingPattern

end ThrackleGeometry
