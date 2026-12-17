import DrawingCornerRank
import Mathlib.Data.List.TakeDrop

open Set

namespace ThrackleGeometry

theorem drawing_ccwFrom_mem
    {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}
    (h : drawing30 p a b c) (v : Fin n) (r i : Fin m)
    (hr : incident a b v r) (hi : incident a b v i) (hne : i ≠ r) :
    i.val ∈ (drawingInstance a b (drawingRotations h)).ccwFrom v.val r.val := by
  let l := (drawingInstance a b (drawingRotations h)).rotAt v.val
  let k := l.idxOf r.val
  have hmem (j : Fin m) (hj : incident a b v j) : j.val ∈ l := by
    change j.val ∈ (drawingInstance a b (drawingRotations h)).rotAt v.val
    rw [drawingInstance_rotAt]
    exact List.mem_map.mpr ⟨⟨j,hj⟩,vertexRotation_mem h v ⟨j,hj⟩,rfl⟩
  have hk : k < l.length := List.idxOf_lt_length_iff.mpr (hmem r hr)
  have hcut : l.drop k = r.val :: l.drop (k+1) := by
    rw [List.drop_eq_getElem_cons hk, List.getElem_idxOf hk]
  have hall : i.val ∈ l.take k ++ l.drop k := by rw [List.take_append_drop]; exact hmem i hi
  rw [hcut,List.mem_append,List.mem_cons] at hall
  change i.val ∈ l.drop (k+1) ++ l.take k
  rcases hall with hh | hh | hh
  · exact List.mem_append_right _ hh
  · exact (hne (Fin.val_injective hh)).elim
  · exact List.mem_append_left _ hh

#print axioms drawing_ccwFrom_mem

end ThrackleGeometry
