import CutSortedRotation
import VertexRotation
import Mathlib.Data.List.OfFn

open Set

namespace ThrackleGeometry

private theorem lookup_injective_keys {K V : Type*} [BEq K] [LawfulBEq K]
    (l : List (K × V)) (h : (l.map Prod.fst).Nodup) {k : K} {v : V} (hm : (k,v) ∈ l) :
    l.lookup k = some v := by
  induction l with
  | nil => simp at hm
  | cons p l ih =>
    rcases p with ⟨k',v'⟩
    have h' := List.nodup_cons.mp (show (k' :: l.map Prod.fst).Nodup from h)
    rw [List.mem_cons] at hm
    rcases hm with hm | hm
    · cases hm
      simp
    · have hn : k ≠ k' := by
        intro he
        apply h'.1
        exact he ▸ List.mem_map.mpr ⟨(k,v),hm,rfl⟩
      have hb : (k == k') = false := beq_eq_false_iff_ne.mpr hn
      rw [List.lookup_cons,hb]
      exact ih h'.2 hm

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

theorem drawingInstance_rotAt (h : drawing30 p a b c) (v : Fin n) :
    (drawingInstance a b (drawingRotations h)).rotAt v.val =
      (vertexRotation h v).map (fun i => i.1.val) := by
  have hn : ((drawingRotations h).map Prod.fst).Nodup := by
    unfold drawingRotations
    rw [List.map_ofFn, List.nodup_ofFn]
    exact Fin.val_injective
  have hm : (v.val, (vertexRotation h v).map (fun i => i.1.val)) ∈ drawingRotations h := by
    exact List.mem_ofFn.mpr ⟨v,rfl⟩
  unfold Thrackle.Inst.rotAt
  change ((drawingRotations h).lookup v.val).getD _ = _
  rw [lookup_injective_keys _ hn hm]
  rfl

#print axioms drawingInstance_rotAt

end ThrackleGeometry
