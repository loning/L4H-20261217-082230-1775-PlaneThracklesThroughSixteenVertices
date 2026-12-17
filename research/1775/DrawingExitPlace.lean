import CutPositionTolerance
import DrawingColouring

open Set SmoothCrossings Thrackle

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

theorem drawingInstance_touches (rot : List (ℕ × List ℕ)) (i r : Fin m) :
    (drawingInstance a b rot).touches r.val i.val = true ↔ ¬ independent a b i r := by
  classical
  simp only [Inst.touches, instance_tail, instance_head, independent, Bool.or_eq_true,
    beq_iff_eq, Fin.val_inj]
  tauto

theorem drawingInstance_commonEnd (h : drawing30 p a b c)
    (rot : List (ℕ × List ℕ)) {i r : Fin m} {v : Fin n} (hir : i ≠ r)
    (hi : incident a b v i) (hr : incident a b v r) :
    (drawingInstance a b rot).commonEnd r.val i.val = v.val := by
  rw [Inst.commonEnd, instance_tail, instance_head, instance_tail, instance_head]
  simp only [Bool.or_eq_true, beq_iff_eq, Fin.val_inj]
  by_cases htail : a i = a r ∨ a i = b r
  · rw [ite_eq_left htail]
    have hmatch := congrArg Prod.fst (meeting_of_shared_vertex h hir (v := a i) (Or.inl rfl) (htail.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm)))
    rw [meeting_of_shared_vertex h hir hi hr] at hmatch
    by_cases he : a i = v
    · exact congrArg Fin.val he
    · norm_num [outwardParameter,he] at hmatch
  · rw [ite_eq_right htail]
    rcases hi with hi | hi
    · rw [hi] at htail
      exact (htail (hr.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm))).elim
    · rw [hi]

theorem drawingPattern_place_independent (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ)
    {i r : Fin m} (hind : independent a b i r) (v : Fin n) :
    place (tangentialDrawingPattern h hgp) r.val i.val v.val =
      (if (v = a i) = (crossingSign h i r = 1) then .left else .right) := by
  have ht : (drawingInstance a b (drawingRotations h)).touches r.val i.val = false := Bool.eq_false_iff.mpr (fun ht => (drawingInstance_touches _ i r).mp ht hind)
  rw [place, tangentialDrawingPattern, ht, ite_eq_right Bool.false_ne_true, instance_tail, drawingPattern_sign]
  simp only [Fin.val_inj]

theorem drawingPattern_place_corner (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ)
    {i r : Fin m} {u : Fin n} (hir : i ≠ r)
    (hi : incident a b u i) (hr : incident a b u r) (v : Fin n) :
    place (tangentialDrawingPattern h hgp) r.val i.val v.val =
      (if a r = u then .cornerX else .cornerY) := by
  have ht : (drawingInstance a b (drawingRotations h)).touches r.val i.val = true := by
    rw [drawingInstance_touches]
    intro hind
    rcases hi with hi | hi <;> rcases hr with hr | hr
    · exact hind.1 (hi.trans hr.symm)
    · exact hind.2.1 (hi.trans hr.symm)
    · exact hind.2.2.1 (hi.trans hr.symm)
    · exact hind.2.2.2 (hi.trans hr.symm)
  rw [place, tangentialDrawingPattern, ht, ite_eq_left rfl, drawingInstance_commonEnd h _ hir hi hr, instance_tail]
  simp only [Fin.val_inj, eq_comm]

#print axioms drawingPattern_place_corner
#print axioms drawingPattern_place_independent

end ThrackleGeometry
