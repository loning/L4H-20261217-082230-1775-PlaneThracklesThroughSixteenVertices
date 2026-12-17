import DrawingCut
import DrawingExitPlace

open Set SmoothCrossings Thrackle

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

theorem outwardParameter_interior (v : Fin n) (i : Fin m) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    outwardParameter a v i t ∈ Ioo (0 : ℝ) 1 := by
  by_cases h : a i = v
  · simpa only [outwardParameter, ite_eq_left h] using ht
  · exact ⟨by rw [outwardParameter, ite_eq_right h]; linarith [ht.2],
      by rw [outwardParameter, ite_eq_right h]; linarith [ht.1]⟩

theorem exterior_crossing_parameter_independent (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ)
    {r i j : Fin m} (hind : independent a b i r) (v : Fin n) {x y : ℝ}
    (hx : x ∈ Ioo 0 (meeting h i r).1) (hy : y ∈ Ioo (meeting h i r).1 1)
    (hexterior : (meeting h i j).1 ∉ Icc x y) :
    meetsLeg (tangentialDrawingPattern h hgp) r.val i.val v.val j.val = true ↔
      outwardParameter a v i (meeting h i j).1 < (if a i = v then x else 1-y) := by
  have htouch : (drawingInstance a b (drawingRotations h)).touches r.val i.val = false :=
    Bool.eq_false_iff.mpr fun ht => (drawingInstance_touches _ i r).mp ht hind
  unfold meetsLeg tangentialDrawingPattern
  simp only [htouch, Bool.false_or, instance_tail, Fin.val_inj]
  by_cases hv : a i = v
  · rw [outwardParameter, ite_eq_left hv, ite_eq_left hv, ite_eq_left hv.symm,
      drawingPattern_order]
    constructor
    · intro hlt
      by_contra hn
      exact hexterior ⟨le_of_not_gt hn, hlt.le.trans hy.1.le⟩
    · exact fun hlt => hlt.trans hx.2
  · rw [outwardParameter, ite_eq_right hv, ite_eq_right hv, ite_eq_right (Ne.symm hv),
      drawingPattern_order]
    constructor
    · intro hlt
      by_contra hn
      exact hexterior ⟨hx.2.le.trans hlt.le, by linarith [le_of_not_gt hn]⟩
    · intro hlt
      linarith [hy.1]

theorem exterior_crossing_parameter_adjacent (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ)
    {r i j : Fin m} {u v : Fin n}
    (hi : incident a b u i) (hr : incident a b u r) (hv : incident a b v i) (huv : u ≠ v)
    {x : ℝ} (hexterior : outwardParameter a u i (meeting h i j).1 ∉ Icc 0 x)
    (hparam : (meeting h i j).1 ∈ Icc (0 : ℝ) 1) :
    meetsLeg (tangentialDrawingPattern h hgp) r.val i.val v.val j.val = true ↔
      outwardParameter a v i (meeting h i j).1 < 1-x := by
  have htouch : (drawingInstance a b (drawingRotations h)).touches r.val i.val = true := by
    simp only [Inst.touches, instance_tail, instance_head, Bool.or_eq_true, beq_iff_eq, Fin.val_inj]
    rcases hi with hh | hh <;> rcases hr with hk | hk <;> simp [hh,hk]
  have hex : x < outwardParameter a u i (meeting h i j).1 := by
    exact lt_of_not_ge (fun h => hexterior ⟨(outwardParameter_maps u i hparam).1,h⟩)
  have hsum (t : ℝ) : outwardParameter a v i t + outwardParameter a u i t = 1 := by
    rcases hi with hu | hu <;> rcases hv with hv | hv
    · exact (huv (hu.symm.trans hv)).elim
    · simp [outwardParameter, hu, huv]
    · simp [outwardParameter, hv, Ne.symm huv]
    · exact (huv (hu.symm.trans hv)).elim
  simp only [meetsLeg, tangentialDrawingPattern, htouch, Bool.true_or]
  exact ⟨fun _ => by linarith [hsum (meeting h i j).1], fun _ => trivial⟩

#print axioms exterior_crossing_parameter_independent
#print axioms exterior_crossing_parameter_adjacent

end ThrackleGeometry
