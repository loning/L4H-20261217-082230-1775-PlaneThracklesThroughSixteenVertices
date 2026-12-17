import ThirdLegRegion

open Set SmoothCrossings Thrackle

namespace ThrackleGeometry

/-- A triple read in a rotation of a list sorted by principal angles
has increasing counterclockwise distances from its first entry. -/
theorem ccw_of_rotated_sorted_getElem {X : Type*} {L : List X} (f : X → ℝ)
    (hL : L.Pairwise fun x y => f x < f y)
    (hm : ∀ x ∈ L, f x ∈ Ioc (-Real.pi) Real.pi)
    (k i j l : ℕ) (hi : i < (L.drop k ++ L.take k).length)
    (hj : j < (L.drop k ++ L.take k).length)
    (hl : l < (L.drop k ++ L.take k).length) (hij : i < j) (hjl : j < l) :
    ccwSeparation (f (L.drop k ++ L.take k)[i]) (f (L.drop k ++ L.take k)[j]) <
      ccwSeparation (f (L.drop k ++ L.take k)[i]) (f (L.drop k ++ L.take k)[l]) := by
  let R := L.drop k ++ L.take k
  let d := (L.drop k).length
  have hlt (a b : ℕ) (ha : a < d) (hb : b < d) (hab : a < b) :
      f (R[a]'(ha.trans_le (by simp [R,d]))) < f (R[b]'(hb.trans_le (by simp [R,d]))) := by
    rw [List.getElem_append_left ha, List.getElem_append_left hb]
    exact List.pairwise_iff_getElem.mp (hL.drop (i := k)) a b ha hb hab
  have hgt (a b : ℕ) (ha : a < R.length) (hb : b < R.length) (hda : d ≤ a) (hab : a < b) :
      f R[a] < f R[b] := by
    have hdb : d ≤ b := hda.trans hab.le
    rw [List.getElem_append_right hda, List.getElem_append_right hdb]
    apply List.pairwise_iff_getElem.mp (hL.take (i := k))
    omega
  have hwrap (a b : ℕ) (ha : a < R.length) (hb : b < R.length) (had : a < d) (hdb : d ≤ b) :
      f R[b] < f R[a] := by
    rw [List.getElem_append_left had,List.getElem_append_right hdb,
      List.getElem_drop,List.getElem_take]
    apply List.pairwise_iff_getElem.mp hL
    have hlen : b - d < (L.take k).length := by
      have hh : R.length = d + (L.take k).length := by simp [R,d]
      omega
    have hr := List.length_take (l := L) (i := k)
    omega
  let A := f R[i]
  let B := f R[j]
  let C := f R[l]
  change ccwSeparation A B < ccwSeparation A C
  have hmem (p : ℕ) (hp : p < R.length) : f R[p] ∈ Ioc (-Real.pi) Real.pi := by
    apply hm
    have h := List.getElem_mem (l := R) hp
    rw [List.mem_append] at h
    exact h.elim List.mem_of_mem_drop List.mem_of_mem_take
  have hB : B ∈ Ioc (-Real.pi) Real.pi := hmem j hj
  have hC : C ∈ Ioc (-Real.pi) Real.pi := hmem l hl
  by_cases hd : l < d
  · have hAB : A < B := hlt i j (hij.trans (hjl.trans hd)) (hjl.trans hd) hij
    have hBC : B < C := hlt j l (hjl.trans hd) hd hjl
    simp only [ccwSeparation,ite_eq_right hAB.not_gt,ite_eq_right (hAB.trans hBC).not_gt]
    linarith
  · by_cases hjd : j < d
    · have hAB : A < B := hlt i j (hij.trans hjd) hjd hij
      have hCA : C < A := hwrap i l hi hl (hij.trans hjd) (le_of_not_gt hd)
      simp only [ccwSeparation,ite_eq_right hAB.not_gt,ite_eq_left hCA]
      linarith [hB.2,hC.1]
    · by_cases hid : i < d
      · have hBA : B < A := hwrap i j hi hj hid (le_of_not_gt hjd)
        have hCA : C < A := hwrap i l hi hl hid (le_of_not_gt hd)
        have hBC : B < C := hgt j l hj hl (le_of_not_gt hjd) hjl
        simp only [ccwSeparation,ite_eq_left hBA,ite_eq_left hCA]
        linarith
      · have hAB : A < B := hgt i j hi hj (le_of_not_gt hid) hij
        have hBC : B < C := hgt j l hj hl (le_of_not_gt hjd) hjl
        simp only [ccwSeparation,ite_eq_right hAB.not_gt,ite_eq_right (hAB.trans hBC).not_gt]
        linarith

#print axioms ccw_of_rotated_sorted_getElem

end ThrackleGeometry
