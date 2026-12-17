import NoTripleThrackle
import ThrackleGeometry
import TransverseBox
import ThrackleFormula.Edges

open Set SmoothCrossings

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

noncomputable def meeting (h : drawing30 p a b c) (i j : Fin m) : Plane :=
  if hij : i ≠ j then Classical.choose (h.2.2.2.2 i j hij).1 else (0,0)

theorem meeting_spec (h : drawing30 p a b c) {i j : Fin m} (hij : i ≠ j) :
    (meeting h i j).1 ∈ Icc 0 1 ∧ (meeting h i j).2 ∈ Icc 0 1 ∧
      c i (meeting h i j).1 = c j (meeting h i j).2 := by
  simpa [meeting,hij] using (Classical.choose_spec (h.2.2.2.2 i j hij).1).1

theorem meeting_unique (h : drawing30 p a b c) {i j : Fin m} (hij : i ≠ j) (z : Plane)
    (hz₁ : z.1 ∈ Icc 0 1) (hz₂ : z.2 ∈ Icc 0 1) (heq : c i z.1 = c j z.2) :
    z = meeting h i j := by
  simpa [meeting,hij] using (Classical.choose_spec (h.2.2.2.2 i j hij).1).2 z ⟨hz₁,hz₂,heq⟩

theorem meeting_swap (h : drawing30 p a b c) {i j : Fin m} (hij : i ≠ j) :
    meeting h j i = (meeting h i j).swap := by
  obtain ⟨hi,hj,he⟩ := meeting_spec h hij
  exact (meeting_unique h hij.symm _ hj hi he.symm).symm

theorem meeting_interior (h : drawing30 p a b c) {i j : Fin m}
    (hij : i ≠ j) (hi : independent a b i j) :
    (meeting h i j).1 ∈ Ioo 0 1 ∧ (meeting h i j).2 ∈ Ioo 0 1 := by
  obtain ⟨z,hz₁,hz₂,he⟩ := (independent_edges_meet_interior h hij hi).exists
  have eq := meeting_unique h hij z (Ioo_subset_Icc_self hz₁) (Ioo_subset_Icc_self hz₂) he
  exact eq ▸ ⟨hz₁,hz₂⟩

theorem meeting_parameters_ne (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ)
    {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (dij : independent a b i j) (dik : independent a b i k) :
    (meeting h i j).1 ≠ (meeting h i k).1 := by
  intro heq
  obtain ⟨hx,hy⟩ := meeting_interior h hij dij
  obtain ⟨_,hz⟩ := meeting_interior h hik dik
  exact hgp i (Finset.mem_univ _) j (Finset.mem_univ _) k (Finset.mem_univ _)
    hij hik hjk _ hx _ hy _ hz (meeting_spec h hij).2.2 (heq ▸ (meeting_spec h hik).2.2)

def crossingDet (u v : Plane) : ℝ := u.1 * v.2 - u.2 * v.1

noncomputable def crossingSign (h : drawing30 p a b c) (i j : Fin m) : ℤ :=
  if 0 < crossingDet (deriv (c i) (meeting h i j).1)
      (deriv (c j) (meeting h i j).2) then 1 else -1

theorem crossingSign_cases (h : drawing30 p a b c) (i j : Fin m) :
    crossingSign h i j = 1 ∨ crossingSign h i j = -1 := by
  unfold crossingSign
  split <;> simp

theorem crossingSign_swap (h : drawing30 p a b c) {i j : Fin m} (hij : i ≠ j) :
    crossingSign h j i = -crossingSign h i j := by
  obtain ⟨hi,hj,he⟩ := meeting_spec h hij
  have hn := (h.2.2.2.1 j).2.2.2.2.1 _ hj
  have ht := (h.2.2.2.2 i j hij).2 _ hi _ hj he
  let u := deriv (c i) (meeting h i j).1
  let v := deriv (c j) (meeting h i j).2
  have hdet : crossingDet u v ≠ 0 := det_ne_zero_of_transverse hn ht
  have hneg : crossingDet v u = -crossingDet u v := by unfold crossingDet; ring
  unfold crossingSign
  rw [meeting_swap h hij]
  change (if 0 < crossingDet v u then (1 : ℤ) else -1) =
    -(if 0 < crossingDet u v then (1 : ℤ) else -1)
  rw [hneg]
  rcases lt_trichotomy (crossingDet u v) 0 with hlt | hz | hgt
  · simp [hlt, not_lt.mpr hlt.le]
  · exact (hdet hz).elim
  · simp [hgt, not_lt.mpr hgt.le]

def drawingInstance (a b : Fin m → Fin n) (rot : List (ℕ × List ℕ)) : Thrackle.Inst :=
  ⟨n, Array.ofFn (fun i => ((a i).val,(b i).val)), rot⟩

@[simp] theorem drawingInstance_m (rot : List (ℕ × List ℕ)) :
    (drawingInstance a b rot).m = m := by simp [drawingInstance,Thrackle.Inst.m]

theorem drawingInstance_indep ( rot : List (ℕ × List ℕ)) (i j : Fin m) :
    (drawingInstance a b rot).indep i.val j.val = true ↔ i ≠ j ∧ independent a b i j := by
  have geta (k : Fin m) :
      (drawingInstance a b rot).tail k.val = (a k).val := by
    simp [drawingInstance, Thrackle.Inst.tail, k.isLt]
  have getb (k : Fin m) :
      (drawingInstance a b rot).head k.val = (b k).val := by
    simp [drawingInstance, Thrackle.Inst.head, k.isLt]
  simp only [Thrackle.Inst.indep, Thrackle.Inst.isAt, geta, getb, Bool.and_eq_true,
    bne_iff_ne, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, Fin.val_ne_iff, independent]
  grind

#print axioms meeting_parameters_ne
#print axioms crossingSign_swap
#print axioms drawingInstance_indep

end ThrackleGeometry
