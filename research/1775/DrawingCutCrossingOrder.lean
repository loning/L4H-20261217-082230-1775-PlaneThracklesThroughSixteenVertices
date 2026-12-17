import DrawingCut
import CutOrderTolerance

open Set SmoothCrossings

namespace ThrackleGeometry

/-- The common cut can be chosen so that any selection of long-side endpoints
of two independent crossing edges preserves their order along the cut edge. -/
theorem drawing_cut_crossing_endpoint_order
    {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}
    (h : drawing30 p a b c) (r : Fin m) :
    ∃ (w δ : ℝ) (e : OpenPartialHomeomorph Plane Plane),
      0 < w ∧ 0 < δ ∧ (e : Plane → Plane) = normalCoordinates (c r) ∧
      cutRectangleWithCaps w δ ⊆ e.source ∧
      c r '' Icc 0 1 ⊆ e '' cutRectangleInteriorWithCaps w δ ∧
      ∃ (tailExit headExit : Fin m → ℝ),
        (∀ i, i ≠ r → independent a b i r →
          tailExit i ∈ Ioo 0 (meeting h i r).1 ∧ headExit i ∈ Ioo (meeting h i r).1 1 ∧
          (e.symm (c i (tailExit i))).2 = (if crossingSign h i r = 1 then δ else -δ) ∧
          (e.symm (c i (headExit i))).2 = (if crossingSign h i r = 1 then -δ else δ) ∧
          (∀ t ∈ Icc (0 : ℝ) 1,
            c i t ∈ e '' cutRectangleWithCaps w δ ↔ t ∈ Icc (tailExit i) (headExit i))) ∧
        ∀ i j, i ≠ r → j ≠ r → independent a b i r → independent a b j r →
          (meeting h i r).2 < (meeting h j r).2 →
          ∀ x ∈ ({tailExit i, headExit i} : Set ℝ),
          ∀ y ∈ ({tailExit j, headExit j} : Set ℝ),
            (e.symm (c i x)).1 < (e.symm (c j y)).1 := by
  classical
  obtain ⟨τ,hτ,htol⟩ := coordinate_order_tolerance (fun i => (meeting h i r).2)
  obtain ⟨w,δ,e,hw,hδ,he,_,hQ,_,_,_,hcover,_,hcross,_⟩ :=
    drawing_cut_neighborhood h r τ hτ isOpen_univ (subset_univ _) (fun _ _ _ => univ)
    (fun _ _ _ _ _ => ⟨isOpen_univ,mem_univ _⟩)
  let J := {i : Fin m // i ≠ r ∧ independent a b i r}
  have hJ (i : J) := hcross i.1 i.2.1 i.2.2
  choose x hx y hy hxY hyY _ _ _ _ hxclose hyclose hc _ using hJ
  let tailExit (i : Fin m) := if hi : i ≠ r ∧ independent a b i r then x ⟨i,hi⟩ else 0
  let headExit (i : Fin m) := if hi : i ≠ r ∧ independent a b i r then y ⟨i,hi⟩ else 0
  have htx (i : Fin m) (hi : i ≠ r ∧ independent a b i r) : tailExit i = x ⟨i,hi⟩ := by
    dsimp [tailExit]
    rw [dite_eq_left hi]
  have hhy (i : Fin m) (hi : i ≠ r ∧ independent a b i r) : headExit i = y ⟨i,hi⟩ := by
    dsimp [headExit]
    rw [dite_eq_left hi]
  refine ⟨w,δ,e,hw,hδ,he,hQ,hcover,tailExit,headExit,?_,?_⟩
  · intro i hi hind
    let j : J := ⟨i,hi,hind⟩
    rw [htx i j.2, hhy i j.2]
    exact ⟨hx j,hy j,hxY j,hyY j,hc j⟩
  · intro i j hi hj hind jind hij t ht u hu
    let i' : J := ⟨i,hi,hind⟩
    let j' : J := ⟨j,hj,jind⟩
    apply htol i j hij
    · rw [htx i i'.2, hhy i i'.2] at ht
      rcases ht with ht | ht
      · exact ht.symm ▸ hxclose i'
      · exact ht.symm ▸ hyclose i'
    · rw [htx j j'.2, hhy j j'.2] at hu
      rcases hu with hu | hu
      · exact hu.symm ▸ hxclose j'
      · exact hu.symm ▸ hyclose j'

#print axioms drawing_cut_crossing_endpoint_order

end ThrackleGeometry
