import PatternData

open Set

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

private noncomputable def edgeSign (h : drawing30 p a b c) (i j : ℕ) : ℤ :=
  if hi : i < m then
    if hj : j < m then crossingSign h ⟨i,hi⟩ ⟨j,hj⟩ else 1
  else 1

private noncomputable def crossingLt (h : drawing30 p a b c) (i j k : ℕ) : Bool :=
  if hi : i < m then
    if hj : j < m then
      if hk : k < m then decide ((meeting h ⟨i,hi⟩ ⟨j,hj⟩).1 <
        (meeting h ⟨i,hi⟩ ⟨k,hk⟩).1)
      else false
    else false
  else false

private theorem edgeSign_apply (h : drawing30 p a b c) (i j : Fin m) :
    edgeSign h i.val j.val = crossingSign h i j := by
  simp [edgeSign, i.isLt, j.isLt]

private theorem crossingLt_apply (h : drawing30 p a b c) (i j k : Fin m) :
    crossingLt h i.val j.val k.val = true ↔ (meeting h i j).1 < (meeting h i k).1 := by
  simp [crossingLt, i.isLt, j.isLt, k.isLt]

/-- Extract the signs and linear crossing orders used in the author's pattern.
The supplied rotations are the graph instance's vertex data. -/
noncomputable def drawingPattern (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ)
    (rot : List (ℕ × List ℕ)) : Thrackle.Pattern (drawingInstance a b rot) := by
  let G := drawingInstance a b rot
  have bound {i : ℕ} (hi : i < G.m) : i < m := by simpa [G] using hi
  have hind (i j : Fin m) (hi : G.indep i.val j.val = true) :
      i ≠ j ∧ independent a b i j :=
    (drawingInstance_indep rot i j).mp hi
  refine Thrackle.Pattern.ofEdges (edgeSign h) (crossingLt h) ?_ ?_ ?_ ?_ ?_
  · intro i j hi hj _
    let e : Fin m := ⟨i,bound hi⟩
    let f : Fin m := ⟨j,bound hj⟩
    rw [show edgeSign h i j = crossingSign h e f from edgeSign_apply h e f]
    exact crossingSign_cases h e f
  · intro i j hi hj hij
    let e : Fin m := ⟨i,bound hi⟩
    let f : Fin m := ⟨j,bound hj⟩
    rw [show edgeSign h j i = crossingSign h f e from edgeSign_apply h f e,
      show edgeSign h i j = crossingSign h e f from edgeSign_apply h e f]
    exact crossingSign_swap h (hind e f hij).1
  · intro i j k l hi hj hk hl _ _ _ hjk hkl
    let e : Fin m := ⟨i,bound hi⟩
    let f : Fin m := ⟨j,bound hj⟩
    let g : Fin m := ⟨k,bound hk⟩
    let w : Fin m := ⟨l,bound hl⟩
    exact (crossingLt_apply h e f w).mpr
      (((crossingLt_apply h e f g).mp hjk).trans ((crossingLt_apply h e g w).mp hkl))
  · intro i j k hi hj hk hij hik hjk
    let e : Fin m := ⟨i,bound hi⟩
    let f : Fin m := ⟨j,bound hj⟩
    let g : Fin m := ⟨k,bound hk⟩
    obtain ⟨hef,hef'⟩ := hind e f hij
    obtain ⟨heg,heg'⟩ := hind e g hik
    have hfg : f ≠ g := fun h => hjk (congrArg Fin.val h)
    obtain hlt | hgt := lt_or_gt_of_ne (meeting_parameters_ne h hgp hef heg hfg hef' heg')
    · exact Or.inl ((crossingLt_apply h e f g).mpr hlt)
    · exact Or.inr ((crossingLt_apply h e g f).mpr hgt)
  · intro i j k hi hj hk _ _ hlt
    let e : Fin m := ⟨i,bound hi⟩
    let f : Fin m := ⟨j,bound hj⟩
    let g : Fin m := ⟨k,bound hk⟩
    apply Bool.eq_false_iff.mpr
    exact fun hgt => lt_asymm ((crossingLt_apply h e f g).mp hlt)
      ((crossingLt_apply h e g f).mp hgt)

theorem drawingPattern_sign (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ)
    (rot : List (ℕ × List ℕ)) (i j : Fin m) :
    (drawingPattern h hgp rot).sgn i.val j.val = crossingSign h i j := by
  rw [drawingPattern, Thrackle.Pattern.ofEdges_sgn]
  · exact edgeSign_apply h i j
  · simpa only [drawingInstance_m] using i.isLt
  · simpa only [drawingInstance_m] using j.isLt

theorem drawingPattern_order (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ)
    (rot : List (ℕ × List ℕ)) (i j k : Fin m) :
    (drawingPattern h hgp rot).lt i.val j.val k.val = true ↔
      (meeting h i j).1 < (meeting h i k).1 := by
  rw [drawingPattern, Thrackle.Pattern.ofEdges_lt]
  · exact crossingLt_apply h i j k
  · simpa only [drawingInstance_m] using i.isLt
  · simpa only [drawingInstance_m] using j.isLt
  · simpa only [drawingInstance_m] using k.isLt

#print axioms drawingPattern
#print axioms drawingPattern_sign
#print axioms drawingPattern_order

end ThrackleGeometry
