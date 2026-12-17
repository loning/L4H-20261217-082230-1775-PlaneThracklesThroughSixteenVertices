import DrawingCornerPair
import DrawingCut

open Set SmoothCrossings

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

/-- There is one finite family of open parameter neighborhoods in which all
clockwise comparisons at the two corners are valid. -/
theorem drawing_corner_exit_neighborhoods
    (h : drawing30 p a b c) (r : Fin m)
    (e : OpenPartialHomeomorph Plane Plane)
    (hsource : ∀ t ∈ Icc (0 : ℝ) 1, (t,0) ∈ e.source)
    (heq : (e : Plane → Plane) = normalCoordinates (c r)) :
    ∃ W : Fin m → Fin n → Set ℝ, (∀ i v, IsOpen (W i v) ∧ (0 : ℝ) ∈ W i v) ∧
      ∀ i j v, incident a b v i → incident a b v j → incident a b v r →
        i ≠ r → j ≠ r →
        ccwSeparation (outgoingAngle a c v r) (outgoingAngle a c v j) <
          ccwSeparation (outgoingAngle a c v r) (outgoingAngle a c v i) →
        let s : ℝ := if a r = v then 0 else 1
        let f := fun k t => e.symm (outwardArc a c v k t)
        let up := fun k => 0 < crossingDet (deriv (c r) s) (outgoingTangent a c v k)
        ∀ x ∈ W i v, ∀ y ∈ W j v, 0 < x → 0 < y → (up i ↔ up j) →
        (f i x).2 = (f j y).2 →
        (0 < (f j y).2 → (f i x).1 < (f j y).1) ∧
        ((f j y).2 < 0 → (f j y).1 < (f i x).1) := by
  classical
  let J := {t : Fin m × Fin m × Fin n //
    incident a b t.2.2 t.1 ∧ incident a b t.2.2 t.2.1 ∧ incident a b t.2.2 r ∧
    t.1 ≠ r ∧ t.2.1 ≠ r ∧
    ccwSeparation (outgoingAngle a c t.2.2 r) (outgoingAngle a c t.2.2 t.2.1) <
      ccwSeparation (outgoingAngle a c t.2.2 r) (outgoingAngle a c t.2.2 t.1)}
  have hJ (t : J) := drawing_corner_pair_exit_order h r t.1.1 t.1.2.1 t.1.2.2
    t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 e hsource heq t.2.2.2.2.2.2
  choose U V hU hU0 hV hV0 hpair using hJ
  let W : Fin m → Fin n → Set ℝ := fun _ _ => (⋂ t : J, U t) ∩ (⋂ t : J, V t)
  refine ⟨W,fun _ _ => ⟨(isOpen_iInter_of_finite hU).inter (isOpen_iInter_of_finite hV),
    mem_iInter.mpr hU0,mem_iInter.mpr hV0⟩,?_⟩
  dsimp only
  intro i j v hi hj hr hir hjr ha x hx y hy hxp hyp hs he
  let t : J := ⟨(i,j,v),hi,hj,hr,hir,hjr,ha⟩
  exact hpair t x (mem_iInter.mp hx.1 t) y (mem_iInter.mp hy.2 t) hxp hyp hs he

#print axioms drawing_corner_exit_neighborhoods

end ThrackleGeometry
