import DrawingColouring

open Set Thrackle

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

theorem sideBetween_drawing (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ)
    (rot : List (ℕ × List ℕ)) {u : Fin n} {i j r e k : Fin m} {P Q : Pt}
    (hP : AdmittedPoint a b u i j r e P) (hQ : AdmittedPoint a b u i j r e Q)
    (hek : e ≠ k) (hk : independent a b e k) :
    sideBetween (drawingPattern h hgp rot) e.val P k.val Q = true ↔
      (meeting h e k).1 ∈ Ioo (drawingPointParameter h e P) (drawingPointParameter h e Q) := by
  let g := drawingPattern h hgp rot
  let x := (meeting h e k).1
  have hx : x ∈ Ioo 0 1 := (meeting_interior h hek hk).1
  have hL : (match P with
      | .tail => true
      | .head => false
      | .cross f => g.lt e.val f k.val) = true ↔ drawingPointParameter h e P < x := by
    cases hP with
    | tail => simp [drawingPointParameter, hx.1]
    | head => simp [drawingPointParameter, not_lt_of_ge hx.2.le]
    | cross f => rw [drawingPointParameter_cross]; exact drawingPattern_order h hgp rot e f k
  have hR : (match Q with
      | .tail => false
      | .head => true
      | .cross f => g.lt e.val k.val f) = true ↔ x < drawingPointParameter h e Q := by
    cases hQ with
    | tail => simp [drawingPointParameter, not_lt_of_ge hx.1.le]
    | head => simp [drawingPointParameter, hx.2]
    | cross f => rw [drawingPointParameter_cross]; exact drawingPattern_order h hgp rot e k f
  rw [Thrackle.sideBetween.eq_def, Bool.and_eq_true]
  apply and_congr
  · cases P <;> exact hL
  · cases Q <;> exact hR

theorem meetsSide_base (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ)
    (rot : List (ℕ × List ℕ)) (u : Fin n) (i j r e : Fin m) :
    meetsSide (drawingPattern h hgp rot) u.val i.val j.val r.val e.val r.val = true ↔
      (meeting h r e).1 ∈ Ioo (min (meeting h r i).1 (meeting h r j).1)
        (max (meeting h r i).1 (meeting h r j).1) := by
  simp only [meetsSide, ite_true, Bool.or_eq_true, Bool.and_eq_true,
    drawingPattern_order, mem_Ioo, min_lt_iff, lt_max_iff]
  constructor
  · rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
    · exact ⟨Or.inl h₁,Or.inr h₂⟩
    · exact ⟨Or.inr h₁,Or.inl h₂⟩
  · rintro ⟨h₁|h₁,h₂|h₂⟩
    · exact (lt_asymm h₁ h₂).elim
    · exact Or.inl ⟨h₁,h₂⟩
    · exact Or.inr ⟨h₁,h₂⟩
    · exact (lt_asymm h₁ h₂).elim

theorem meetsSide_at_vertex (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ)
    (rot : List (ℕ × List ℕ)) (u : Fin n) (i j r e k : Fin m)
    (hkr : k ≠ r) (hke : k ≠ e) {α : ℝ} (hα : α = 0 ∨ α = 1) (hvertex : c k α = p u)
    (hcross : (meeting h r k).2 ∈ Ioo 0 1) (hint : (meeting h e k).2 ∈ Ioo 0 1) :
    meetsSide (drawingPattern h hgp rot) u.val i.val j.val r.val e.val k.val = true ↔
      (meeting h e k).2 ∈ Ioo (min α (meeting h r k).2) (max α (meeting h r k).2) := by
  have hneq : k.val ≠ r.val := fun he => hkr (Fin.ext he)
  have swapE : (meeting h k e).1 = (meeting h e k).2 :=
    congrArg Prod.fst (meeting_swap h hke.symm)
  have swapR : (meeting h k r).1 = (meeting h r k).2 :=
    congrArg Prod.fst (meeting_swap h hkr.symm)
  have hα₀ : α ∈ Icc 0 1 := by rcases hα with rfl | rfl <;> norm_num
  rcases arc_vertex_parameters h hα₀ hvertex with ⟨rfl,heq⟩ | ⟨rfl,heq⟩
  · have hz : (drawingInstance a b rot).tail k.val = u.val :=
      (instance_tail rot k).trans (congrArg Fin.val heq)
    rw [meetsSide, ite_eq_right hneq, ite_eq_left hz, drawingPattern_order, swapE,swapR]
    simp [min_eq_left hcross.1.le,max_eq_right hcross.1.le,hint.1]
  · have hdiff : (a k).val ≠ u.val := by
      intro he
      exact ((h.2.1 k).ne) ((Fin.ext he).trans heq.symm)
    have hz : (drawingInstance a b rot).tail k.val ≠ u.val := instance_tail rot k ▸ hdiff
    rw [meetsSide, ite_eq_right hneq, ite_eq_right hz, drawingPattern_order, swapE,swapR]
    simp [min_eq_right hcross.2.le,max_eq_left hcross.2.le,hint.2]

theorem sideCounts_drawing (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ)
    (rot : List (ℕ × List ℕ)) {u : Fin n} {i j r e k : Fin m} {P Q : Pt}
    (hP : AdmittedPoint a b u i j r e P) (hQ : AdmittedPoint a b u i j r e Q)
    (hek : e ≠ k) (lo hi : ℝ)
    (hm : independent a b e k →
      (meetsSide (drawingPattern h hgp rot) u.val i.val j.val r.val e.val k.val = true ↔
        (meeting h e k).2 ∈ Ioo (min lo hi) (max lo hi))) :
    sideCounts (drawingPattern h hgp rot) u.val i.val j.val r.val e.val P Q k.val = true ↔
      independent a b e k ∧
        (meeting h e k).1 ∈ Ioo (drawingPointParameter h e P) (drawingPointParameter h e Q) ∧
        (meeting h e k).2 ∈ Ioo (min lo hi) (max lo hi) := by
  simp only [sideCounts, Bool.and_eq_true, drawingInstance_indep]
  constructor
  · rintro ⟨⟨⟨_,hind⟩,hmeet⟩,hbetw⟩
    exact ⟨hind, (sideBetween_drawing h hgp rot hP hQ hek hind).mp hbetw, (hm hind).mp hmeet⟩
  · rintro ⟨hind,hbetw,hmeet⟩
    exact ⟨⟨⟨hek,hind⟩,(hm hind).mpr hmeet⟩, (sideBetween_drawing h hgp rot hP hQ hek hind).mpr hbetw⟩

#print axioms sideCounts_drawing

end ThrackleGeometry
