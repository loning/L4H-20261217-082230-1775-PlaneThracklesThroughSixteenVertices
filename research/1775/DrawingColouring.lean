import TriangleParity

open Set Schoenflies Thrackle

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

theorem instance_tail (rot : List (ℕ × List ℕ)) (e : Fin m) :
    (drawingInstance a b rot).tail e.val = (a e).val := by
  simp [drawingInstance, Inst.tail, e.isLt]

theorem instance_head (rot : List (ℕ × List ℕ)) (e : Fin m) :
    (drawingInstance a b rot).head e.val = (b e).val := by
  simp [drawingInstance, Inst.head, e.isLt]

theorem instance_incidence (rot : List (ℕ × List ℕ)) (e : Fin m) (u : Fin n) :
    (drawingInstance a b rot).isAt e.val u.val = true ↔ incident a b u e := by
  simp [Inst.isAt, instance_tail, instance_head, incident, Fin.val_inj]

noncomputable def drawingPointParameter (h : drawing30 p a b c) (e : Fin m) : Pt → ℝ
  | .tail => 0
  | .head => 1
  | .cross f => if hf : f < m then (meeting h e ⟨f,hf⟩).1 else 0

theorem drawingPointParameter_cross (h : drawing30 p a b c) (e f : Fin m) :
    drawingPointParameter h e (.cross f.val) = (meeting h e f).1 := by
  simp [drawingPointParameter, f.isLt]

inductive AdmittedPoint (a b : Fin m → Fin n) (u : Fin n)
    (i j r e : Fin m) : Pt → Prop where
  | tail : a e ≠ u → AdmittedPoint a b u i j r e .tail
  | head : b e ≠ u → AdmittedPoint a b u i j r e .head
  | cross (f : Fin m) : e ≠ f → independent a b e f →
      f ≠ i → f ≠ j → f ≠ r → AdmittedPoint a b u i j r e (.cross f.val)

theorem admitted_point (rot : List (ℕ × List ℕ)) (u : Fin n) (i j r e : Fin m) (q : Pt)
    (hq : isPt (drawingInstance a b rot) u.val i.val j.val r.val e.val q = true) :
    AdmittedPoint a b u i j r e q := by
  cases q with
  | tail =>
    apply AdmittedPoint.tail
    simpa [isPt, instance_tail, Fin.val_inj] using hq
  | head =>
    apply AdmittedPoint.head
    simpa [isPt, instance_head, Fin.val_inj] using hq
  | cross f =>
    simp only [isPt, Bool.and_eq_true, decide_eq_true_eq, drawingInstance_m,
      bne_iff_ne] at hq
    obtain ⟨⟨⟨⟨hf,hef⟩,hfi⟩,hfj⟩,hfr⟩ := hq
    let f' : Fin m := ⟨f,hf⟩
    obtain ⟨hne,hind⟩ := (drawingInstance_indep rot e f').mp hef
    exact .cross f' hne hind (fun he => hfi (congrArg Fin.val he))
      (fun he => hfj (congrArg Fin.val he)) (fun he => hfr (congrArg Fin.val he))

theorem drawingPointParameter_mem (h : drawing30 p a b c)
    {u : Fin n} {i j r e : Fin m} {q : Pt} (hq : AdmittedPoint a b u i j r e q) :
    drawingPointParameter h e q ∈ Icc 0 1 := by
  cases hq with
  | tail => simp [drawingPointParameter]
  | head => simp [drawingPointParameter]
  | cross f hne hind => rw [drawingPointParameter_cross]; exact (meeting_spec h hne).1

theorem drawingPointParameter_order (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ)
    (rot : List (ℕ × List ℕ)) {u : Fin n} {i j r e : Fin m} {P Q : Pt}
    (hP : AdmittedPoint a b u i j r e P) (hQ : AdmittedPoint a b u i j r e Q) :
    ptLt (drawingPattern h hgp rot) e.val P Q = true ↔
      drawingPointParameter h e P < drawingPointParameter h e Q := by
  cases hP with
  | tail =>
    cases hQ with
    | tail => simp [ptLt, drawingPointParameter]
    | head => simp [ptLt, drawingPointParameter]
    | cross f hne hind =>
      rw [drawingPointParameter_cross]
      simpa [ptLt, drawingPointParameter] using (meeting_interior h hne hind).1.1
  | head =>
    cases hQ with
    | tail => simp [ptLt, drawingPointParameter]
    | head => simp [ptLt, drawingPointParameter]
    | cross f hne hind =>
      rw [drawingPointParameter_cross]
      simpa [ptLt, drawingPointParameter] using (meeting_interior h hne hind).1.2.le
  | cross f hne hind =>
    rw [drawingPointParameter_cross]
    cases hQ with
    | tail => simpa [ptLt, drawingPointParameter] using (meeting_interior h hne hind).1.1.le
    | head => simpa [ptLt, drawingPointParameter] using (meeting_interior h hne hind).1.2
    | cross g _ _ =>
      rw [drawingPointParameter_cross]
      exact drawingPattern_order h hgp rot e f g

noncomputable def drawingColouring (h : drawing30 p a b c)
    (C : Set Schoenflies.Plane) : Colouring := by
  classical
  exact ⟨fun u => if hu : u < n then decide (euclideanHomeomorph (p ⟨u,hu⟩) ∈ inside C) else false,
    fun e f => if he : e < m then if hf : f < m then
      decide (euclideanHomeomorph (c ⟨e,he⟩ (meeting h ⟨e,he⟩ ⟨f,hf⟩).1) ∈ inside C)
      else false else false⟩

theorem drawingColouring_cross (h : drawing30 p a b c) (C : Set Schoenflies.Plane)
    {e f : Fin m} (hef : e ≠ f) :
    (drawingColouring h C).x (min e.val f.val) (max e.val f.val) = true ↔
      euclideanHomeomorph (c e (meeting h e f).1) ∈ inside C := by
  rcases le_total e.val f.val with hle | hle
  · simp [drawingColouring, min_eq_left hle, max_eq_right hle, e.isLt, f.isLt]
  · have hsame : c f (meeting h f e).1 = c e (meeting h e f).1 := by
      rw [meeting_swap h hef]
      exact (meeting_spec h hef).2.2.symm
    simp [drawingColouring, min_eq_right hle, max_eq_left hle, e.isLt, f.isLt, hsame]

theorem drawingColouring_correct (h : drawing30 p a b c) (C : Set Schoenflies.Plane)
    (rot : List (ℕ × List ℕ)) {u : Fin n} {i j r e : Fin m} {q : Pt}
    (hq : AdmittedPoint a b u i j r e q) :
    (drawingColouring h C).at (drawingInstance a b rot) e.val q = true ↔
      euclideanHomeomorph (c e (drawingPointParameter h e q)) ∈ inside C := by
  cases hq with
  | tail =>
    simp [Colouring.at, drawingColouring, instance_tail, (a e).isLt,
      drawingPointParameter, (h.2.2.2.1 e).1]
  | head =>
    simp [Colouring.at, drawingColouring, instance_head, (b e).isLt,
      drawingPointParameter, (h.2.2.2.1 e).2.1]
  | cross f hne _ =>
    rw [drawingPointParameter_cross]
    exact drawingColouring_cross h C hne

#print axioms drawingPointParameter_order
#print axioms drawingColouring_correct

end ThrackleGeometry
