import LoopForwardArc
import CutForwardGerm

open Set SmoothCrossings Thrackle
open scoped Topology

namespace ThrackleGeometry

private theorem inside_iff_lt {G : Inst} (P : Pattern G) (r : ℕ) (a b x : ℕ × ℕ)
    (s t u : ℝ)
    (hab : precedes P r a.1 a.2 b.1 b.2 = true ↔ s < t)
    (hax : precedes P r a.1 a.2 x.1 x.2 = true ↔ s < u)
    (hxb : precedes P r x.1 x.2 b.1 b.2 = true ↔ u < t) :
    inside P r a b x = true ↔ (if s < t then s < u ∧ u < t else s < u ∨ u < t) := by
  unfold inside
  by_cases h : s < t
  · rw [ite_eq_left (hab.mpr h),ite_eq_left h,Bool.and_eq_true,hax,hxb]
  · rw [ite_eq_right (fun h' => h (hab.mp h')),ite_eq_right h,Bool.or_eq_true,hax,hxb]

/-- The author’s `inside` predicate is membership of an actual open boundary arc,
with orientation given by the clockwise plot of the cut coordinates. -/
theorem drawing_cut_inside_iff {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n}
    {c : Fin m → ℝ → P30} (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ)
    {r : Fin m} {w δ s : ℝ} (hw : 0 < w) (hδ : 0 < δ)
    (hs : s ∈ Ioo (-w) (1+w)) (e : OpenPartialHomeomorph Plane Plane)
    (hQ : cutRectangleWithCaps w δ ⊆ e.source)
    (exits : ∀ l : DrawingLeg a b r, CutLegExit l c w δ e)
    (horder : ∀ l k : DrawingLeg a b r,
      precedes (tangentialDrawingPattern h hgp) r.val l.edge.val l.vertex.val k.edge.val k.vertex.val = true ↔
        cutBoundaryDistance w δ s (exits l).point < cutBoundaryDistance w δ s (exits k).point)
    (a₁ a₂ : DrawingLeg a b r) (hne : (exits a₁).point ≠ (exits a₂).point) :
    let endpt := fun l => euclideanHomeomorph (e (exits l).point)
    ∃ A B : Set Schoenflies.Plane,
      Schoenflies.IsCutPair (euclideanHomeomorph '' frontier (e '' cutRectangleWithCaps w δ))
        (endpt a₁) (endpt a₂) A B ∧
      (∀ x : DrawingLeg a b r, endpt x ∈ A \ {endpt a₁, endpt a₂} ↔
        inside (tangentialDrawingPattern h hgp) r.val
          (a₁.edge.val,a₁.vertex.val) (a₂.edge.val,a₂.vertex.val) (x.edge.val,x.vertex.val) = true) ∧
      let z := (exits a₁).point
      let σ : ℝ := if 0 < z.2 then 1 else -1
      ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
        euclideanHomeomorph (e (z.1 + u*σ,z.2)) ∈ A \ {endpt a₁,endpt a₂} := by
  classical
  let L := 2*(1+2*w)+4*δ
  have hL : 0 < L := by dsimp [L]; linarith
  let t (l : DrawingLeg a b r) := cutBoundaryDistance w δ s (exits l).point / L
  let f (v : ℝ) := euclideanHomeomorph (e (cutBoundaryWalk w δ s (L*v)))
  obtain ⟨hf,hfImage⟩ := chart_cut_walk_loop hw hδ hs e hQ
  have hpoint (l : DrawingLeg a b r) : t l ∈ Ico 0 1 ∧
      f (t l) = euclideanHomeomorph (e (exits l).point) :=
    chart_cut_walk_at_exit hw hδ hs e (exits l).point (exits l).horizontal (exits l).vertical
  have htNe : t a₁ ≠ t a₂ := by
    intro he
    have hh (l : DrawingLeg a b r) : cutBoundaryWalk w δ s (L * t l) = (exits l).point := by
      dsimp only [t]
      rw [mul_div_cancel₀ _ hL.ne']
      exact (cutBoundaryWalk_at_distance hw hδ hs (exits l).point (exits l).horizontal (exits l).vertical).2
    exact hne ((hh a₁).symm.trans ((congrArg (fun v => cutBoundaryWalk w δ s (L*v)) he).trans (hh a₂)))
  obtain ⟨A,B,hpair,hmem⟩ := loop_forward_arc (f := f) hf (hpoint a₁).1 (hpoint a₂).1 htNe
  have hlt (l k : DrawingLeg a b r) :
      precedes (tangentialDrawingPattern h hgp) r.val l.edge.val l.vertex.val k.edge.val k.vertex.val = true ↔
        t l < t k := by
    exact (horder l k).trans ((div_lt_div_iff_of_pos_right hL).symm)
  let C := euclideanHomeomorph '' frontier (e '' cutRectangleWithCaps w δ)
  let endpt (l : DrawingLeg a b r) := euclideanHomeomorph (e (exits l).point)
  have hfImage' : f '' Icc (0 : ℝ) 1 = C := hfImage
  have hend (l : DrawingLeg a b r) : f (t l) = endpt l := (hpoint l).2
  have hpair' : Schoenflies.IsCutPair C (endpt a₁) (endpt a₂) A B := by
    rw [← hfImage', ← hend a₁, ← hend a₂]
    exact hpair
  refine ⟨A,B,hpair',?_,?_⟩
  · intro x
    let P := tangentialDrawingPattern h hgp
    let aa : ℕ × ℕ := (a₁.edge.val,a₁.vertex.val)
    let bb : ℕ × ℕ := (a₂.edge.val,a₂.vertex.val)
    let xx : ℕ × ℕ := (x.edge.val,x.vertex.val)
    have hp := inside_iff_lt P r.val aa bb xx (t a₁) (t a₂) (t x)
      (hlt a₁ a₂) (hlt a₁ x) (hlt x a₂)
    have hm := hmem (t x) (hpoint x).1
    rw [hend x, hend a₁, hend a₂] at hm
    exact hm.trans hp.symm
  · have hmem' := hmem
    rw [hend a₁] at hmem'
    have hA := cut_forward_arc_germ hw hδ hs e (exits a₁).horizontal (exits a₁).vertical hmem'
    let z := (exits a₁).point
    let σ : ℝ := if 0 < z.2 then 1 else -1
    change (∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), euclideanHomeomorph (e (z.1 + u*σ,z.2)) ∈
      A \ {endpt a₁, f (t a₂)}) at hA
    rw [hend a₂] at hA
    exact hA

#print axioms drawing_cut_inside_iff

end ThrackleGeometry
