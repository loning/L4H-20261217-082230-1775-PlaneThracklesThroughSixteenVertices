import ExteriorIntersectionJump
import TwoCrossingCount

open Set SmoothCrossings Thrackle
open scoped Topology

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

open Classical in
/-- The two signed intersections of an outward leg with a crosscut
sum to the region indicator at its vertex minus the indicator at its exit. -/
theorem exterior_leg_count
    (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ)
    {r : Fin m} {w δ : ℝ} {e : OpenPartialHomeomorph Plane Plane}
    (hQ : cutRectangleWithCaps w δ ⊆ e.source)
    (hcover : c r '' Icc 0 1 ⊆ e '' cutRectangleInteriorWithCaps w δ)
    (hoff : ∀ i j, i ≠ r → j ≠ r → i ≠ j → independent a b i j →
      c i (meeting h i j).1 ∉ e '' cutRectangleWithCaps w δ)
    (exits : ∀ l : DrawingLeg a b r, CutLegExit l c w δ e)
    (hmeets : ∀ (l : DrawingLeg a b r) (i : Fin m), i ≠ r → l.edge ≠ i → independent a b l.edge i →
       (meetsLeg (tangentialDrawingPattern h hgp) r.val l.edge.val l.vertex.val i.val = true ↔
        outwardParameter a l.vertex l.edge (meeting h l.edge i).1 ∈ Ioo 0 (exits l).parameter))
    (l₁ l₂ j : DrawingLeg a b r) (hl : l₁.edge ≠ l₂.edge)
    (hv : l₁.vertex = l₂.vertex) (hvj : l₁.vertex ≠ j.vertex)
    (A W V : Set Schoenflies.Plane) (hAc : IsClosed A)
    (hA : A ⊆ frontier (euclideanHomeomorph '' (e '' cutRectangleWithCaps w δ))) :
    let f (l : DrawingLeg a b r) := outwardArc a c l.vertex l.edge
    let J := A ∪ ((euclideanHomeomorph ∘ f l₁) '' Icc 0 (exits l₁).parameter ∪
      (euclideanHomeomorph ∘ f l₂) '' Icc 0 (exits l₂).parameter)
    let G := drawingInstance a b (drawingRotations h)
    let P := tangentialDrawingPattern h hgp
    let val (t : ℝ) : ℤ := if euclideanHomeomorph (f j t) ∈ V then 1 else 0
    let last : ℤ := if inside P r.val (l₁.edge.val,l₁.vertex.val)
      (l₂.edge.val,l₂.vertex.val) (j.edge.val,j.vertex.val) then 1 else 0
    Schoenflies.IsSeparating J → Schoenflies.IsRegionPair J W V →
    (∀ s ∈ Ioo 0 (exits l₁).parameter, ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
      euclideanHomeomorph (normalCoordinates (f l₁) (s,u)) ∈ V) →
    (∀ s ∈ Ioo 0 (exits l₂).parameter, ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
      euclideanHomeomorph (normalCoordinates (f l₂) (s,u)) ∈ W) →
    (∀ᶠ t : ℝ in 𝓝[<] (exits j).parameter, val t = last) →
    k2term P r.val l₁.vertex.val j.vertex.val l₁.edge.val (epsIn G l₁.edge.val l₁.vertex.val)
      j.edge.val (epsOut G j.edge.val j.vertex.val) +
    k2term P r.val l₂.vertex.val j.vertex.val l₂.edge.val (epsOut G l₂.edge.val l₂.vertex.val)
      j.edge.val (epsOut G j.edge.val j.vertex.val) = val 0 - last := by
  dsimp only
  intro hJ hWV hp₁ hp₂ hEnd
  let f (l : DrawingLeg a b r) := outwardArc a c l.vertex l.edge
  let F := euclideanHomeomorph ∘ f j
  let J := A ∪ ((euclideanHomeomorph ∘ f l₁) '' Icc 0 (exits l₁).parameter ∪
    (euclideanHomeomorph ∘ f l₂) '' Icc 0 (exits l₂).parameter)
  let G := drawingInstance a b (drawingRotations h)
  let P := tangentialDrawingPattern h hgp
  let S (l : DrawingLeg a b r) := outwardParameter a l.vertex l.edge (meeting h l.edge j.edge).1
  let T (l : DrawingLeg a b r) := outwardParameter a j.vertex j.edge (meeting h j.edge l.edge).1
  let C (l : DrawingLeg a b r) := l.edge ≠ j.edge ∧ independent a b l.edge j.edge ∧
    S l ∈ Ioo 0 (exits l).parameter ∧ T l ∈ Ioo 0 (exits j).parameter
  let term (l : DrawingLeg a b r) (outgoing : Bool) :=
    k2term P r.val l.vertex.val j.vertex.val l.edge.val
      (if outgoing then epsOut G l.edge.val l.vertex.val else epsIn G l.edge.val l.vertex.val)
      j.edge.val (epsOut G j.edge.val j.vertex.val)
  have ht (l : DrawingLeg a b r) (d : Bool) : term l d = if C l then term l d else 0 := by
    by_cases hc : C l
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]
      have hh := (exits l).k2term_eq h hgp (exits j) d true
        (hmeets l j.edge j.edge_ne_cut) (hmeets j l.edge l.edge_ne_cut)
      change term l d = (if C l then _ else 0) at hh
      rw [ite_eq_right hc] at hh
      exact hh
  have hne (h₁ : C l₁) (h₂ : C l₂) : T l₁ ≠ T l₂ := by
    intro he
    have hflip {i j : Fin m} (hi : independent a b i j) : independent a b j i :=
      ⟨hi.1.symm,hi.2.2.1.symm,hi.2.1.symm,hi.2.2.2.symm⟩
    exact meeting_parameters_ne h hgp h₁.1.symm h₂.1.symm hl (hflip h₁.2.1) (hflip h₂.2.1)
      (outwardParameter_inj j.vertex j.edge he)
  have hmLeg (l : DrawingLeg a b r) (hvl : l.vertex ≠ j.vertex) (t : ℝ)
      (ht : t ∈ Ico 0 (exits j).parameter) :
      F t ∈ (euclideanHomeomorph ∘ f l) '' Icc 0 (exits l).parameter ↔ C l ∧ t = T l := by
    constructor
    · rintro ⟨s,hs,he⟩
      obtain ⟨hij,hi,hs',ht',heS,heT⟩ := (exterior_legs_intersect_iff h (exits l) (exits j)
        hcover hoff hvl hs (Ico_subset_Icc_self ht)).mp (euclideanHomeomorph.injective he)
      exact ⟨⟨hij,hi,by simpa only [S,← heS] using hs',by simpa only [T,← heT] using ht'⟩,heT⟩
    · rintro ⟨⟨hij,hi,hs',ht'⟩,heT⟩
      refine ⟨S l,Ioo_subset_Icc_self hs',congrArg euclideanHomeomorph ?_⟩
      exact (exterior_legs_intersect_iff h (exits l) (exits j) hcover hoff hvl
        (Ioo_subset_Icc_self hs') (Ico_subset_Icc_self ht)).mpr
          ⟨hij,hi,hs',heT.symm ▸ ht',rfl,heT⟩
  have hclosed : IsClosed (euclideanHomeomorph '' (e '' cutRectangleWithCaps w δ)) :=
    (((isCompact_Icc.prod isCompact_Icc : IsCompact (cutRectangleWithCaps w δ)).image_of_continuousOn
      (e.continuousOn.mono hQ)).image euclideanHomeomorph.continuous).isClosed
  have hm (t : ℝ) (ht : t ∈ Ico 0 (exits j).parameter) :
      F t ∈ J ↔ (C l₁ ∧ t = T l₁) ∨ (C l₂ ∧ t = T l₂) := by
    have hn : F t ∉ A := by
      intro hA'
      have hk := hclosed.closure_eq ▸ frontier_subset_closure (hA hA')
      exact ht.2.ne (((exits j).closedCut _ (Ico_subset_Icc_self ht)).mp
        (euclideanHomeomorph.injective.mem_set_image.mp hk))
    simp only [J,mem_union,hn,false_or,hmLeg _ hvj _ ht,hmLeg _ (hv ▸ hvj) _ ht]
  obtain ⟨E₁,hE₁,hs₁,hlocal₁⟩ := first_leg_normal_chart h (exits l₁) (exits l₂) hQ hl hv A hAc hA
  obtain ⟨E₂,hE₂,hs₂,hlocal₂⟩ := first_leg_normal_chart h (exits l₂) (exits l₁) hQ hl.symm hv.symm A hAc hA
  have hlocal₂' (s : ℝ) (hs : s ∈ Ioo 0 (exits l₂).parameter) :
      ∀ᶠ z : Plane in 𝓝 (s,0), euclideanHomeomorph (E₂ z) ∈ J ↔ z.2 = 0 := by
    dsimp only [J]
    rw [union_comm ((euclideanHomeomorph ∘ f l₁) '' Icc 0 (exits l₁).parameter)]
    exact hlocal₂ s hs
  have hjump (l : DrawingLeg a b r) (d : Bool) (E : OpenPartialHomeomorph Plane Plane)
      (he : (E : Plane → Plane) = normalCoordinates (f l))
      (hsE : ∀ s ∈ Ioo 0 (exits l).parameter, (s,0) ∈ E.source)
      (hlocal : ∀ s ∈ Ioo 0 (exits l).parameter, ∀ᶠ z : Plane in 𝓝 (s,0),
        euclideanHomeomorph (E z) ∈ J ↔ z.2 = 0)
      (hpos : ∀ s ∈ Ioo 0 (exits l).parameter, ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
        euclideanHomeomorph (normalCoordinates (f l) (s,u)) ∈ if d then W else V)
      (hc : C l) : ∃ η > 0, ∀ u ∈ Ioo (T l-η) (T l), ∀ v ∈ Ioo (T l) (T l+η),
        term l d = ((if F u ∈ V then 1 else 0) : ℤ) - (if F v ∈ V then 1 else 0) :=
    exterior_leg_crossing_jump h hgp (exits l) (exits j) hc.1 hc.2.1
      (hmeets l j.edge j.edge_ne_cut) (hmeets j l.edge l.edge_ne_cut)
      hJ hWV E he d hc.2.2.1 hc.2.2.2 (hsE _ hc.2.2.1)
      (hlocal _ hc.2.2.1) (hpos _ hc.2.2.1)
  have hLast := two_crossing_count hJ hWV.right F
    (euclideanHomeomorph.continuous.comp (outwardArc_contDiff h j.vertex j.edge).continuous)
    (exits j).parameter_mem.1 (C l₁) (C l₂) (term l₁ false) (term l₂ true) _
    (fun hc => hc.2.2.2) (fun hc => hc.2.2.2) hne hm
    (hjump l₁ false E₁ hE₁ hs₁ hlocal₁ hp₁) (hjump l₂ true E₂ hE₂ hs₂ hlocal₂' hp₂) hEnd
  have hsum : term l₁ false + term l₂ true =
      (if C l₁ then term l₁ false else 0) + (if C l₂ then term l₂ true else 0) :=
    congrArg₂ (· + ·) (ht l₁ false) (ht l₂ true)
  refine hsum.trans ?_
  convert hLast using 1 <;> congr

#print axioms exterior_leg_count

end ThrackleGeometry
