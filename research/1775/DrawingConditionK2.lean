import DrawingExteriorRegions
import ExteriorLegCount

open Set SmoothCrossings Thrackle
open scoped Topology

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

private theorem k2term_reverse_second {G : Inst} (P : Pattern G) (r z w i j : ℕ) (d : ℤ) :
    k2term P r z w i d j (epsIn G j w) = -k2term P r z w i d j (epsOut G j w) := by
  have h : epsIn G j w = -epsOut G j w := by
    by_cases he : w = G.tail j <;> simp [epsIn,epsOut,he]
  unfold k2term
  rw [h]
  split <;> simp

open Classical in
private theorem drawing_K2_of_legs (h : drawing30 p a b c)
    (hgp : noTripleOn c Finset.univ) {r : Fin m}
    (l₁ l₂ j₁ j₂ : DrawingLeg a b r)
    (hl : l₁.edge ≠ l₂.edge) (hv : l₁.vertex = l₂.vertex)
    (hw : j₁.vertex = j₂.vertex) (hvw : l₁.vertex ≠ j₁.vertex) :
    let G := drawingInstance a b (drawingRotations h)
    let P := tangentialDrawingPattern h hgp
    let kz (q : DrawingLeg a b r) := (q.edge.val,q.vertex.val)
    let I (q : DrawingLeg a b r) := epsIn G q.edge.val q.vertex.val
    let O (q : DrawingLeg a b r) := epsOut G q.edge.val q.vertex.val
    let T (q j : DrawingLeg a b r) (d s : ℤ) :=
      k2term P r.val q.vertex.val j.vertex.val q.edge.val d j.edge.val s
    T l₁ j₁ (I l₁) (I j₁) + T l₁ j₂ (I l₁) (O j₂) +
      T l₂ j₁ (O l₂) (I j₁) + T l₂ j₂ (O l₂) (O j₂) =
      (if inside P r.val (kz l₁) (kz l₂) (kz j₁) then 1 else 0) -
      (if inside P r.val (kz l₁) (kz l₂) (kz j₂) then 1 else 0) := by
  dsimp only
  obtain ⟨w,δ,s,e,hw₀,hδ,hs,he,hQ,hjac,hcover,_,hoff,exits,hmeets,horder⟩ :=
    drawing_cut_boundary_precedes h hgp r
  obtain ⟨A,W,V,hA,hAc,hJ,hWV,_,hside₁,hside₂,hexit⟩ :=
    drawing_exterior_regions h hgp hw₀ hδ hs e hQ he hjac hcover hoff exits horder l₁ l₂ hl hv
  let G := drawingInstance a b (drawingRotations h)
  let P := tangentialDrawingPattern h hgp
  let F (q : DrawingLeg a b r) := euclideanHomeomorph ∘ outwardArc a c q.vertex q.edge
  let last (q : DrawingLeg a b r) : ℤ := if inside P r.val (l₁.edge.val,l₁.vertex.val)
    (l₂.edge.val,l₂.vertex.val) (q.edge.val,q.vertex.val) then 1 else 0
  have hEnd (j : DrawingLeg a b r) (hj : l₁.vertex ≠ j.vertex) :
      ∀ᶠ t : ℝ in 𝓝[<] (exits j).parameter, (if F j t ∈ V then (1 : ℤ) else 0) = last j := by
    have hh := hexit j (Or.inr hj) (Or.inr (hv ▸ hj))
    change ∀ᶠ t : ℝ in 𝓝[<] (exits j).parameter,
      if inside P r.val (l₁.edge.val,l₁.vertex.val) (l₂.edge.val,l₂.vertex.val) (j.edge.val,j.vertex.val)
      then F j t ∈ V else F j t ∈ W at hh
    filter_upwards [hh] with t ht
    by_cases hP : inside P r.val (l₁.edge.val,l₁.vertex.val) (l₂.edge.val,l₂.vertex.val)
        (j.edge.val,j.vertex.val) = true
    · rw [ite_eq_left hP] at ht
      simp [last,hP,ht]
    · rw [ite_eq_right hP] at ht
      have hnot : F j t ∉ V := disjoint_left.mp hWV.disjoint ht
      simp [last,hP,hnot]
  have hCount (j : DrawingLeg a b r) (hj : l₁.vertex ≠ j.vertex) :=
    exterior_leg_count h hgp hQ hcover hoff exits hmeets l₁ l₂ j hl hv hj A W V hAc hA
      hJ hWV (fun t ht => (hside₁ t ht).2) (fun t ht => (hside₂ t ht).2) (hEnd j hj)
  have h₁ := hCount j₁ hvw
  have h₂ := hCount j₂ (hw ▸ hvw)
  have hzero : F j₁ 0 = F j₂ 0 := by
    change euclideanHomeomorph (outwardArc a c j₁.vertex j₁.edge 0) =
      euclideanHomeomorph (outwardArc a c j₂.vertex j₂.edge 0)
    rw [outwardArc_zero h j₁.incidence,outwardArc_zero h j₂.incidence,hw]
  change _ + _ = (if F j₁ 0 ∈ V then (1 : ℤ) else 0) - last j₁ at h₁
  change _ + _ = (if F j₂ 0 ∈ V then (1 : ℤ) else 0) - last j₂ at h₂
  rw [← hzero] at h₂
  rw [k2term_reverse_second,k2term_reverse_second]
  change _ = last j₁ - last j₂
  omega

/-- The extracted pattern satisfies the author's four-term signed
intersection identity at every cut edge. -/
theorem drawing_condition_K2 (h : drawing30 p a b c)
    (hgp : noTripleOn c Finset.univ) (r : Fin m) :
    K2 (tangentialDrawingPattern h hgp) r.val := by
  let G := drawingInstance a b (drawingRotations h)
  intro z w i j k l hi hj hk hl hzw hzT hzH hwT hwH hij hkl hiAt hjAt hkAt hlAt
  let i' : Fin m := ⟨i,by simpa only [drawingInstance_m] using hi⟩
  let j' : Fin m := ⟨j,by simpa only [drawingInstance_m] using hj⟩
  let k' : Fin m := ⟨k,by simpa only [drawingInstance_m] using hk⟩
  let l' : Fin m := ⟨l,by simpa only [drawingInstance_m] using hl⟩
  have hinc (i : Fin m) (v : ℕ) (hv : G.isAt i.val v = true) :
      (a i).val = v ∨ (b i).val = v := by
    change ((drawingInstance a b (drawingRotations h)).tail i.val == v ||
      (drawingInstance a b (drawingRotations h)).head i.val == v) = true at hv
    simpa only [instance_tail,instance_head,Bool.or_eq_true,beq_iff_eq] using hv
  have hb (i : Fin m) (v : ℕ) (hv : G.isAt i.val v = true) : v < n := by
    rcases hinc i v hv with hh | hh
    · exact hh ▸ (a i).isLt
    · exact hh ▸ (b i).isLt
  let v : Fin n := ⟨z,hb i' z hiAt⟩
  let u : Fin n := ⟨w,hb k' w hkAt⟩
  let leg (i : Fin m) (v : Fin n) (hv : G.isAt i.val v.val = true)
      (ht : v.val ≠ G.tail r.val) (hh : v.val ≠ G.head r.val) : DrawingLeg a b r := by
    refine ⟨i,v,(hinc i v.val hv).imp Fin.ext Fin.ext,?_,?_⟩
    · rw [instance_tail] at ht
      exact fun he => ht (congrArg Fin.val he)
    · rw [instance_head] at hh
      exact fun he => hh (congrArg Fin.val he)
  let a₁ := leg i' v hiAt hzT hzH
  let a₂ := leg j' v hjAt hzT hzH
  let b₁ := leg k' u hkAt hwT hwH
  let b₂ := leg l' u hlAt hwT hwH
  have hn : a₁.edge ≠ a₂.edge := fun he => hij (show i = j from congrArg Fin.val he)
  have hnv : a₁.vertex ≠ b₁.vertex := fun he => hzw (show z = w from congrArg Fin.val he)
  exact drawing_K2_of_legs h hgp a₁ a₂ b₁ b₂ hn rfl rfl hnv

#print axioms drawing_condition_K2

end ThrackleGeometry
