import AdjacentLegSector
import ThirdLegRegion
import DrawingExteriorRegions
import DrawingInOrder
import DrawingColouring

open Set SmoothCrossings Thrackle
open scoped Topology

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

private theorem drawing_leg_inside_from_ccw (h : drawing30 p a b c)
    (hgp : noTripleOn c Finset.univ) {r : Fin m}
    (l j k : DrawingLeg a b r) (hlj : l.edge ≠ j.edge) (hjk : j.edge ≠ k.edge)
    (hlk : l.edge ≠ k.edge) (hvj : l.vertex = j.vertex) (hvk : l.vertex = k.vertex)
    (hccw : ccwSeparation (outgoingAngle a c l.vertex l.edge) (outgoingAngle a c l.vertex j.edge) <
      ccwSeparation (outgoingAngle a c l.vertex l.edge) (outgoingAngle a c l.vertex k.edge)) :
    inside (tangentialDrawingPattern h hgp) r.val (l.edge.val,l.vertex.val)
      (k.edge.val,k.vertex.val) (j.edge.val,j.vertex.val) = true := by
  obtain ⟨w,δ,s,e,hw,hδ,hs,he,hQ,hjac,hcover,_,hoff,exits,_,horder⟩ :=
    drawing_cut_boundary_precedes h hgp r
  obtain ⟨A,W,V,hA,hAc,hJ,hWV,_,hside,_,hexit⟩ :=
    drawing_exterior_regions h hgp hw hδ hs e hQ he hjac hcover hoff exits horder l k hlk hvk
  have hstart := third_leg_enters_ccw_region h (exits l) (exits k) hQ hlk hlj hjk hvk hvj
    hccw A hAc hA hJ hWV.right (fun q hq => (hside q hq).2)
  obtain ⟨U,U',hUU',hU⟩ := third_leg_region_constant h (exits l) (exits k) (exits j)
    hQ hlj hjk.symm hvj (hvk.symm.trans hvj) A hA hJ
  let F := euclideanHomeomorph ∘ outwardArc a c j.vertex j.edge
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (exits j).parameter :=
    Ioo_mem_nhdsGT (exits j).parameter_mem.1
  obtain ⟨q,hq,hqV⟩ := (hnear.and hstart).exists
  have hUV : U = V := by
    have hqU : F q ∈ U := hU (mem_image_of_mem F hq)
    rcases hUU'.left with (rfl | rfl) <;> rcases hWV.right with (rfl | rfl)
    · rfl
    · exact (disjoint_left.mp Schoenflies.disjoint_inside_outside hqU hqV).elim
    · exact (disjoint_left.mp Schoenflies.disjoint_inside_outside hqV hqU).elim
    · rfl
  have hend := hexit j (Or.inl hlj) (Or.inl hjk.symm)
  by_contra hn
  simp only [ite_eq_right hn] at hend
  have hN : ∀ᶠ t : ℝ in 𝓝[<] (exits j).parameter, t ∈ Ioo 0 (exits j).parameter :=
    Ioo_mem_nhdsLT (exits j).parameter_mem.1
  obtain ⟨t,ht,htW⟩ := (hN.and hend).exists
  exact disjoint_left.mp hWV.disjoint htW (hUV ▸ hU (mem_image_of_mem F ht))

/-- The extracted pattern of every general-position drawing satisfies
the author's exact condition (K1) at each cut edge. -/
theorem drawing_condition_K1 (h : drawing30 p a b c)
    (hgp : noTripleOn c Finset.univ) (r : Fin m) :
    K1 (tangentialDrawingPattern h hgp) r.val := by
  let G := drawingInstance a b (drawingRotations h)
  intro z i j k t htail hhead horder
  have hz : z < n := by
    by_contra! hzn
    have hr : G.rotAt z = [] := by
      have hlookup : (drawingRotations h).lookup z = none := by
        have hx (x : ℕ × List ℕ) (hm : x ∈ drawingRotations h) : x.1 ≠ z := by
          obtain ⟨v,hv⟩ := List.mem_ofFn.mp hm
          have hzv : v.val = x.1 := congrArg Prod.fst hv
          exact fun he => hzn.not_gt ((hzv.trans he) ▸ v.isLt)
        generalize heq : drawingRotations h = xs at hx ⊢
        clear heq
        induction xs with
        | nil => rfl
        | cons hd tl ih =>
          have hn : z ≠ hd.1 := (hx hd (List.mem_cons_self)).symm
          rw [List.lookup_cons,beq_eq_false_iff_ne.mpr hn]
          exact ih (fun x hx' => hx x (List.mem_cons_of_mem hd hx'))
      unfold Thrackle.Inst.rotAt
      change ((drawingRotations h).lookup z).getD (G.edgesAt z) = []
      rw [hlookup]
      apply List.filter_eq_nil_iff.mpr
      intro u hu
      have hu' : u < m := by
        simpa only [List.mem_range,show G.m = m from drawingInstance_m _] using hu
      let v : Fin m := ⟨u,hu'⟩
      change ¬ (G.tail v.val == z || G.head v.val == z) = true
      rw [instance_tail, instance_head, Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
      exact fun h => h.elim (ne_of_lt ((a v).isLt.trans_le hzn)) (ne_of_lt ((b v).isLt.trans_le hzn))
    change inOrder ((G.rotAt z).drop t ++ (G.rotAt z).take t) i j k = true at horder
    simp [hr,inOrder] at horder
  let v : Fin n := ⟨z,hz⟩
  have hTa : v ≠ a r := by
    intro he
    apply htail
    change v.val = G.tail r.val
    rw [instance_tail,he]
  have hHe : v ≠ b r := by
    intro he
    apply hhead
    change v.val = G.head r.val
    rw [instance_head,he]
  obtain ⟨i',j',k',hi,hj,hk,hij,hjk,hik,hangle⟩ := drawing_inOrder_ccw h v i j k t horder
  let L (q : IncidentEdge a b v) : DrawingLeg a b r := ⟨q.val,v,q.property,hTa,hHe⟩
  have h := drawing_leg_inside_from_ccw h hgp (L i') (L j') (L k') hij hjk hik rfl rfl hangle
  change inside (tangentialDrawingPattern ‹drawing30 p a b c› hgp) r.val
    (i'.val.val,z) (k'.val.val,z) (j'.val.val,z) = true at h
  simpa only [hi,hj,hk] using h

#print axioms drawing_condition_K1

end ThrackleGeometry
