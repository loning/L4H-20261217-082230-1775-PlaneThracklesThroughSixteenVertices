import DistinctLegExits
import ExteriorFirstLegSide
import ExteriorLegNormalChart
import ExteriorJointRegion
import NormalSideTransport

open Set SmoothCrossings Thrackle
open scoped Topology

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

open Classical in
/-- Close the exterior crosscut by the forward boundary arc. The region
approached by each other leg at its exit is the author's inside value. -/
theorem drawing_exterior_regions (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ)
    {r : Fin m} {w δ s : ℝ} (hw : 0 < w) (hδ : 0 < δ)
    (hs : s ∈ Ioo (-w) (1+w)) (e : OpenPartialHomeomorph Plane Plane)
    (hQ : cutRectangleWithCaps w δ ⊆ e.source)
    (heq : (e : Plane → Plane) = normalCoordinates (c r))
    (hjac : ∀ z ∈ cutRectangleWithCaps w δ,
      0 < crossingDet (fderiv ℝ e z (1,0)) (fderiv ℝ e z (0,1)))
    (hcover : c r '' Icc 0 1 ⊆ e '' cutRectangleInteriorWithCaps w δ)
    (hoff : ∀ i j, i ≠ r → j ≠ r → i ≠ j → independent a b i j →
      c i (meeting h i j).1 ∉ e '' cutRectangleWithCaps w δ)
    (exits : ∀ l : DrawingLeg a b r, CutLegExit l c w δ e)
    (horder : ∀ l k : DrawingLeg a b r,
      precedes (tangentialDrawingPattern h hgp) r.val l.edge.val l.vertex.val k.edge.val k.vertex.val = true ↔
        cutBoundaryDistance w δ s (exits l).point < cutBoundaryDistance w δ s (exits k).point)
    (a₁ a₂ : DrawingLeg a b r) (he : a₁.edge ≠ a₂.edge) (hv : a₁.vertex = a₂.vertex) :
    let K := euclideanHomeomorph '' (e '' cutRectangleWithCaps w δ)
    let f (l : DrawingLeg a b r) := euclideanHomeomorph ∘ outwardArc a c l.vertex l.edge
    let P := f a₁ '' Icc 0 (exits a₁).parameter ∪ f a₂ '' Icc 0 (exits a₂).parameter
    ∃ A W V : Set Schoenflies.Plane, A ⊆ frontier K ∧
      IsClosed A ∧ Schoenflies.IsSeparating (A ∪ P) ∧ Schoenflies.IsRegionPair (A ∪ P) W V ∧
      V ⊆ Kᶜ \ P ∧
      (∀ q ∈ Ioo 0 (exits a₁).parameter,
        (∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
          euclideanHomeomorph (normalCoordinates (outwardArc a c a₁.vertex a₁.edge) (q,-u)) ∈ W) ∧
        (∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
          euclideanHomeomorph (normalCoordinates (outwardArc a c a₁.vertex a₁.edge) (q,u)) ∈ V)) ∧
      (∀ q ∈ Ioo 0 (exits a₂).parameter,
        (∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
          euclideanHomeomorph (normalCoordinates (outwardArc a c a₂.vertex a₂.edge) (q,-u)) ∈ V) ∧
        (∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ),
          euclideanHomeomorph (normalCoordinates (outwardArc a c a₂.vertex a₂.edge) (q,u)) ∈ W)) ∧
      ∀ l : DrawingLeg a b r, (a₁.edge ≠ l.edge ∨ a₁.vertex ≠ l.vertex) →
        (a₂.edge ≠ l.edge ∨ a₂.vertex ≠ l.vertex) →
        ∀ᶠ t in 𝓝[<] (exits l).parameter,
          if inside (tangentialDrawingPattern h hgp) r.val
              (a₁.edge.val,a₁.vertex.val) (a₂.edge.val,a₂.vertex.val) (l.edge.val,l.vertex.val)
          then f l t ∈ V else f l t ∈ W := by
  let K' := e '' cutRectangleWithCaps w δ
  let K := euclideanHomeomorph '' K'
  let C := euclideanHomeomorph '' frontier K'
  let f (l : DrawingLeg a b r) := euclideanHomeomorph ∘ outwardArc a c l.vertex l.edge
  let endpt (l : DrawingLeg a b r) := euclideanHomeomorph (e (exits l).point)
  let P' := outwardArc a c a₁.vertex a₁.edge '' Icc 0 (exits a₁).parameter ∪
    outwardArc a c a₂.vertex a₂.edge '' Icc 0 (exits a₂).parameter
  let P := f a₁ '' Icc 0 (exits a₁).parameter ∪ f a₂ '' Icc 0 (exits a₂).parameter
  have hP : euclideanHomeomorph '' P' = P := by
    dsimp only [P',P,f]
    rw [image_union, image_image, image_image]
    rfl
  have hC : C = frontier K := euclideanHomeomorph.image_frontier K'
  have hend : endpt a₁ ≠ endpt a₂ := (exits a₁).distinct_exits h (exits a₂) hQ hcover hoff (Or.inl he)
  have hne : (exits a₁).point ≠ (exits a₂).point := fun h =>
    hend (congrArg (euclideanHomeomorph ∘ (e : Plane → Plane)) h)
  obtain ⟨A,B,hAB,hm,hforward⟩ := drawing_cut_inside_iff h hgp hw hδ hs e hQ exits horder a₁ a₂ hne
  obtain ⟨hArc,hMeet⟩ := (exits a₁).join_at_vertex h (exits a₂) hQ he hv
  change Schoenflies.IsArcBetween (euclideanHomeomorph '' P') (endpt a₁) (endpt a₂) at hArc
  rw [hP] at hArc
  obtain ⟨hSep,hI,hO⟩ := chart_cut_inside_eq hw hδ hs e hQ
  change Schoenflies.IsSeparating (frontier K) at hSep
  rw [← hC] at hSep
  have hPC : P ∩ C ⊆ {endpt a₁,endpt a₂} := by
    rw [← hP]
    rintro v ⟨⟨z,hzP,ez⟩,⟨u,huC,eu⟩⟩
    have he : z = u := euclideanHomeomorph.injective (ez.trans eu.symm)
    have hzC : z ∈ frontier K' := he.symm ▸ huC
    subst v
    have hKc : IsCompact K' :=
      (isCompact_Icc.prod isCompact_Icc : IsCompact (cutRectangleWithCaps w δ)).image_of_continuousOn
        (e.continuousOn.mono hQ)
    have hzK := hKc.isClosed.closure_eq ▸ frontier_subset_closure hzC
    have hh : z ∈ ({e (exits a₁).point,e (exits a₂).point} : Set Plane) := hMeet ▸ ⟨hzP,hzK⟩
    rcases mem_insert_iff.mp hh with rfl | rfl
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ rfl
  have hPI : Disjoint P (Schoenflies.inside C) := by
    rw [hC,hI,disjoint_left,← hP]
    rintro _ ⟨z,hz,rfl⟩ hfz
    have hu := euclideanHomeomorph.injective.mem_set_image.mp hfz
    rcases hz with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩
    · exact (exits a₁).openCut _ ht hu
    · exact (exits a₂).openCut _ ht hu
  obtain ⟨W,V,hJ,hWV,hW,hV,_,hother⟩ :=
    exterior_crosscut_region hSep hAB.fst hArc hAB.fst_subset hPC hPI
  have hV' : V ⊆ Kᶜ \ P := by rwa [hC,hO] at hV
  have hW' : euclideanHomeomorph '' (e '' cutRectangleInteriorWithCaps w δ) ⊆ W := by
    rwa [hC,hI] at hW
  let x := exits a₁
  let y := exits a₂
  have hxQ : x.point ∈ cutRectangleWithCaps w δ := ⟨Ioo_subset_Icc_self x.horizontal,by
    have h := x.vertical
    change x.point.2 = δ ∨ x.point.2 = -δ at h
    change -δ ≤ x.point.2 ∧ x.point.2 ≤ δ
    rcases h with h | h <;> rw [h] <;> constructor <;> linarith⟩
  have hxSide := first_leg_region_at_exit h x y hδ hQ heq (hjac _ hxQ) hend hAB.fst
    (hforward.mono fun _ ht => ht.1) hW' (A ∪ P) hJ hWV rfl
  obtain ⟨E,heE,hsE,hlocal⟩ := first_leg_normal_chart h x y hQ he hv A
    hAB.fst.isArc.isClosed (hC ▸ hAB.fst_subset)
  have hnear : ∀ᶠ q : ℝ in 𝓝[<] x.parameter, q ∈ Ioo 0 x.parameter :=
    Ioo_mem_nhdsLT x.parameter_mem.1
  obtain ⟨q,hq,hqSide⟩ := (hnear.and hxSide).exists
  have hq' : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), euclideanHomeomorph (E (q,-u)) ∈ W := by
    rw [heE]
    exact hqSide
  have hside := normal_chart_transport_sides E (A ∪ P) W V hJ hWV
    (Ioo 0 x.parameter) isPreconnected_Ioo hsE hlocal hq (Or.inl hq')
  have hsecond := second_leg_opposite_normal_region h x y hQ he hv A hAB.fst.isArc.isClosed
    (hC ▸ hAB.fst_subset) W V hJ hWV (fun t ht => by
      rw [← heE]
      exact (hside t ht).2)
  refine ⟨A,W,V,hC ▸ hAB.fst_subset,hAB.fst.isArc.isClosed,hJ,hWV,hV',?_,hsecond,?_⟩
  · rw [← heE]
    exact hside
  · intro l hl₁ hl₂
    have hne₁ := ((exits a₁).distinct_exits h (exits l) hQ hcover hoff hl₁).symm
    have hne₂ := ((exits a₂).distinct_exits h (exits l) hQ hcover hoff hl₂).symm
    have hmem : endpt l ∈ C := by
      let z := (exits l).point
      have hzside : z.2 = δ ∨ z.2 = -δ := (exits l).vertical
      have hzc : z ∈ cutRectangleWithCaps w δ := ⟨Ioo_subset_Icc_self (exits l).horizontal, by
        rcases hzside with hh | hh <;> rw [hh] <;> constructor <;> linarith⟩
      have hzn : z ∉ cutRectangleInteriorWithCaps w δ := by
        intro hh
        rcases (exits l).vertical with hz | hz
        · exact hh.2.2.ne hz
        · exact hh.2.1.ne hz.symm
      change endpt l ∈ euclideanHomeomorph '' frontier K'
      rw [chart_cutRectangle_frontier e hQ,cutRectangle_frontier]
      exact ⟨e z,mem_image_of_mem _ ⟨hzc,hzn⟩,rfl⟩
    have hh := exterior_region_at_exit hδ e hQ (exits l).horizontal (exits l).vertical
      (show C = euclideanHomeomorph '' frontier K' from rfl) hAB hArc.isArc.isClosed hPC hJ hWV hW' hother
      hmem hne₁ hne₂
    have hf : Continuous (f l) :=
      euclideanHomeomorph.continuous.comp (outwardArc_contDiff h l.vertex l.edge).continuous
    have hExit : f l (exits l).parameter = endpt l := by
      exact congrArg euclideanHomeomorph ((exits l).exit_maps hQ).symm
    have hh_end : ∀ᶠ v in 𝓝 (endpt l), v ∉ K →
        if endpt l ∈ A then v ∈ V else v ∈ W := hh
    have hh' : ∀ᶠ t in 𝓝 (exits l).parameter, f l t ∉ K →
        if endpt l ∈ A then f l t ∈ V else f l t ∈ W := hf.continuousAt (by rwa [hExit])
    have ht : ∀ᶠ t : ℝ in 𝓝[<] (exits l).parameter, t ∈ Ioo 0 (exits l).parameter :=
      Ioo_mem_nhdsLT (exits l).parameter_mem.1
    have hcmp : endpt l ∈ A ↔ inside (tangentialDrawingPattern h hgp) r.val
        (a₁.edge.val,a₁.vertex.val) (a₂.edge.val,a₂.vertex.val) (l.edge.val,l.vertex.val) = true := by
      exact (show endpt l ∈ A ↔ endpt l ∈ A \ {endpt a₁,endpt a₂} from
        ⟨fun h => ⟨h,fun hl => (mem_insert_iff.mp hl).elim hne₁ hne₂⟩,fun h => h.1⟩).trans (hm l)
    filter_upwards [hh'.filter_mono nhdsWithin_le_nhds, ht] with t hh' ht
    have hnot : f l t ∉ K := by
      intro hK
      exact ht.2.ne ((exits l).closedCut _ (Ioo_subset_Icc_self ht) |>.mp
        (euclideanHomeomorph.injective.mem_set_image.mp hK))
    simpa only [hcmp] using hh' hnot

#print axioms drawing_exterior_regions

end ThrackleGeometry
