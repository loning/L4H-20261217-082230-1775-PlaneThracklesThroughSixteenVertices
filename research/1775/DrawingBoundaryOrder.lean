import CutLegSide
import CutAvoidCrossings
import ExteriorMeetsLeg

open Set SmoothCrossings Thrackle

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

private theorem cut_long_side_sign {δ : ℝ} {P : Prop} [Decidable P]
    (y : ℝ) (hy : y = if P then δ else -δ) : y = δ ∨ y = -δ := by
  by_cases h : P <;> simp [h] at hy <;> simp [hy]

private inductive LegExitLocation (h : drawing30 p a b c) {r : Fin m} (l : DrawingLeg a b r)
    (δ τ : ℝ) (exit : Fin m → Fin n → ℝ) (e : OpenPartialHomeomorph Plane Plane) (z : Plane) : Prop
  | crossing (hind : independent a b l.edge r)
      (hx : |z.1 - (meeting h l.edge r).2| < τ)
      (hy : z.2 = if (l.vertex = a l.edge) = (crossingSign h l.edge r = 1) then δ else -δ)
  | corner (u : Fin n) (hi : incident a b u l.edge) (hr : incident a b u r)
      (hz : z = e.symm (outwardArc a c u l.edge (exit l.edge u)))
      (hx : |z.1 - (if a r = u then 0 else 1)| < τ)

private theorem LegExitLocation.author_place
    (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ) {r : Fin m} {l : DrawingLeg a b r}
    {δ τ : ℝ} {exit : Fin m → Fin n → ℝ} {e : OpenPartialHomeomorph Plane Plane} {z : Plane}
    (hδ : 0 < δ) (hτ : τ < 1-τ)
    (hmid : ∀ i : Fin m, i ≠ r → independent a b i r → ∀ x : ℝ,
        |x - (meeting h i r).2| < τ → τ < x ∧ x < 1-τ)
    (loc : LegExitLocation h l δ τ exit e z) :
    cutExitPlace τ (1-τ) z = place (tangentialDrawingPattern h hgp) r.val l.edge.val l.vertex.val := by
  cases loc with
  | crossing hi hx hy =>
    have hm := hmid _ l.edge_ne_cut hi _ hx
    exact cutExitPlace_crossing h hgp l hi hδ z ⟨hm.1.le,hm.2.le⟩ hy
  | corner u hi hr hz hx =>
    exact cutExitPlace_corner h hgp l hi hr hτ z hx

/-- The clockwise distance around one cut realizes the author's exact
linear order on every pair of exterior legs. -/
theorem drawing_cut_boundary_precedes (h : drawing30 p a b c)
    (hgp : noTripleOn c Finset.univ) (r : Fin m) :
    ∃ (w δ s : ℝ) (e : OpenPartialHomeomorph Plane Plane),
      0 < w ∧ 0 < δ ∧ s ∈ Ioo (-w) (1+w) ∧
      (e : Plane → Plane) = normalCoordinates (c r) ∧
      cutRectangleWithCaps w δ ⊆ e.source ∧
      (∀ z ∈ cutRectangleWithCaps w δ, 0 <
        crossingDet (fderiv ℝ e z (1,0)) (fderiv ℝ e z (0,1))) ∧
      c r '' Icc 0 1 ⊆ e '' cutRectangleInteriorWithCaps w δ ∧
      (∀ v, v ≠ a r → v ≠ b r → p v ∉ e '' cutRectangleWithCaps w δ) ∧
      (∀ i j, i ≠ r → j ≠ r → i ≠ j → independent a b i j →
        c i (meeting h i j).1 ∉ e '' cutRectangleWithCaps w δ) ∧
      ∃ exits : ∀ l : DrawingLeg a b r, CutLegExit l c w δ e,
        (∀ (l : DrawingLeg a b r) (j : Fin m), j ≠ r → l.edge ≠ j → independent a b l.edge j → (
          meetsLeg (tangentialDrawingPattern h hgp) r.val l.edge.val l.vertex.val j.val = true ↔
            outwardParameter a l.vertex l.edge (meeting h l.edge j).1 ∈ Ioo 0 (exits l).parameter)) ∧
        ∀ l k : DrawingLeg a b r,
          precedes (tangentialDrawingPattern h hgp) r.val l.edge.val l.vertex.val k.edge.val k.vertex.val = true ↔
            cutBoundaryDistance w δ s (exits l).point < cutBoundaryDistance w δ s (exits k).point := by
  classical
  obtain ⟨O,hO,hgO,hvO,hmeetO⟩ := cut_avoids_other_crossings_and_vertices h hgp r
  obtain ⟨τ,hτ,hhalf,hsep,hmid⟩ := crossing_position_tolerance h r
  obtain ⟨w,δ,e,exit,hw,hδ,he,hQ,hJac,hcover,hO',hcross,hcap,hcorner⟩ :=
    drawing_cut_corner_boundary_iff h r τ hτ hO hgO
  have hoff (i j : Fin m) (hi : i ≠ r) (hj : j ≠ r) (hij : i ≠ j)
      (hind : independent a b i j) : c i (meeting h i j).1 ∉ e '' cutRectangleWithCaps w δ :=
    fun hmem => hmeetO i j hi hj hij hind (hO' hmem)
  let Meets (l : DrawingLeg a b r) (z : CutLegExit l c w δ e) :=
    ∀ j : Fin m, j ≠ r → l.edge ≠ j → independent a b l.edge j → (
      meetsLeg (tangentialDrawingPattern h hgp) r.val l.edge.val l.vertex.val j.val = true ↔
        outwardParameter a l.vertex l.edge (meeting h l.edge j).1 ∈ Ioo 0 z.parameter)
  have hexit (l : DrawingLeg a b r) :
      ∃ z : CutLegExit l c w δ e, LegExitLocation h l δ τ exit e z.point ∧ Meets l z := by
    by_cases hi : independent a b l.edge r
    · obtain ⟨x,hx,y,hy,hxs,hys,hxd,hyd,hxw,hyw,hxc,hyc,hc,ho⟩ := hcross l.edge l.edge_ne_cut hi
      obtain ⟨z,hp,hz⟩ := independent_cut_leg_exit l hw e (crossingSign h l.edge r)
        ⟨hx.1,hx.2.trans (hy.1.trans hy.2)⟩ ⟨hx.1.trans (hx.2.trans hy.1),hy.2⟩ (hx.2.trans hy.1)
        hxs hys hxd hyd hxw hyw hc ho
      refine ⟨z, .crossing hi ?_ ?_,?_⟩
      · rw [hz]
        split <;> assumption
      · rw [hz]
        by_cases hv : l.vertex = a l.edge
        · rw [ite_eq_left hv.symm]
          by_cases hs : crossingSign h l.edge r = 1
          · have hEq : (l.vertex = a l.edge) = (crossingSign h l.edge r = 1) :=
              propext ⟨fun _ => hs, fun _ => hv⟩
            simpa only [ite_eq_left hEq, ite_eq_left hs] using hxs
          · have hNe : ¬ (l.vertex = a l.edge) = (crossingSign h l.edge r = 1) :=
              fun he => hs (he.mp hv)
            simpa only [ite_eq_right hNe, ite_eq_right hs] using hxs
        · rw [ite_eq_right (Ne.symm hv)]
          by_cases hs : crossingSign h l.edge r = 1
          · have hn : ¬ (l.vertex = a l.edge) = (crossingSign h l.edge r = 1) :=
              fun he => hv (he.mpr hs)
            simpa only [ite_eq_right hn, ite_eq_left hs] using hys
          · have hn : (l.vertex = a l.edge) = (crossingSign h l.edge r = 1) :=
              propext ⟨fun h => (hv h).elim, fun h => (hs h).elim⟩
            simpa only [ite_eq_left hn, ite_eq_right hs] using hys
      · intro j hj hij hij'
        have hm := (meeting_interior h hij hij').1
        have hmiss := hoff l.edge j l.edge_ne_cut hj hij hij'
        have hpar : (meeting h l.edge j).1 ∉ Icc x y :=
          fun ht => hmiss ((hc _ (Ioo_subset_Icc_self hm)).mpr ht)
        rw [hp, exterior_crossing_parameter_independent h hgp hi l.vertex hx hy hpar]
        exact ⟨fun hlt => ⟨(outwardParameter_interior l.vertex l.edge hm).1,hlt⟩, fun ht => ht.2⟩
    · obtain ⟨u,hu,hur⟩ := shared_vertex_of_not_independent hi
      obtain ⟨hx,hxs,hxd,hxw,hxc,hc,ho⟩ := hcap l.edge u l.edge_ne_cut hu hur
      obtain ⟨z,hp,hz⟩ := adjacent_cut_leg_exit h l hu hur e hx (cut_long_side_sign _ hxs) hxd hxw hc ho
      refine ⟨z,.corner u hu hur hz (by rw [hz]; exact hxc),?_⟩
      intro j hj hij hij'
      have hm := (meeting_interior h hij hij').1
      have hpar := Ioo_subset_Icc_self hm
      have hmiss := hoff l.edge j l.edge_ne_cut hj hij hij'
      have hne : u ≠ l.vertex := by
        intro he
        rcases hur with ht | ht
        · exact l.awayTail (he.symm.trans ht.symm)
        · exact l.awayHead (he.symm.trans ht.symm)
      have hparam : outwardParameter a u l.edge (meeting h l.edge j).1 ∉ Icc 0 (exit l.edge u) := by
        intro ht
        have hhere := (hc _ (outwardParameter_maps u l.edge hpar)).mpr ht
        rw [outwardArc_eq_parameter, outwardParameter_involutive] at hhere
        exact hmiss hhere
      rw [hp, exterior_crossing_parameter_adjacent h hgp hu hur l.incidence hne hparam hpar]
      exact ⟨fun hlt => ⟨(outwardParameter_interior l.vertex l.edge hm).1,hlt⟩, fun ht => ht.2⟩
  choose exits hloc hmeets using hexit
  refine ⟨w,δ,τ,e,hw,hδ,⟨by linarith,by linarith⟩,he,hQ,hJac,hcover,
    (fun v hv hv' hmem => hvO v hv hv' (hO' hmem)),hoff,exits,hmeets,?_⟩
  intro l k
  let P := tangentialDrawingPattern h hgp
  let z := (exits l).point
  let u := (exits k).point
  have hl := (hloc l).author_place h hgp hδ hhalf hmid
  have hk := (hloc k).author_place h hgp hδ hhalf hmid
  change precedes P r.val l.edge.val l.vertex.val k.edge.val k.vertex.val = true ↔
    cutBoundaryDistance w δ τ z < cutBoundaryDistance w δ τ u
  rw [cutBoundaryDistance_lt_iff hδ hhalf z u (exits l).horizontal (exits k).horizontal
    (exits l).vertical (exits k).vertical, hl, hk]
  let A := place P r.val l.edge.val l.vertex.val
  let B := place P r.val k.edge.val k.vertex.val
  change precedes P r.val l.edge.val l.vertex.val k.edge.val k.vertex.val = true ↔
    A.item < B.item ∨ (A = B ∧ match A with
      | .left => z.1 < u.1
      | .right => u.1 < z.1
      | .cornerY => cornerExitBefore false z u
      | .cornerX => cornerExitBefore true z u)
  change cutExitPlace τ (1-τ) z = A at hl
  change cutExitPlace τ (1-τ) u = B at hk
  by_cases hAB : A.item < B.item
  · have hp : precedes P r.val l.edge.val l.vertex.val k.edge.val k.vertex.val = true :=
      ite_eq_left hAB
    exact ⟨fun _ => Or.inl hAB, fun _ => hp⟩
  by_cases hBA : B.item < A.item
  · have hp : precedes P r.val l.edge.val l.vertex.val k.edge.val k.vertex.val = false := by
      unfold precedes
      rw [ite_eq_right hAB, ite_eq_left hBA]
    rw [hp]
    exact ⟨fun hf => (Bool.false_ne_true hf).elim, fun H =>
      (H.elim hAB (fun h => (ne_of_gt hBA) (congrArg Place.item h.1))).elim⟩
  have hItem : A.item = B.item := le_antisymm (le_of_not_gt hBA) (le_of_not_gt hAB)
  have hEq : A = B := by
    revert hItem
    generalize A = a'
    generalize B = b'
    cases a' <;> cases b' <;> simp [Place.item]
  unfold precedes
  rw [ite_eq_right hAB, ite_eq_right hBA]
  simp only [← hEq, lt_irrefl, false_or, true_and]
  have ha : place P r.val l.edge.val l.vertex.val = A := rfl
  have hb : place P r.val k.edge.val k.vertex.val = A := hEq.symm
  have ha' : cutExitPlace τ (1-τ) z = A := hl
  have hb' : cutExitPlace τ (1-τ) u = A := hk.trans hEq.symm
  rw [ha]
  cases hA : A
  all_goals
    rw [hA] at ha hb ha' hb'
  case left =>
    have hv : z.2 = u.2 :=
      (cutExitPlace_left_vertical hδ (exits l).vertical ha').trans
        (cutExitPlace_left_vertical hδ (exits k).vertical hb').symm
    cases hloc l with
    | crossing hi hx hy =>
      cases hloc k with
      | crossing hj hx' hy' =>
        exact crossing_exit_lt_iff h hgp l.edge_ne_cut k.edge_ne_cut hi hj
          (fun he => congrArg Prod.fst ((exits l).point_eq_of_same_side h (exits k) he
            (crossing_leg_on_same_side h he hδ hy hy' hv)))
          (fun he => hsep _ _ he _ _ hx hx') (fun he => hsep _ _ he _ _ hx' hx)
      | corner v hv hvr _ _ =>
        rw [drawingPattern_place_corner h hgp k.edge_ne_cut hv hvr] at hb
        split at hb <;> contradiction
    | corner v hv hvr _ _ =>
      rw [drawingPattern_place_corner h hgp l.edge_ne_cut hv hvr] at ha
      split at ha <;> contradiction
  case right =>
    have hv : u.2 = z.2 :=
      (cutExitPlace_right_vertical hδ (exits k).vertical hb').trans
        (cutExitPlace_right_vertical hδ (exits l).vertical ha').symm
    cases hloc l with
    | crossing hi hx hy =>
      cases hloc k with
      | crossing hj hx' hy' =>
        exact crossing_exit_lt_iff h hgp k.edge_ne_cut l.edge_ne_cut hj hi
          (fun he => congrArg Prod.fst ((exits k).point_eq_of_same_side h (exits l) he
            (crossing_leg_on_same_side h he hδ hy' hy hv)))
          (fun he => hsep _ _ he _ _ hx' hx) (fun he => hsep _ _ he _ _ hx hx')
      | corner v hv hvr _ _ =>
        rw [drawingPattern_place_corner h hgp k.edge_ne_cut hv hvr] at hb
        split at hb <;> contradiction
    | corner v hv hvr _ _ =>
      rw [drawingPattern_place_corner h hgp l.edge_ne_cut hv hvr] at ha
      split at ha <;> contradiction
  case cornerY =>
    have onHead (q : DrawingLeg a b r)
        (hq : place P r.val q.edge.val q.vertex.val = .cornerY) :
        incident a b (b r) q.edge ∧
          (exits q).point = e.symm (outwardArc a c (b r) q.edge (exit q.edge (b r))) := by
      cases hloc q with
      | crossing hi _ _ =>
        rw [drawingPattern_place_independent h hgp hi] at hq
        split at hq <;> contradiction
      | corner v hv hr hz _ =>
        rw [drawingPattern_place_corner h hgp q.edge_ne_cut hv hr] at hq
        have ht : a r ≠ v := by
          intro ha
          rw [ite_eq_left ha] at hq
          contradiction
        have he := hr.resolve_left ht
        exact ⟨he ▸ hv, he ▸ hz⟩
    obtain ⟨hi,hz⟩ := onHead l ha
    obtain ⟨hj,hu⟩ := onHead k hb
    dsimp only
    dsimp only [z,u]
    rw [decide_eq_true_eq, instance_head, hz, hu]
    exact (drawing_corner_rank_iff h e exit
      (fun hne => hcorner l.edge k.edge (b r) hne l.edge_ne_cut k.edge_ne_cut hi hj (Or.inr rfl))).trans
      (by rw [decide_eq_false (h.2.1 r).ne])
  case cornerX =>
    have onTail (q : DrawingLeg a b r)
        (hq : place P r.val q.edge.val q.vertex.val = .cornerX) :
        incident a b (a r) q.edge ∧
          (exits q).point = e.symm (outwardArc a c (a r) q.edge (exit q.edge (a r))) := by
      cases hloc q with
      | crossing hi _ _ =>
        rw [drawingPattern_place_independent h hgp hi] at hq
        split at hq <;> contradiction
      | corner v hv hr hz _ =>
        rw [drawingPattern_place_corner h hgp q.edge_ne_cut hv hr] at hq
        have ht : a r = v := by
          by_contra hn
          rw [ite_eq_right hn] at hq
          contradiction
        exact ⟨ht.symm ▸ hv, ht.symm ▸ hz⟩
    obtain ⟨hi,hz⟩ := onTail l ha
    obtain ⟨hj,hu⟩ := onTail k hb
    dsimp only
    dsimp only [z,u]
    rw [decide_eq_true_eq, instance_tail, hz, hu]
    exact (drawing_corner_rank_iff h e exit
      (fun hne => hcorner l.edge k.edge (a r) hne l.edge_ne_cut k.edge_ne_cut hi hj (Or.inl rfl))).trans
      (by rw [decide_eq_true rfl])

#print axioms drawing_cut_boundary_precedes

end ThrackleGeometry
