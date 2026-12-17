import TwoRayNormalSide

open Set SmoothCrossings
open scoped Topology

namespace ThrackleGeometry

/-- Along the first ray near a corner, the positive normal reaches the
region between the two rays in counterclockwise order. -/
theorem two_ray_first_normal_region (f g : ℝ → Plane)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (e : OpenPartialHomeomorph Plane Plane) (he : (0,0) ∈ e.source)
    (heq : (e : Plane → Plane) = (fun z => f z.1 + (g z.2 - g 0)))
    (hd : crossingDet (deriv f 0) (deriv g 0) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) {V W : Set Schoenflies.Plane}
    (hV : (euclideanHomeomorph ∘ e) '' (Ioo (0 : ℝ) ε ×ˢ Ioo (0 : ℝ) ε) ⊆ V)
    (hW : (euclideanHomeomorph ∘ e) '' (
        (Ioo (-ε) 0 ×ˢ Ioo (-ε) ε) ∪ (Ioo (-ε) ε ×ˢ Ioo (-ε) 0)) ⊆ W) :
    ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      euclideanHomeomorph (normalCoordinates f (x,t)) ∈
        if 0 < crossingDet (deriv f 0) (deriv g 0) then V else W := by
  let D (x : ℝ) := crossingDet (deriv f x) (deriv g 0)
  have hD : Continuous D := by
    have hF := hf.continuous_deriv (by decide)
    exact ((hF.fst.mul continuous_const).sub (hF.snd.mul continuous_const))
  have hside : ∀ᶠ x in 𝓝 (0 : ℝ), D x ≠ 0 ∧ (0 < D x ↔ 0 < D 0) := by
    rcases lt_or_gt_of_ne hd with hn | hp
    · have hneg : ∀ᶠ x in 𝓝 (0 : ℝ), D x < 0 := hD.continuousAt (Iio_mem_nhds hn)
      exact hneg.mono fun x hx => ⟨hx.ne, iff_of_false hx.not_gt hn.not_gt⟩
    · have hpos : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < D x := hD.continuousAt (Ioi_mem_nhds hp)
      exact hpos.mono fun x hx => ⟨hx.ne', iff_of_true hx hp⟩
  have hsource : ∀ᶠ x : ℝ in 𝓝 (0 : ℝ), (x,0) ∈ e.source :=
    (continuous_id.prodMk continuous_const).continuousAt (e.open_source.mem_nhds he)
  filter_upwards [hside.filter_mono nhdsWithin_le_nhds, hsource.filter_mono nhdsWithin_le_nhds,
    Ioo_mem_nhdsGT hε] with x hx hs hxe
  let N (t : ℝ) := normalCoordinates f (x,t)
  have hN : Continuous N := by
    change Continuous (fun t : ℝ => f x + t • quarterTurn (deriv f x))
    fun_prop
  have hNz : N 0 = e (x,0) := by rw [heq]; simp [N,normalCoordinates]
  have htarget : N 0 ∈ e.target := hNz.symm ▸ e.map_source hs
  have hC : ContinuousAt (e.symm ∘ N) 0 := (e.symm.continuousAt htarget).comp hN.continuousAt
  have hsymm : (e.symm ∘ N) 0 = (x,0) := by rw [Function.comp_apply,hNz,e.left_inv hs]
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, e.symm (N t) ∈ Ioo (0 : ℝ) ε ×ˢ Ioo (-ε) ε :=
    hC ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (hsymm.symm ▸
      (show (x,0) ∈ Ioo (0 : ℝ) ε ×ˢ Ioo (-ε) ε from ⟨hxe,neg_neg_of_pos hε,hε⟩)))
  have hnormal := two_ray_first_normal_side f g x hf.contDiffAt hg.contDiffAt e hs heq hx.1
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,hnormal] with t ht hn
  let z := e.symm (N t)
  have hE : (euclideanHomeomorph ∘ e) z = euclideanHomeomorph (N t) :=
    congrArg euclideanHomeomorph (e.right_inv hn.1)
  change euclideanHomeomorph (N t) ∈ if 0 < D 0 then V else W
  by_cases hp : 0 < D 0
  · rw [ite_eq_left hp,← hE]
    exact hV ⟨z,⟨ht.1,(hn.2.1.mpr (hx.2.mpr hp)),ht.2.2⟩,rfl⟩
  · rw [ite_eq_right hp,← hE]
    have hneg : D x < 0 := lt_of_le_of_ne (le_of_not_gt fun hd => hp (hx.2.mp hd)) hx.1
    exact hW ⟨z,Or.inr ⟨⟨(neg_neg_of_pos hε).trans ht.1.1,ht.1.2⟩,
      ht.2.1,hn.2.2.mpr hneg⟩,rfl⟩

#print axioms two_ray_first_normal_region


/-- Along the second ray near a corner, the positive normal reaches the
complement of the counterclockwise sector from the first to the second ray. -/
theorem two_ray_second_normal_region (f g : ℝ → Plane)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hfg : f 0 = g 0)
    (e : OpenPartialHomeomorph Plane Plane) (he : (0,0) ∈ e.source)
    (heq : (e : Plane → Plane) = (fun z => f z.1 + (g z.2 - g 0)))
    (hd : crossingDet (deriv f 0) (deriv g 0) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) {V W : Set Schoenflies.Plane}
    (hV : (euclideanHomeomorph ∘ e) '' (Ioo (0 : ℝ) ε ×ˢ Ioo (0 : ℝ) ε) ⊆ V)
    (hW : (euclideanHomeomorph ∘ e) '' (
        (Ioo (-ε) 0 ×ˢ Ioo (-ε) ε) ∪ (Ioo (-ε) ε ×ˢ Ioo (-ε) 0)) ⊆ W) :
    ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      euclideanHomeomorph (normalCoordinates g (x,t)) ∈
        if 0 < crossingDet (deriv f 0) (deriv g 0) then W else V := by
  let swap := Homeomorph.prodComm ℝ ℝ
  let E := swap.toOpenPartialHomeomorph.trans e
  have hE : (0,0) ∈ E.source := by
    change (0,0) ∈ (swap.toOpenPartialHomeomorph.trans e).source
    rw [OpenPartialHomeomorph.trans_source,Homeomorph.toOpenPartialHomeomorph_source]
    exact ⟨mem_univ _,he⟩
  have hEs (z : Plane) : E z = e (z.2,z.1) := rfl
  have hEq : (E : Plane → Plane) = fun z => g z.1 + (f z.2-f 0) := by
    funext z
    rw [hEs,heq,hfg]
    abel_nf
  have hpos : (euclideanHomeomorph ∘ E) '' (Ioo (0 : ℝ) ε ×ˢ Ioo (0 : ℝ) ε) ⊆ V := by
    rintro _ ⟨z,hz,rfl⟩
    exact hV ⟨(z.2,z.1),⟨hz.2,hz.1⟩,congrArg euclideanHomeomorph (hEs z).symm⟩
  have hneg : (euclideanHomeomorph ∘ E) '' ((Ioo (-ε) 0 ×ˢ Ioo (-ε) ε) ∪
      (Ioo (-ε) ε ×ˢ Ioo (-ε) 0)) ⊆ W := by
    rintro _ ⟨z,hz,rfl⟩
    refine hW ⟨(z.2,z.1),?_,congrArg euclideanHomeomorph (hEs z).symm⟩
    exact hz.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)
  have hswap : crossingDet (deriv g 0) (deriv f 0) =
      -crossingDet (deriv f 0) (deriv g 0) := crossingDet_swap_values _ _
  have hN := two_ray_first_normal_region g f hg hf E hE hEq
    (hswap.symm ▸ neg_ne_zero.mpr hd) hε hpos hneg
  have heq' : (if 0 < crossingDet (deriv g 0) (deriv f 0) then V else W) =
      (if 0 < crossingDet (deriv f 0) (deriv g 0) then W else V) := by
    rw [hswap]
    rcases lt_or_gt_of_ne hd with hn | hp
    · simp [hn,hn.not_gt]
    · simp [hp,hp.not_gt]
  rwa [heq'] at hN

#print axioms two_ray_second_normal_region

end ThrackleGeometry
