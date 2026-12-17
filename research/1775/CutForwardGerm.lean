import ChartCutWalk

open Set SmoothCrossings
open scoped Topology

namespace ThrackleGeometry

/-- A horizontal displacement in the clockwise direction from a long-side
point is immediately in the open forward arc, including at the start
of the boundary parametrization. -/
theorem cut_forward_arc_germ {w δ s : ℝ} (hw : 0 < w) (hδ : 0 < δ)
    (hs : s ∈ Ioo (-w) (1+w)) (e : OpenPartialHomeomorph Plane Plane)
    {z : Plane} (hx : z.1 ∈ Ioo (-w) (1+w)) (hy : z.2 = δ ∨ z.2 = -δ)
    {t : ℝ}
    {A : Set Schoenflies.Plane}
    (hA : ∀ u ∈ Ico (0 : ℝ) 1,
      euclideanHomeomorph (e (cutBoundaryWalk w δ s ((2*(1+2*w)+4*δ)*u))) ∈
        A \ {euclideanHomeomorph (e z),
          euclideanHomeomorph (e (cutBoundaryWalk w δ s ((2*(1+2*w)+4*δ)*t)))} ↔
      (if cutBoundaryDistance w δ s z / (2*(1+2*w)+4*δ) < t
       then cutBoundaryDistance w δ s z / (2*(1+2*w)+4*δ) < u ∧ u < t
       else cutBoundaryDistance w δ s z / (2*(1+2*w)+4*δ) < u ∨ u < t)) :
    let σ : ℝ := if 0 < z.2 then 1 else -1
    ∀ᶠ q : ℝ in 𝓝[>] (0 : ℝ),
      euclideanHomeomorph (e (z.1 + q*σ,z.2)) ∈
        A \ {euclideanHomeomorph (e z),
          euclideanHomeomorph (e (cutBoundaryWalk w δ s ((2*(1+2*w)+4*δ)*t)))} := by
  let L := 2*(1+2*w)+4*δ
  let r := cutBoundaryDistance w δ s z / L
  let σ : ℝ := if 0 < z.2 then 1 else -1
  let B (q : ℝ) : Plane := (z.1 + q*σ,z.2)
  have hL : 0 < L := by dsimp [L]; linarith
  have hnear : ∀ᶠ q : ℝ in 𝓝[>] (0 : ℝ), (B q).1 ∈ Ioo (-w) (1+w) := by
    have hc : Continuous (fun q : ℝ => (B q).1) := continuous_const.add (continuous_id.mul continuous_const)
    have hc₀ : ContinuousAt (fun q : ℝ => (B q).1) 0 := hc.continuousAt
    have hN : Ioo (-w) (1+w) ∈ 𝓝 ((B 0).1) := by
      change Ioo (-w) (1+w) ∈ 𝓝 (z.1 + 0*σ)
      simpa only [zero_mul,add_zero] using Ioo_mem_nhds hx.1 hx.2
    have he : ∀ᶠ q : ℝ in 𝓝 0, (B q).1 ∈ Ioo (-w) (1+w) := hc₀ hN
    exact he.filter_mono nhdsWithin_le_nhds
  have hD : ∀ᶠ q : ℝ in 𝓝[>] (0 : ℝ),
      cutBoundaryDistance w δ s (B q) = cutBoundaryDistance w δ s z + q := by
    have hpos : ∀ᶠ q : ℝ in 𝓝[>] (0 : ℝ), 0 < q := self_mem_nhdsWithin
    rcases hy with htop | hbot
    · have hσ : σ = 1 := ite_eq_left (htop.symm ▸ hδ)
      by_cases hz : z.1 < s
      · filter_upwards [hpos,Ioo_mem_nhdsGT (sub_pos.mpr hz)] with q hq hsmall
        have hlt : z.1+q < s := by linarith [hsmall.2]
        simp only [B,hσ,mul_one,cutBoundaryDistance,htop,hδ.not_gt,ite_false,hz,hlt,ite_true]
        ring
      · filter_upwards [hpos] with q hq
        have hlt : ¬ z.1+q < s := by linarith [le_of_not_gt hz]
        simp only [B,hσ,mul_one,cutBoundaryDistance,htop,hδ.not_gt,ite_false,hz,hlt]
        ring
    · have hσ : σ = -1 := ite_eq_right (hbot.symm ▸ (neg_nonpos.mpr hδ.le).not_gt)
      filter_upwards [hpos] with q _
      simp only [B,hσ,cutBoundaryDistance,hbot,neg_neg_of_pos hδ,ite_true]
      ring
  have hstep : ∀ᶠ q : ℝ in 𝓝[>] (0 : ℝ),
      r < r + q/L ∧ (r < t → r + q/L < t) := by
    have hpos : ∀ᶠ q : ℝ in 𝓝[>] (0 : ℝ), 0 < q := self_mem_nhdsWithin
    by_cases hrt : r < t
    · filter_upwards [hpos, Ioo_mem_nhdsGT (mul_pos (sub_pos.mpr hrt) hL)] with q hq hsmall
      have hlt : q/L < t-r := (div_lt_iff₀ hL).mpr hsmall.2
      exact ⟨lt_add_of_pos_right _ (div_pos hq hL),fun _ => by linarith⟩
    · exact hpos.mono fun _ hq => ⟨lt_add_of_pos_right _ (div_pos hq hL),fun h => (hrt h).elim⟩
  filter_upwards [hnear,hD,hstep] with q hq hD hstep
  have hi := chart_cut_walk_at_exit hw hδ hs e (B q) hq hy
  have hEq : cutBoundaryDistance w δ s (B q) / L = r + q/L := by rw [hD,add_div]
  have hmem := (hA _ hi.1).mpr ?_
  · rw [hi.2] at hmem
    exact hmem
  · change (if r < t then r < _ ∧ _ < t else r < _ ∨ _ < t)
    rw [hEq]
    split
    · rename_i hp
      exact ⟨hstep.1,hstep.2 hp⟩
    · exact Or.inl hstep.1

#print axioms cut_forward_arc_germ

end ThrackleGeometry
