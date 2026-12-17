import PerturbFiniteCrossings
import SmoothCutoff
import FixedCrossing
import RegularCutoffTranslation
import TransverseBox
import AvoidVertices

open Set Metric

namespace SmoothCrossings

/-- A finite family of transverse crossings survives a perturbation of one arc.
Crossings in its interior avoid any prescribed finite set. Crossings at its
endpoints stay fixed. -/
theorem move_arc_crossings {ι V A : Type*} [Finite ι] [Finite V] [Finite A]
    (f : ι → ℝ → Plane) (g : ℝ → Plane) (s t : ι → ℝ)
    (p : V → Plane) (avoid : A → Plane)
    (hf : ∀ i, ContDiff ℝ 1 (f i))
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (hinj : InjOn g (Icc 0 1)) (hnz : ∀ u ∈ Icc (0 : ℝ) 1, deriv g u ≠ 0)
    (havoid : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v, g u ≠ p v)
    (hs : ∀ i, s i ∈ Icc 0 1) (ht : ∀ i, t i ∈ Icc 0 1)
    (hsint : ∀ i, t i ∈ Ioo 0 1 → s i ∈ Ioo 0 1)
    (hmeet : ∀ i, f i (s i) = g (t i))
    (htrans : ∀ (i : ι) (r : ℝ), deriv (f i) (s i) ≠ r • deriv g (t i))
    (hunique : ∀ i (z : Plane), z.1 ∈ Icc 0 1 → z.2 ∈ Icc 0 1 →
      f i z.1 = g z.2 → z = (s i,t i)) :
    ∃ g' : ℝ → Plane,
      g' 0 = g 0 ∧ g' 1 = g 1 ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g' ∧ InjOn g' (Icc 0 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, deriv g' u ≠ 0) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, ∀ v, g' u ≠ p v) ∧
      ∀ i, ∃ z : Plane, z.1 ∈ Icc 0 1 ∧ z.2 ∈ Icc 0 1 ∧ f i z.1 = g' z.2 ∧
        (∀ r : ℝ, deriv (f i) z.1 ≠ r • deriv g' z.2) ∧
        (t i ∈ Ioo 0 1 → ∀ a, f i z.1 ≠ avoid a) ∧
        (t i ∉ Ioo 0 1 → z = (s i,t i)) ∧
        ∀ w : Plane, w.1 ∈ Icc 0 1 → w.2 ∈ Icc 0 1 →
          f i w.1 = g' w.2 → w = z := by
  classical
  let Inside := {i // t i ∈ Ioo 0 1}
  let Outside := {i // t i ∉ Ioo 0 1}
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by simp)
  obtain ⟨β,hβ,hβrange,⟨O,hO,hO₀,hO₁,hzero⟩,hplateau⟩ :=
    exists_smooth_cutoff (fun i : Inside => t i.1) Subtype.property
  have hβ₁ : ContDiff ℝ 1 β := hβ.of_le (by simp)
  have hβbound (u : ℝ) : ‖β u‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hβrange u).1]
    exact (hβrange u).2
  have ofOutside (i : Outside) : t i.1 ∈ O := by
    rcases (ht i.1).1.eq_or_lt with h | h
    · exact h ▸ hO₀
    rcases (ht i.1).2.lt_or_eq with h' | h'
    · exact (i.2 ⟨h,h'⟩).elim
    · exact h'.symm ▸ hO₁
  obtain ⟨δ,hδ,hregular⟩ := cutoff_translation_preserves_regular_arc g β hg₁ hβ₁ hinj hnz
  obtain ⟨ε,hε,hvertices⟩ := cutoff_preserves_vertex_avoidance g p hg₁.continuous
    havoid O hO hO₀ hO₁
  choose η hη hfixed using fun i : Outside =>
    crossing_stable_when_locally_fixed (f i.1) g (s i.1) (t i.1) O hO (ofOutside i)
      (hf i.1).continuous hg₁.continuous (hmeet i.1) (hunique i.1)
  choose U W hU hW hsU htW htransU using fun i : Inside =>
    transverse_in_open_box (f i.1) g (s i.1) (t i.1) (hf i.1) hg₁
      (hnz _ (ht i.1)) (htrans i.1)
  choose B hB htB hβB using hplateau
  let N : Set Plane := (ball 0 δ ∩ ball 0 ε) ∩ ⋂ i : Outside, ball 0 (η i)
  have hN : IsOpen N := (isOpen_ball.inter isOpen_ball).inter
    (isOpen_iInter_of_finite fun _ => isOpen_ball)
  have hN₀ : (0 : Plane) ∈ N := ⟨⟨mem_ball_self hδ,mem_ball_self hε⟩,
    mem_iInter.mpr fun i => mem_ball_self (hη i)⟩
  obtain ⟨v,hv,hvmeet⟩ := perturb_to_avoid_points_with_crossings
    (fun i : Inside => f i.1) g (fun i => s i.1) (fun i => t i.1)
    avoid β (fun i => hf i.1) hg₁ (fun i => hsint i.1 i.2) Subtype.property
    (fun i => hnz _ (ht i.1)) (fun i => htrans i.1) (fun i => hmeet i.1)
    (fun i => hunique i.1) U hU hsU
    (fun i => W i ∩ B i) (fun i => (hW i).inter (hB i)) (fun i => ⟨htW i, htB i⟩)
    (fun u _ => hβbound u) (fun i u hu => hβB i u hu.2) N hN hN₀
  have hOzero (u : ℝ) (hu : u ∈ O) : β u = 0 := hzero hu
  have dsmall {e : ℝ} (hv' : v ∈ ball 0 e) (u : ℝ) :
      ‖β u • v‖ < e := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (hβbound u) (norm_nonneg v)).trans_lt
      (by simpa only [mem_ball, dist_zero_right, one_mul] using hv')
  have hd0 (u : ℝ) (hu : u ∈ O) : β u • v = 0 := by rw [hOzero u hu, zero_smul]
  obtain ⟨hinj',hnz'⟩ := hregular v (by simpa only [mem_ball,dist_zero_right] using hv.1.1)
  refine ⟨fun u => g u + β u • v, by simp only [hd0 0 hO₀,add_zero],
    by simp only [hd0 1 hO₁,add_zero], hg.add (hβ.smul contDiff_const), hinj', hnz',
    hvertices (fun u => β u • v) (fun u _ => dsmall hv.1.2 u) hd0, ?_⟩
  intro i
  by_cases hi : t i ∈ Ioo 0 1
  · let j : Inside := ⟨i,hi⟩
    obtain ⟨z,hz,he,havoid',hu⟩ := hvmeet j
    have hzderiv := deriv_cutoff_of_locally_constant g β v (B j) (hB j)
      hz.2.2.2 (hβB j)
    refine ⟨z,Ioo_subset_Icc_self hz.1.1,Ioo_subset_Icc_self hz.2.1,he,
      ?_,fun _ => havoid',fun hn => (hn hi).elim,hu⟩
    rw [hzderiv]
    exact htransU j _ hz.1.2 _ hz.2.2.1
  · let j : Outside := ⟨i,hi⟩
    obtain ⟨he,hu⟩ := hfixed j (fun u => β u • v)
      (fun u _ => dsmall (mem_iInter.mp hv.2 j) u) hd0
    refine ⟨(s i,t i),hs i,ht i,he,?_,fun h => (hi h).elim,fun _ => rfl,hu⟩
    rw [deriv_cutoff_of_locally_constant g β v O hO (ofOutside j) hOzero]
    exact htrans i

#print axioms move_arc_crossings

end SmoothCrossings
