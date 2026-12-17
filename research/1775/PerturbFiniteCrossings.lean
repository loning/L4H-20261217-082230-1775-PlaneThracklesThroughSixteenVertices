import LocalPerturbation
import AvoidFinitePoints

open Set Metric

namespace SmoothCrossings

/-- Translate one curve near its crossing with each curve of a finite family,
preserving each unique pairwise crossing and avoiding a finite set there. -/
theorem perturb_to_avoid_points_with_crossings {ι A : Type*} [Finite ι] [Finite A]
    (f : ι → ℝ → Plane) (g : ℝ → Plane) (s t : ι → ℝ)
    (p : A → Plane) (β : ℝ → ℝ)
    (hf : ∀ i, ContDiff ℝ 1 (f i)) (hg : ContDiff ℝ 1 g)
    (hs : ∀ i, s i ∈ Ioo 0 1) (ht : ∀ i, t i ∈ Ioo 0 1)
    (hnz : ∀ i, deriv g (t i) ≠ 0)
    (transverse : ∀ (i : ι) (r : ℝ), deriv (f i) (s i) ≠ r • deriv g (t i))
    (hmeet : ∀ i, f i (s i) = g (t i))
    (huniq : ∀ i (z : Plane), z.1 ∈ Icc 0 1 → z.2 ∈ Icc 0 1 →
      f i z.1 = g z.2 → z = (s i,t i))
    (A₀ : ι → Set ℝ) (hA₀ : ∀ i, IsOpen (A₀ i)) (hsA₀ : ∀ i, s i ∈ A₀ i)
    (B₀ : ι → Set ℝ) (hB₀ : ∀ i, IsOpen (B₀ i)) (htB₀ : ∀ i, t i ∈ B₀ i)
    (βbound : ∀ u ∈ Icc (0 : ℝ) 1, ‖β u‖ ≤ 1)
    (βone : ∀ i u, u ∈ B₀ i → β u = 1)
    (U : Set Plane) (hU : IsOpen U) (hzero : (0 : Plane) ∈ U) :
    ∃ v ∈ U, ∀ i, ∃ z : Plane,
      (z.1 ∈ Ioo 0 1 ∩ A₀ i ∧ z.2 ∈ Ioo 0 1 ∩ B₀ i) ∧
      (f i z.1 = g z.2 + β z.2 • v) ∧ (∀ a, f i z.1 ≠ p a) ∧
      (∀ w : Plane, w.1 ∈ Icc 0 1 → w.2 ∈ Icc 0 1 →
        f i w.1 = g w.2 + β w.2 • v → w = z) := by
  classical
  have perturb (i : ι) :=
    interior_crossing_stable_in_neighborhoods (f i) g (s i) (t i) (A₀ i) (B₀ i)
      (hA₀ i) (hsA₀ i) (hB₀ i)
      (htB₀ i) (hf i) hg (hs i) (ht i) (hnz i) (transverse i) (hmeet i) (huniq i)
  choose ε εpos hε using perturb
  let V := U ∩ ⋂ i, ball (0 : Plane) (ε i)
  have hV : IsOpen V := hU.inter (isOpen_iInter_of_finite fun _ => isOpen_ball)
  have h0 : (0 : Plane) ∈ V := ⟨hzero, mem_iInter.mpr fun i => mem_ball_self (εpos i)⟩
  obtain ⟨v,hv,havoids⟩ := exists_small_translation_avoiding_points g
    (hg.differentiable one_ne_zero) p V hV ⟨0,h0⟩
  have small (i : ι) (u : ℝ) (hu : u ∈ Icc 0 1) : ‖β u • v‖ < ε i := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (βbound u hu) (norm_nonneg v)).trans_lt
      (by simpa only [one_mul, ← dist_zero_right] using (Metric.mem_ball.mp (mem_iInter.mp hv.2 i)))
  have constant (i : ι) (u : ℝ) (hu : u ∈ B₀ i) : β u • v = v := by
    rw [βone i u hu, one_smul]
  refine ⟨v,hv.1,?_⟩
  intro i
  obtain ⟨z, hz, heq, hunique⟩ := hε i (fun u => β u • v) v (small i) (constant i)
  refine ⟨z, hz, heq, fun a => ?_, hunique⟩
  rw [heq, constant i z.2 hz.2.2]
  exact havoids a z.2

#print axioms perturb_to_avoid_points_with_crossings

end SmoothCrossings
