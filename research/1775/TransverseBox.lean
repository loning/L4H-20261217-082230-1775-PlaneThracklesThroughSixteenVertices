import LocalPerturbation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add

open Set
open scoped Topology

namespace SmoothCrossings

private def det (x y : Plane) : ℝ := x.1 * y.2 - x.2 * y.1

theorem det_ne_zero_of_transverse {x y : Plane} (hy : y ≠ 0)
    (h : ∀ r : ℝ, x ≠ r • y) : det x y ≠ 0 := by
  intro he
  have hdet : x.1 * y.2 = x.2 * y.1 := sub_eq_zero.mp he
  by_cases hy₁ : y.1 = 0
  · have hy₂ : y.2 ≠ 0 := fun hz => hy (Prod.ext hy₁ hz)
    have hx₁ : x.1 = 0 :=
      (mul_eq_zero.mp (by rwa [hy₁, mul_zero] at hdet)).resolve_right hy₂
    exact h (x.2 / y.2) (Prod.ext (by simp [hx₁,hy₁])
      (by exact ((div_mul_cancel₀ x.2 hy₂).symm)))
  · exact h (x.1 / y.1) (Prod.ext
      (by exact (div_mul_cancel₀ x.1 hy₁).symm)
      (by change x.2 = x.1 / y.1 * y.2
          rw [div_mul_eq_mul_div, hdet, mul_div_cancel_right₀ _ hy₁]))

theorem transverse_of_det_ne_zero {x y : Plane} (h : det x y ≠ 0) :
    ∀ r : ℝ, x ≠ r • y := by
  intro r he
  exact h (by rw [he]; change (r*y.1)*y.2 - (r*y.2)*y.1 = 0; ring)

theorem transverse_in_open_box (f g : ℝ → Plane) (s t : ℝ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hnz : deriv g t ≠ 0)
    (htrans : ∀ r : ℝ, deriv f s ≠ r • deriv g t) :
    ∃ A W : Set ℝ, IsOpen A ∧ IsOpen W ∧ s ∈ A ∧ t ∈ W ∧
      ∀ u ∈ A, ∀ w ∈ W, ∀ r : ℝ, deriv f u ≠ r • deriv g w := by
  let F (z : Plane) := det (deriv f z.1) (deriv g z.2)
  have hF : Continuous F := by
    unfold F det
    fun_prop (disch := assumption)
  have hO : IsOpen (F ⁻¹' {0}ᶜ) := isClosed_singleton.isOpen_compl.preimage hF
  have hmem : (s,t) ∈ F ⁻¹' {0}ᶜ := det_ne_zero_of_transverse hnz htrans
  have hn : F ⁻¹' {0}ᶜ ∈ 𝓝 ((s,t) : Plane) := hO.mem_nhds hmem
  rw [nhds_prod_eq] at hn
  obtain ⟨A,ha,W,hw,hsub⟩ := Filter.mem_prod_iff.mp hn
  refine ⟨interior A,interior W,isOpen_interior,isOpen_interior,
    mem_interior_iff_mem_nhds.mpr ha,mem_interior_iff_mem_nhds.mpr hw, ?_⟩
  intro u hu w hw
  have hne : (u,w) ∈ F ⁻¹' {0}ᶜ := hsub ⟨interior_subset hu, interior_subset hw⟩
  exact transverse_of_det_ne_zero (fun he => hne (show F (u,w) ∈ {0} from he))

theorem deriv_cutoff_of_locally_constant (g : ℝ → Plane) (β : ℝ → ℝ) (v : Plane)
    (W : Set ℝ) (hW : IsOpen W) {w k : ℝ} (hw : w ∈ W) (h : ∀ u ∈ W, β u = k) :
    deriv (fun u => g u + β u • v) w = deriv g w := by
  have he : (fun u => g u + β u • v) =ᶠ[𝓝 w] (fun u => g u + k • v) :=
    Filter.eventually_of_mem (hW.mem_nhds hw) (fun u hu => by simp only [h u hu])
  rw [he.deriv_eq, deriv_add_const]

#print axioms transverse_in_open_box
#print axioms deriv_cutoff_of_locally_constant

end SmoothCrossings
