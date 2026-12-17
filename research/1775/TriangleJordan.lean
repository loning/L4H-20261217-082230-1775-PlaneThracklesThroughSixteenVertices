import TriangleUnitLoop
import Schoenflies.Curve
import Mathlib.Logic.Equiv.Fin.Basic

open Set

namespace ThrackleGeometry

private def euclidean (x : P30) : Schoenflies.Plane :=
  WithLp.toLp 2 ((finTwoArrowEquiv ℝ).symm x)

private theorem euclidean_injective : Function.Injective euclidean := by
  intro x y h
  exact (finTwoArrowEquiv ℝ).symm.injective (congrArg WithLp.ofLp h)

private theorem euclidean_continuous : Continuous euclidean := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd

def euclideanHomeomorph : P30 ≃ₜ Schoenflies.Plane :=
  ({ toEquiv := (finTwoArrowEquiv ℝ).symm
     continuous_toFun := by
       refine continuous_pi fun i => ?_
       fin_cases i
       · exact continuous_fst
       · exact continuous_snd
     continuous_invFun := (continuous_apply 0).prodMk (continuous_apply 1) } :
      P30 ≃ₜ (Fin 2 → ℝ)).trans (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm

theorem embedded_circle_isJordanCurve {γ : AddCircle (3 : ℝ) → P30}
    (hγ : Continuous γ) (hinj : Function.Injective γ) :
    Schoenflies.IsJordanCurve (euclidean '' range γ) := by
  obtain ⟨f,hf,hclose,hinjF,him⟩ := circle_embedding_to_unit_loop hγ hinj
  refine ⟨euclidean ∘ f, ⟨euclidean_continuous.comp_continuousOn hf,
    congrArg euclidean hclose, euclidean_injective.comp_injOn hinjF⟩, ?_⟩
  rw [← him, image_image]
  rfl

#print axioms embedded_circle_isJordanCurve

end ThrackleGeometry
