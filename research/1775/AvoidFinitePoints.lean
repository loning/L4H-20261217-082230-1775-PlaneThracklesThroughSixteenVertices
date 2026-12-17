import SmoothCrossings
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic.NormNum

open Set MeasureTheory Module
open scoped ENNReal

namespace SmoothCrossings

/-- Arbitrarily small translations place a smooth arc away from any finite set.
The curve is considered on the whole real line, so the claim also holds on
any chosen parameter interval. -/
theorem exists_small_translation_avoiding_points {ι : Type*} [Finite ι]
    (g : ℝ → Plane) (hg : Differentiable ℝ g) (p : ι → Plane)
    (U : Set Plane) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ v ∈ U, ∀ i t, g t + v ≠ p i := by
  let bad : ι → Set Plane := fun i => Set.range fun t => p i - g t
  have each (i : ι) : dimH (bad i) ≤ 1 := by
    have h : Differentiable ℝ (fun t => p i - g t) := hg.const_sub (p i)
    simpa using h.dimH_range_le
  have hbad : dimH (⋃ i, bad i) ≤ 1 := by
    rw [dimH_iUnion]
    exact iSup_le each
  have htwo : finrank ℝ Plane = 2 := by
    rw [Module.finrank_prod]
    simp
  have hd : Dense (⋃ i, bad i)ᶜ :=
    dense_compl_of_dimH_lt_finrank (hbad.trans_lt (by rw [htwo]; norm_num))
  obtain ⟨v,hv,hvb⟩ := hd.inter_open_nonempty U hU hne
  refine ⟨v,hv,fun i t he => hvb ?_⟩
  exact Set.mem_iUnion.mpr ⟨i,t,sub_eq_of_eq_add (by simpa only [add_comm] using he.symm)⟩

#print axioms exists_small_translation_avoiding_points

end SmoothCrossings
