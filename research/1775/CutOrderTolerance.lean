import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology

namespace ThrackleGeometry

/-- Finite distinct positions admit one positive tolerance that preserves
their strict order under perturbation. -/
theorem coordinate_order_tolerance {I : Type*} [Finite I] (position : I → ℝ) :
    ∃ ε > 0, ∀ i j, position i < position j →
      ∀ x y : ℝ, |x - position i| < ε → |y - position j| < ε → x < y := by
  have eventuallySmall (i j : I) :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), position i < position j → 2 * ε < position j - position i := by
    by_cases h : position i < position j
    · have hb : 0 < (position j - position i) / 2 := by positivity
      filter_upwards [Ioo_mem_nhdsGT hb] with ε hε _
      linarith [hε.2]
    · exact Eventually.of_forall fun _ hh => (h hh).elim
  have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j : I,
      position i < position j → 2 * ε < position j - position i :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventuallySmall i j
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,hallε⟩ := (hpos.and hall).exists
  refine ⟨ε,hε,?_⟩
  intro i j hij x y hxi hyj
  have hgap := hallε i j hij
  linarith [(abs_lt.mp hxi).2,(abs_lt.mp hyj).1]

#print axioms coordinate_order_tolerance

end ThrackleGeometry
