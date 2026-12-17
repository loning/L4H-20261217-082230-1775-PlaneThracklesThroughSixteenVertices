import Mathlib.Topology.MetricSpace.Thickening

open Set Metric

namespace ThrackleGeometry

/-- A continuous map that is injective on a compact set and locally injective
at every point of that set is injective on a uniform open thickening. -/
theorem injective_on_compact_thickening {X Y : Type*} [MetricSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} {K : Set X}
    (hK : IsCompact K) (hf : Continuous f) (hKinj : InjOn f K)
    (hloc : ∀ x ∈ K, ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn f U) :
    ∃ ε > 0, InjOn f (thickening ε K) := by
  let Unequal : Set (X × X) := {p | f p.1 ≠ f p.2}
  let Local : Set (X × X) :=
    ⋃ U : Set X, ⋃ (_ : IsOpen U ∧ InjOn f U), U ×ˢ U
  have hUnequal : IsOpen Unequal :=
    isOpen_ne_fun (hf.comp continuous_fst) (hf.comp continuous_snd)
  have hLocal : IsOpen Local := isOpen_iUnion fun U =>
    isOpen_iUnion fun h => h.1.prod h.1
  have cover : K ×ˢ K ⊆ Unequal ∪ Local := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases e : x = y
    · subst y
      obtain ⟨U,hU,hxU,hinj⟩ := hloc x hx
      exact Or.inr (mem_iUnion.mpr ⟨U,mem_iUnion.mpr ⟨⟨hU,hinj⟩,hxU,hxU⟩⟩)
    · exact Or.inl fun h => e (hKinj hx hy h)
  obtain ⟨ε,hε,hsub⟩ := (hK.prod hK).exists_thickening_subset_open
    (hUnequal.union hLocal) cover
  refine ⟨ε,hε,?_⟩
  intro x hx y hy hxy
  obtain ⟨a,ha,hdxa⟩ := mem_thickening_iff.mp hx
  obtain ⟨b,hb,hdyb⟩ := mem_thickening_iff.mp hy
  have hpair : (x,y) ∈ thickening ε (K ×ˢ K) :=
    mem_thickening_iff.mpr ⟨(a,b),⟨ha,hb⟩,by
      rw [Prod.dist_eq]
      exact max_lt hdxa hdyb⟩
  rcases hsub hpair with hne | hlocal
  · exact (hne hxy).elim
  · obtain ⟨U,hU⟩ := mem_iUnion.mp hlocal
    obtain ⟨hU, hxU, hyU⟩ := mem_iUnion.mp hU
    exact hU.2 hxU hyU hxy

#print axioms injective_on_compact_thickening

end ThrackleGeometry
