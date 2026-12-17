import PatternData
import Mathlib.Topology.MetricSpace.Thickening

open Set Metric SmoothCrossings

namespace ThrackleGeometry

/-- A sufficiently small neighborhood of the cut edge meets each other edge
only in its chosen open parameter neighborhood of the unique meeting. -/
theorem cut_edge_neighborhood_localizes_meetings
    {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}
    (h : drawing30 p a b c) (r : Fin m) (U : Fin m → Set ℝ)
    (hU : ∀ i, IsOpen (U i))
    (hmeet : ∀ i, i ≠ r → (meeting h i r).1 ∈ U i) :
    ∃ ε > 0, ∀ i, i ≠ r → ∀ t ∈ Icc (0 : ℝ) 1,
      c i t ∈ thickening ε (c r '' Icc 0 1) → t ∈ U i := by
  let C := c r '' Icc (0 : ℝ) 1
  let B := ⋃ (i : Fin m) (_ : i ≠ r), c i '' (Icc (0 : ℝ) 1 \ U i)
  have hC : IsCompact C := isCompact_Icc.image (h.2.2.2.1 r).2.2.1.continuous
  have hB : IsCompact B := isCompact_iUnion fun i => isCompact_iUnion fun _ =>
    (isCompact_Icc.diff (hU i)).image (h.2.2.2.1 i).2.2.1.continuous
  have hCB : C ⊆ Bᶜ := by
    rintro _ ⟨s,hs,rfl⟩ hbad
    obtain ⟨i,hi⟩ := mem_iUnion.mp hbad
    obtain ⟨hne,t,ht,heq⟩ := mem_iUnion.mp hi
    have htEq := congrArg Prod.fst (meeting_unique h hne (t,s) ht.1 hs heq)
    change t = (meeting h i r).1 at htEq
    exact ht.2 (htEq.symm ▸ hmeet i hne)
  obtain ⟨ε,hε,hdis⟩ := hC.exists_thickening_subset_open hB.isClosed.isOpen_compl hCB
  refine ⟨ε,hε,?_⟩
  intro i hi t ht hthin
  by_contra hbad
  apply hdis hthin
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,t,⟨ht,hbad⟩,rfl⟩⟩

#print axioms cut_edge_neighborhood_localizes_meetings

end ThrackleGeometry
