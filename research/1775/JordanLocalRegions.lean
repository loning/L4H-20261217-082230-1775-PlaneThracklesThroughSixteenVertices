import Schoenflies.JordanClosed

open Set
open scoped Topology
namespace ThrackleGeometry

variable {C U A B : Set Schoenflies.Plane} {p : Schoenflies.Plane}

/-- If the local complement of a Jordan curve is the union of two preconnected
pieces, each piece belongs to a different complementary region. -/
theorem jordan_local_regions (hC : Schoenflies.IsSeparating C)
    (hp : p ∈ C) (hU : U ∈ 𝓝 p) (hAB : A ∪ B = U \ C)
    (hA : IsPreconnected A) (hB : IsPreconnected B) :
    (A ⊆ Schoenflies.inside C ∧ B ⊆ Schoenflies.outside C) ∨
    (A ⊆ Schoenflies.outside C ∧ B ⊆ Schoenflies.inside C) := by
  have hcover : Schoenflies.inside C ∪ Schoenflies.outside C = Cᶜ :=
    Schoenflies.inside_union_outside C
  have hI : (U ∩ Schoenflies.inside C).Nonempty := by
    have hp' : p ∈ closure (Schoenflies.inside C) :=
      frontier_subset_closure (by rw [hC.frontier_inside]; exact hp)
    exact mem_closure_iff_nhds.mp hp' U hU
  have hO : (U ∩ Schoenflies.outside C).Nonempty := by
    have hp' : p ∈ closure (Schoenflies.outside C) :=
      frontier_subset_closure (by rw [hC.frontier_outside]; exact hp)
    exact mem_closure_iff_nhds.mp hp' U hU
  have sub : A ∪ B ⊆ Schoenflies.inside C ∪ Schoenflies.outside C := by
    rw [hAB,hcover]
    exact sdiff_subset_compl _ _
  have hD : Disjoint (Schoenflies.inside C) (Schoenflies.outside C) :=
    Schoenflies.disjoint_inside_outside
  have split {S : Set Schoenflies.Plane} (hS : IsPreconnected S) (hsub : S ⊆ A ∪ B) :
      S ⊆ Schoenflies.inside C ∨ S ⊆ Schoenflies.outside C :=
    hS.subset_or_subset hC.isOpen_inside hC.isOpen_outside hD (hsub.trans sub)
  have hhit (V : Set Schoenflies.Plane) (hV : V ⊆ Cᶜ) (hne : (U ∩ V).Nonempty) :
      ∃ x ∈ A ∪ B, x ∈ V := by
    obtain ⟨x,hxU,hxV⟩ := hne
    exact ⟨x,hAB.symm ▸ ⟨hxU,hV hxV⟩,hxV⟩
  rcases split hA subset_union_left with ha | ha <;>
    rcases split hB subset_union_right with hb | hb
  · obtain ⟨x,hx,hxo⟩ := hhit _ (hcover ▸ subset_union_right) hO
    exact (Set.disjoint_left.mp hD (union_subset ha hb hx) hxo).elim
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr ⟨ha,hb⟩
  · obtain ⟨x,hx,hxi⟩ := hhit _ (hcover ▸ subset_union_left) hI
    exact (Set.disjoint_left.mp hD hxi (union_subset ha hb hx)).elim

#print axioms jordan_local_regions

end ThrackleGeometry
