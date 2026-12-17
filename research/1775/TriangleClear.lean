import TriangleCorners

open Set Schoenflies

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

theorem triangle_admitted_colour_points_off
    (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ) {u : Fin n} {i j r : Fin m}
    (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r)
    (hri : independent a b r i) (hrj : independent a b r j)
    {α β : ℝ} (hα : α ∈ Icc 0 1) (hβ : β ∈ Icc 0 1)
    (hαu : c i α = p u) (hβu : c j β = p u) :
    let L := c i '' uIcc α (meeting h r i).2
      ∪ c r '' uIcc (meeting h r i).1 (meeting h r j).1
      ∪ c j '' uIcc (meeting h r j).2 β
    (∀ v, v ≠ u → p v ∉ L) ∧
    (∀ {e f : Fin m}, e ≠ f → independent a b e f →
      e ≠ i → e ≠ j → e ≠ r → f ≠ i → f ≠ j → f ≠ r →
      c e (meeting h e f).1 ∉ L) := by
  dsimp only
  obtain ⟨hri₁,hri₂⟩ := meeting_interior h hir.symm hri
  obtain ⟨hrj₁,hrj₂⟩ := meeting_interior h hjr.symm hrj
  constructor
  · intro v hv hvL
    rcases hvL with (hvI | hvR) | hvJ
    · exact hv (closed_subarc_mem_vertex h hα hri₂ hαu hvI)
    · exact interior_subarc_has_no_vertex h hri₁ hrj₁ v hvR
    · rw [uIcc_comm] at hvJ
      exact hv (closed_subarc_mem_vertex h hβ hrj₂ hβu hvJ)
  · intro e f hef hind hei hej her hfi hfj hfr hpL
    have aux {g : Fin m} (heg : e ≠ g) (hfg : f ≠ g) {x y : ℝ}
        (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
        c e (meeting h e f).1 ∉ c g '' uIcc x y := by
      rintro ⟨z,hz,hmeet⟩
      exact outside_edge_misses_crossing h hgp hef heg hfg hind z
        (uIcc_subset_Icc hx hy hz) hmeet
    rcases hpL with (hi | hr) | hj
    · exact aux hei hfi hα (Ioo_subset_Icc_self hri₂) hi
    · exact aux her hfr (Ioo_subset_Icc_self hri₁) (Ioo_subset_Icc_self hrj₁) hr
    · exact aux hej hfj (Ioo_subset_Icc_self hrj₂) hβ hj

theorem triangle_corners_clear
    (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ) {u : Fin n} {i j r e : Fin m}
    (hir : i ≠ r) (hjr : j ≠ r) (hri : independent a b r i) (hrj : independent a b r j)
    (hei : e ≠ i) (hej : e ≠ j) (her : e ≠ r)
    {α β : ℝ} (hα : c i α = p u) (hβ : c j β = p u)
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    (c e t ≠ c i α ∧ c e t ≠ c i (meeting h r i).2) ∧
    (c e t ≠ c j β ∧ c e t ≠ c j (meeting h r j).2) ∧
    (c e t ≠ c r (meeting h r i).1 ∧ c e t ≠ c r (meeting h r j).1) := by
  have notVertex := (h.2.2.2.1 e).2.2.2.2.2 t ht u
  have notI := outside_edge_misses_crossing h hgp hir.symm her.symm hei.symm hri t (Ioo_subset_Icc_self ht)
  have notJ := outside_edge_misses_crossing h hgp hjr.symm her.symm hej.symm hrj t (Ioo_subset_Icc_self ht)
  have nei : c e t ≠ c i (meeting h r i).2 := by
    rw [← (meeting_spec h hir.symm).2.2]
    exact notI
  have nej : c e t ≠ c j (meeting h r j).2 := by
    rw [← (meeting_spec h hjr.symm).2.2]
    exact notJ
  exact ⟨⟨hα.symm ▸ notVertex,nei⟩,⟨hβ.symm ▸ notVertex,nej⟩,notI,notJ⟩

#print axioms triangle_admitted_colour_points_off
#print axioms triangle_corners_clear

end ThrackleGeometry
