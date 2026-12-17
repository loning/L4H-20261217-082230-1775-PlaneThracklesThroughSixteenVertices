import Target1775
import SmoothCrossings

open Set SmoothCrossings

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

def independent (a b : Fin m → Fin n) (i j : Fin m) : Prop :=
  a i ≠ a j ∧ a i ≠ b j ∧ b i ≠ a j ∧ b i ≠ b j

theorem independent_edges_meet_interior (h : drawing30 p a b c) {i j : Fin m}
    (hij : i ≠ j) (hindep : independent a b i j) :
    ∃! z : ℝ × ℝ, z.1 ∈ Ioo 0 1 ∧ z.2 ∈ Ioo 0 1 ∧ c i z.1 = c j z.2 := by
  obtain ⟨z, hz, hu⟩ := (h.2.2.2.2 i j hij).1
  obtain ⟨hi0,hi1,_,_,_,hiavoid⟩ := h.2.2.2.1 i
  obtain ⟨hj0,hj1,_,_,_,hjavoid⟩ := h.2.2.2.1 j
  have atVertex (v : Fin n) (hva : v ≠ a j) (hvb : v ≠ b j) :
      c j z.2 ≠ p v := by
    intro eq
    rcases hz.2.1.1.eq_or_lt with h0 | h0
    · rw [← h0,hj0] at eq
      exact hva (h.1 eq.symm)
    rcases hz.2.1.2.lt_or_eq with h1 | h1
    · exact hjavoid _ ⟨h0,h1⟩ _ eq
    · rw [h1,hj1] at eq
      exact hvb (h.1 eq.symm)
  have zi : z.1 ∈ Ioo 0 1 := by
    rcases hz.1.1.eq_or_lt with h0 | h0
    · have he := hz.2.2
      rw [← h0,hi0] at he
      exact (atVertex _ hindep.1 hindep.2.1 he.symm).elim
    rcases hz.1.2.lt_or_eq with h1 | h1
    · exact ⟨h0,h1⟩
    · have he := hz.2.2
      rw [h1,hi1] at he
      exact (atVertex _ hindep.2.2.1 hindep.2.2.2 he.symm).elim
  have zj : z.2 ∈ Ioo 0 1 := by
    rcases hz.2.1.1.eq_or_lt with h0 | h0
    · have he := hz.2.2
      rw [← h0,hj0] at he
      exact (hiavoid _ zi _ he).elim
    rcases hz.2.1.2.lt_or_eq with h1 | h1
    · exact ⟨h0,h1⟩
    · have he := hz.2.2
      rw [h1,hj1] at he
      exact (hiavoid _ zi _ he).elim
  exact ⟨z, ⟨zi,zj,hz.2.2⟩,
    fun w hw => hu _ ⟨Ioo_subset_Icc_self hw.1,Ioo_subset_Icc_self hw.2.1,hw.2.2⟩⟩

theorem drawing_crossing_stable (h : drawing30 p a b c) {i j : Fin m} (hij : i ≠ j)
    (hindep : independent a b i j) :
    ∃ U : Set Plane, IsOpen U ∧ (0 : Plane) ∈ U ∧ ∀ v ∈ U,
      ∃! z : Plane, z.1 ∈ Icc 0 1 ∧ z.2 ∈ Icc 0 1 ∧
        c i z.1 = c j z.2 + v := by
  obtain ⟨z, hz, _⟩ := independent_edges_meet_interior h hij hindep
  obtain ⟨w, hw, hu⟩ := (h.2.2.2.2 i j hij).1
  have hzw := hu z ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2.1,hz.2.2⟩
  subst w
  have hi : ContDiff ℝ 1 (c i) := (h.2.2.2.1 i).2.2.1.of_le (by simp)
  have hj : ContDiff ℝ 1 (c j) := (h.2.2.2.1 j).2.2.1.of_le (by simp)
  exact interior_crossing_stable_under_translation _ _ z.1 z.2 hi hj hz.1 hz.2.1
    ((h.2.2.2.1 j).2.2.2.2.1 _ hw.2.1)
    ((h.2.2.2.2 i j hij).2 _ hw.1 _ hw.2.1 hw.2.2) hw.2.2
    (fun k hk₁ hk₂ hk => hu k ⟨hk₁,hk₂,hk⟩)

#print axioms independent_edges_meet_interior
#print axioms drawing_crossing_stable

end ThrackleGeometry
