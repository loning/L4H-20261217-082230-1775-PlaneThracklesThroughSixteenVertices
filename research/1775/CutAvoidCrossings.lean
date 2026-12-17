import DrawingCut

open Set SmoothCrossings Thrackle

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

private theorem crossing_off_cut (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ)
    {r i j : Fin m} (hir : i ≠ r) (hjr : j ≠ r) (hij : i ≠ j)
    (hind : independent a b i j) :
    c i (meeting h i j).1 ∉ c r '' Icc (0 : ℝ) 1 := by
  rintro ⟨t,ht,he⟩
  obtain ⟨hi,hj⟩ := meeting_interior h hij hind
  have ht' : t ∈ Ioo (0 : ℝ) 1 := by
    obtain h0 | h0 := ht.1.eq_or_lt
    · rw [← h0, (h.2.2.2.1 r).1] at he
      exact ((h.2.2.2.1 i).2.2.2.2.2 _ hi (a r) he.symm).elim
    obtain h1 | h1 := ht.2.lt_or_eq
    · exact ⟨h0,h1⟩
    · rw [h1, (h.2.2.2.1 r).2.1] at he
      exact ((h.2.2.2.1 i).2.2.2.2.2 _ hi (b r) he.symm).elim
  exact hgp i (Finset.mem_univ _) j (Finset.mem_univ _) r (Finset.mem_univ _)
    hij hir hjr _ hi _ hj _ ht' (meeting_spec h hij).2.2 he.symm

/-- A cut may be confined to an open set that excludes every independent
crossing of the other edges, and every vertex away from its endpoints. -/
theorem cut_avoids_other_crossings_and_vertices
    (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ) (r : Fin m) :
    ∃ O : Set Plane, IsOpen O ∧ c r '' Icc 0 1 ⊆ O ∧
      (∀ v, v ≠ a r → v ≠ b r → p v ∉ O) ∧
      ∀ i j, i ≠ r → j ≠ r → i ≠ j → independent a b i j →
        c i (meeting h i j).1 ∉ O := by
  let I := {ij : Fin m × Fin m // ij.1 ≠ r ∧ ij.2 ≠ r ∧ ij.1 ≠ ij.2 ∧ independent a b ij.1 ij.2}
  let V := {v : Fin n // v ≠ a r ∧ v ≠ b r}
  let A := range fun ij : I => c ij.1.1 (meeting h ij.1.1 ij.1.2).1
  let B := range fun v : V => p v.1
  have hA : A.Finite := finite_range _
  have hB : B.Finite := finite_range _
  refine ⟨(A ∪ B)ᶜ,(hA.union hB).isClosed.isOpen_compl,?_,?_,?_⟩
  · rintro _ ⟨s,hs,rfl⟩ (ha | hb)
    · obtain ⟨ij,hij⟩ := ha
      exact crossing_off_cut h hgp ij.2.1 ij.2.2.1 ij.2.2.2.1 ij.2.2.2.2 ⟨s,hs,hij.symm⟩
    · obtain ⟨v,hv⟩ := hb
      rcases hs.1.eq_or_lt with h0 | h0
      · rw [← h0,(h.2.2.2.1 r).1] at hv
        exact v.2.1 (h.1 hv)
      rcases hs.2.lt_or_eq with h1 | h1
      · exact (h.2.2.2.1 r).2.2.2.2.2 s ⟨h0,h1⟩ v.1 hv.symm
      · rw [h1,(h.2.2.2.1 r).2.1] at hv
        exact v.2.2 (h.1 hv)
  · intro v hv₀ hv₁ hV
    exact hV (Or.inr ⟨⟨v,hv₀,hv₁⟩,rfl⟩)
  · intro i j hi hj hij hI hO
    exact hO (Or.inl ⟨⟨(i,j),hi,hj,hij,hI⟩,rfl⟩)

#print axioms cut_avoids_other_crossings_and_vertices

end ThrackleGeometry
