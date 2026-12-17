import TriangleSideParity

open Set Schoenflies

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

theorem outside_edge_misses_crossing
    (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ)
    {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hind : independent a b i j) :
    ∀ z ∈ Icc (0 : ℝ) 1, c k z ≠ c i (meeting h i j).1 := by
  intro z hz he
  obtain ⟨hs,ht⟩ := meeting_interior h hij hind
  have hz' : z ∈ Ioo 0 1 := by
    rcases hz.1.eq_or_lt with h0 | h0
    · rw [← h0,(h.2.2.2.1 k).1] at he
      exact ((h.2.2.2.1 i).2.2.2.2.2 _ hs _ he.symm).elim
    rcases hz.2.lt_or_eq with h1 | h1
    · exact ⟨h0,h1⟩
    · rw [h1,(h.2.2.2.1 k).2.1] at he
      exact ((h.2.2.2.1 i).2.2.2.2.2 _ hs _ he.symm).elim
  exact hgp i (Finset.mem_univ _) j (Finset.mem_univ _) k (Finset.mem_univ _)
    hij hik hjk _ hs _ ht _ hz' (meeting_spec h hij).2.2 he.symm

theorem arc_vertex_parameters (h : drawing30 p a b c) {i : Fin m} {u : Fin n}
    {t : ℝ} (ht : t ∈ Icc 0 1) (he : c i t = p u) :
    (t = 0 ∧ a i = u) ∨ (t = 1 ∧ b i = u) := by
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0,(h.2.2.2.1 i).1] at he
    exact .inl ⟨h0.symm,h.1 he⟩
  rcases ht.2.lt_or_eq with h1 | h1
  · exact ((h.2.2.2.1 i).2.2.2.2.2 _ ⟨h0,h1⟩ _ he).elim
  · rw [h1,(h.2.2.2.1 i).2.1] at he
    exact .inr ⟨h1,h.1 he⟩

theorem closed_subarc_mem_vertex (h : drawing30 p a b c)
    {i : Fin m} {u : Fin n} {s t : ℝ}
    (hs : s ∈ Icc 0 1) (ht : t ∈ Ioo 0 1) (hu : c i s = p u)
    {v : Fin n} (hv : p v ∈ c i '' uIcc s t) : v = u := by
  obtain ⟨x,hx,he⟩ := hv
  have hxI := uIcc_subset_Icc hs (Ioo_subset_Icc_self ht) hx
  have eq : x = s := by
    rcases arc_vertex_parameters h hxI he with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · rcases mem_uIcc.mp hx with he | he
      · linarith [hs.1,he.1]
      · linarith [ht.1,he.1]
    · rcases mem_uIcc.mp hx with he | he
      · linarith [ht.2,he.2]
      · linarith [hs.2,he.2]
  exact h.1 (he.symm.trans (eq ▸ hu))

theorem interior_subarc_has_no_vertex (h : drawing30 p a b c)
    {i : Fin m} {s t : ℝ} (hs : s ∈ Ioo 0 1) (ht : t ∈ Ioo 0 1)
    (v : Fin n) : p v ∉ c i '' uIcc s t := by
  rintro ⟨x,hx,he⟩
  have hx' : x ∈ Ioo (0 : ℝ) 1 := by
    rcases mem_uIcc.mp hx with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact ⟨hs.1.trans_le h₁,h₂.trans_lt ht.2⟩
    · exact ⟨ht.1.trans_le h₁,h₂.trans_lt hs.2⟩
  exact (h.2.2.2.1 i).2.2.2.2.2 x hx' v he

#print axioms outside_edge_misses_crossing
#print axioms closed_subarc_mem_vertex

end ThrackleGeometry
