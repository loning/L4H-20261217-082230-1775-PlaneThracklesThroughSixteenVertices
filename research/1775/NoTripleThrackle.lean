import MoveThrackleEdge

open Set

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

theorem exists_drawing_without_interior_triple (h : drawing30 p a b c) :
    ∃ c' : Fin m → ℝ → P30, drawing30 p a b c' ∧ noTripleOn c' Finset.univ := by
  classical
  have allSubsets (S : Finset (Fin m)) :
      ∃ d : Fin m → ℝ → P30, drawing30 p a b d ∧ noTripleOn d S := by
    induction S using Finset.induction_on with
    | empty => exact ⟨c, h, by simp [noTripleOn]⟩
    | @insert k S hk ih =>
      obtain ⟨d, hd, hS⟩ := ih
      obtain ⟨d',hd',hsame,hnew⟩ := move_one_edge hd k
      refine ⟨d',hd',?_⟩
      intro i hi j hj l hl hij hil hjl x hx y hy z hz e₁ e₂
      by_cases hik : i = k
      · subst i
        exact hnew j l hij.symm hil.symm hjl y hy z hz x hx
          (e₁.symm.trans e₂) e₁.symm
      by_cases hjk : j = k
      · subst j
        exact hnew i l hik hjl.symm hil x hx z hz y hy e₂ e₁
      by_cases hlk : l = k
      · subst l
        exact hnew i j hik hjk hij x hx y hy z hz e₁ e₂
      rw [hsame i hik,hsame j hjk] at e₁
      rw [hsame i hik,hsame l hlk] at e₂
      exact hS i ((Finset.mem_insert.mp hi).resolve_left hik)
        j ((Finset.mem_insert.mp hj).resolve_left hjk)
        l ((Finset.mem_insert.mp hl).resolve_left hlk) hij hil hjl x hx y hy z hz e₁ e₂
  exact allSubsets Finset.univ

#print axioms exists_drawing_without_interior_triple

end ThrackleGeometry
