import TriangleClear

open Set Schoenflies

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

theorem thrackle_triangle_side_parity
    (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ) {u : Fin n} {i j r : Fin m}
    (hi : incident a b u i) (hj : incident a b u j)
    (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r)
    (hri : independent a b r i) (hrj : independent a b r j) :
    ∃ (α β : ℝ) (C : Set Schoenflies.Plane),
      (α = 0 ∨ α = 1) ∧ (β = 0 ∨ β = 1) ∧ (c i α = p u) ∧ (c j β = p u) ∧
      (∀ v, v ≠ u → euclideanHomeomorph (p v) ∉ C) ∧
      (∀ {e f : Fin m}, e ≠ f → independent a b e f →
        e ≠ i → e ≠ j → e ≠ r → f ≠ i → f ≠ j → f ≠ r →
        euclideanHomeomorph (c e (meeting h e f).1) ∉ C) ∧
      ∀ (e : Fin m), e ≠ i → e ≠ j → e ≠ r →
        ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y →
        euclideanHomeomorph (c e x) ∉ C → euclideanHomeomorph (c e y) ∉ C →
        let meets (k : Fin m) (l t : ℝ) :=
          independent a b e k ∧ (meeting h e k).1 ∈ Ioo x y ∧
            (meeting h e k).2 ∈ Ioo (min l t) (max l t)
        let P : Prop := (euclideanHomeomorph (c e x) ∈ inside C ↔
          euclideanHomeomorph (c e y) ∈ inside C)
        P ↔ ¬ Xor (meets i α (meeting h r i).2)
            (Xor (meets j β (meeting h r j).2)
              (meets r (meeting h r i).1 (meeting h r j).1)) := by
  classical
  obtain ⟨α,β,hα,hβ,ha,hb,hC⟩ := thrackle_triangle_isSeparating h hgp hi hj hij hir hjr hri hrj
  let side : Fin 3 → Fin m := ![i,j,r]
  let start : Fin 3 → ℝ := ![α,β,(meeting h r i).1]
  let stop : Fin 3 → ℝ := ![(meeting h r i).2,(meeting h r j).2,(meeting h r j).1]
  let lo (k : Fin 3) := min (start k) (stop k)
  let up (k : Fin 3) := max (start k) (stop k)
  let L := c i '' uIcc α (meeting h r i).2 ∪
    c r '' uIcc (meeting h r i).1 (meeting h r j).1 ∪ c j '' uIcc (meeting h r j).2 β
  let C := euclideanHomeomorph '' L
  have hα' : α ∈ Icc 0 1 := by rcases hα with rfl | rfl <;> norm_num
  have hβ' : β ∈ Icc 0 1 := by rcases hβ with rfl | rfl <;> norm_num
  obtain ⟨offVertex,offCrossing⟩ := triangle_admitted_colour_points_off h hgp hij hir hjr hri hrj
    hα' hβ' ha hb
  refine ⟨α,β,C,hα,hβ,ha,hb,?_,?_,?_⟩
  · intro v hv hvC
    exact offVertex v hv (euclideanHomeomorph.injective.mem_set_image.mp hvC)
  · intro e f hef hind hei hej her hfi hfj hfr hpt
    exact offCrossing hef hind hei hej her hfi hfj hfr
      (euclideanHomeomorph.injective.mem_set_image.mp hpt)
  · intro e hei hej her x hx y hy hxy hoffx hoffy
    have hsInj : Function.Injective side := by
      intro d f
      fin_cases d <;> fin_cases f <;> simp [side,hij,hir,hjr,hij.symm,hir.symm,hjr.symm]
    have ine (k : Fin 3) : e ≠ side k := by fin_cases k <;> assumption
    have bounds (k : Fin 3) : lo k ∈ Icc 0 1 ∧ up k ∈ Icc 0 1 := by
      have hm (s t : ℝ) (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
          min s t ∈ Icc 0 1 ∧ max s t ∈ Icc 0 1 := by
        exact ⟨⟨le_min hs.1 ht.1,(min_le_left _ _).trans hs.2⟩,
          ⟨hs.1.trans (le_max_left _ _),max_le hs.2 ht.2⟩⟩
      obtain ⟨hz₁,hz₂,_⟩ := meeting_spec h hir.symm
      obtain ⟨hw₁,hw₂,_⟩ := meeting_spec h hjr.symm
      fin_cases k
      · exact hm α _ hα' hz₂
      · exact hm β _ hβ' hw₂
      · exact hm _ _ hz₁ hw₁
    have hc : C = euclideanHomeomorph '' ⋃ k, c (side k) '' Icc (lo k) (up k) := by
      change euclideanHomeomorph '' L = _
      apply congrArg (fun S : Set P30 => euclideanHomeomorph '' S)
      ext w
      rw [mem_iUnion]
      change ((w ∈ c i '' _ ∨ w ∈ c r '' _) ∨ w ∈ c j '' _) ↔ _
      constructor
      · rintro ((hw | hw) | hw)
        · exact ⟨0,hw⟩
        · exact ⟨2,hw⟩
        · exact ⟨1,by simpa only [show side 1 = j from rfl, show Icc (lo 1) (up 1) = uIcc β (meeting h r j).2 from rfl, uIcc_comm β] using hw⟩
      · rintro ⟨k,hk⟩
        fin_cases k
        · exact Or.inl (Or.inl hk)
        · apply Or.inr
          change w ∈ c j '' uIcc β (meeting h r j).2 at hk
          simpa only [uIcc_comm β] using hk
        · exact Or.inl (Or.inr hk)
    have clear (k : Fin 3) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
        c e t ≠ c (side k) (lo k) ∧ c e t ≠ c (side k) (up k) := by
      have order (f : ℝ → P30) (s t' : ℝ) (h₁ : c e t ≠ f s) (h₂ : c e t ≠ f t') :
          c e t ≠ f (min s t') ∧ c e t ≠ f (max s t') := by
        rcases le_total s t' with h₁' | h₂'
        · simpa only [min_eq_left h₁',max_eq_right h₁'] using And.intro h₁ h₂
        · simpa only [min_eq_right h₂',max_eq_left h₂'] using And.intro h₂ h₁
      obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩ := triangle_corners_clear h hgp
        hir hjr hri hrj hei hej her ha hb ht
      fin_cases k
      · exact order _ _ _ h₁ h₂
      · exact order _ _ _ h₃ h₄
      · exact order _ _ _ h₅ h₆
    let Q (k : Fin 3) := independent a b e (side k) ∧
      (meeting h e (side k)).1 ∈ Ioo x y ∧ (meeting h e (side k)).2 ∈ Ioo (lo k) (up k)
    have hp := side_parity_of_drawing h hgp side lo up hsInj bounds e ine C hc hC clear
      x y hx hy hxy hoffx hoffy
    change _ ↔ ¬ Xor (Q 0) (Xor (Q 1) (Q 2))
    rw [hp]
    have hfin : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
    change (Finset.univ.filter Q).card % 2 = 0 ↔ _
    rw [hfin]
    by_cases h0 : Q 0 <;> by_cases h1 : Q 1 <;> by_cases h2 : Q 2 <;>
      simp [Finset.filter_insert, Finset.filter_singleton, h0, h1, h2, Xor]

#print axioms thrackle_triangle_side_parity

end ThrackleGeometry
