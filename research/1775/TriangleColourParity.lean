import JordanLocalRegions
import Mathlib.Data.Finset.Max

open Set Schoenflies

namespace ThrackleGeometry

private noncomputable def interiorColour (C : Set Schoenflies.Plane)
    (x : Schoenflies.Plane) : Bool :=
  @decide (x ∈ inside C) (Classical.propDecidable _)

private theorem colour_iff {C : Set Schoenflies.Plane} {x : Schoenflies.Plane} :
    interiorColour C x = true ↔ x ∈ inside C := by
  classical
  unfold interiorColour
  by_cases h : x ∈ inside C <;> simp [h]

private theorem crosses_colour {C : Set Schoenflies.Plane} {x y : Schoenflies.Plane}
    (h : x ∈ inside C ∧ y ∈ outside C ∨ x ∈ outside C ∧ y ∈ inside C) :
    interiorColour C x ≠ interiorColour C y := by
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · intro he
    exact Set.disjoint_left.mp disjoint_inside_outside (colour_iff.mp (he ▸ colour_iff.mpr hx)) hy
  · intro he
    exact Set.disjoint_left.mp disjoint_inside_outside (colour_iff.mp (he.symm ▸ colour_iff.mpr hy)) hx

private theorem colour_constant_on_clear_interval {C : Set Schoenflies.Plane}
    (hC : IsSeparating C) {f : ℝ → Schoenflies.Plane}
    (hf : Continuous f) {p q : ℝ} (hpq : p ≤ q)
    (hclear : ∀ x ∈ Icc p q, f x ∉ C) :
    interiorColour C (f p) = interiorColour C (f q) := by
  have hsub : f '' Icc p q ⊆ inside C ∪ outside C := by
    rw [inside_union_outside]
    rintro _ ⟨x,hx,rfl⟩
    exact hclear x hx
  have hpre : IsPreconnected (f '' Icc p q) := isPreconnected_Icc.image _ hf.continuousOn
  have hleft : f p ∈ f '' Icc p q := mem_image_of_mem _ ⟨le_rfl,hpq⟩
  have hright : f q ∈ f '' Icc p q := mem_image_of_mem _ ⟨hpq,le_rfl⟩
  rcases hpre.subset_or_subset hC.isOpen_inside hC.isOpen_outside disjoint_inside_outside
    hsub with h | h
  · rw [colour_iff.mpr (h hleft), colour_iff.mpr (h hright)]
  · have fail (x : Schoenflies.Plane) (hx : x ∈ outside C) :
        interiorColour C x = false :=
      Bool.eq_false_iff.mpr (fun he => Set.disjoint_left.mp disjoint_inside_outside
        (colour_iff.mp he) hx)
    rw [fail _ (h hleft), fail _ (h hright)]

private theorem bool_eq_after_switch (a b c : Bool) (h : b ≠ c) :
    (a = c) ↔ ¬ a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- A path crossing a Jordan curve at finitely many transverse points changes
its inside colour precisely when the crossing count is odd. -/
theorem colour_parity_of_finite_switches
    {C : Set Schoenflies.Plane} (hC : IsSeparating C) (f : ℝ → Schoenflies.Plane)
    (hf : Continuous f) (p q : ℝ) (hpq : p ≤ q) (S : Finset ℝ)
    (hS : ∀ x, x ∈ S → x ∈ Ioo p q)
    (hmem : ∀ x ∈ Icc p q, f x ∈ C ↔ x ∈ S)
    (hcross : ∀ t ∈ S, ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ioo (t-δ) t, ∀ y ∈ Ioo t (t+δ),
      (f x ∈ inside C ∧ f y ∈ outside C) ∨ (f x ∈ outside C ∧ f y ∈ inside C)) :
    (f p ∈ inside C ↔ f q ∈ inside C) ↔ S.card % 2 = 0 := by
  classical
  have parity :
      (interiorColour C (f p) = interiorColour C (f q)) ↔ S.card % 2 = 0 := by
    induction S using Finset.strongInductionOn generalizing p q with
    | _ S ih =>
      by_cases hSne : S.Nonempty
      swap
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSne] at hmem ⊢
        simp only [Finset.card_empty, Nat.zero_mod]
        exact iff_true_intro (colour_constant_on_clear_interval hC hf hpq
          (fun x hx he => Finset.notMem_empty x ((hmem x hx).mp he)))
      let t := S.max' hSne
      have htS : t ∈ S := Finset.max'_mem _ _
      have ht := hS _ htS
      obtain ⟨δ,hδ,hflip⟩ := hcross t htS
      let S' := S.erase t
      let a := max (max p (t-δ)) (if h : S'.Nonempty then S'.max' h else p)
      have hlt : a < t := by
        apply max_lt (max_lt ht.1 (by linarith))
        by_cases hs : S'.Nonempty
        · simp only [dite_eq_left hs]
          exact Finset.lt_max'_of_mem_erase_max' S hSne (Finset.max'_mem S' hs)
        · simpa [hs] using ht.1
      let l := (a+t)/2
      let r := (t + min q (t+δ))/2
      have hal : a < l := by dsimp [l]; linarith
      have hlt' : l < t := by dsimp [l]; linarith
      have htr : t < r := by
        have hm : t < min q (t+δ) := lt_min ht.2 (by linarith)
        dsimp [r]
        linarith
      have hmin : r < min q (t+δ) := by
        have hm : t < min q (t+δ) := lt_min ht.2 (by linarith)
        dsimp [r]
        linarith
      have hpl : p ≤ l := (le_max_left p (t-δ)).trans
        ((le_max_left (max p (t-δ)) _).trans hal.le)
      have hlq : l ≤ q := hlt'.le.trans ht.2.le
      have hrq : r ≤ q := hmin.le.trans (min_le_left _ _)
      have hpr : p ≤ r := ht.1.le.trans htr.le
      have hS'l (x : ℝ) (hx : x ∈ S') : x < l := by
        have hs : S'.Nonempty := ⟨x,hx⟩
        have hmax : x ≤ S'.max' hs := Finset.le_max' _ _ hx
        exact hmax.trans_lt ((show S'.max' hs ≤ a by
          unfold a
          simp only [dite_eq_left hs]
          exact le_max_right _ _).trans_lt hal)
      have hI (x : ℝ) (hx : x ∈ Icc p l) : f x ∈ C ↔ x ∈ S' := by
        rw [hmem x ⟨hx.1,hx.2.trans hlq⟩, Finset.mem_erase]
        exact ⟨fun h => ⟨(hx.2.trans_lt hlt').ne,h⟩, And.right⟩
      have hprev := ih S' (Finset.erase_ssubset htS) p l hpl
        (fun x hx => ⟨(hS x (Finset.mem_of_mem_erase hx)).1,hS'l x hx⟩) hI
        (fun t ht => hcross t (Finset.mem_of_mem_erase ht))
      have hlast := colour_constant_on_clear_interval hC hf hrq (p := r) (q := q)
        (fun x hx hxC => by
          have hxS := (hmem x ⟨hpr.trans hx.1,hx.2⟩).mp hxC
          exact (not_lt_of_ge (Finset.le_max' _ _ hxS)) (htr.trans_le hx.1))
      have hchange := crosses_colour (hflip l
        ⟨(le_max_right p (t-δ)).trans_lt ((le_max_left _ _).trans_lt hal),hlt'⟩ r
        ⟨htr,hmin.trans_le (min_le_right _ _)⟩)
      have hc : S'.card + 1 = S.card := Finset.card_erase_add_one htS
      rw [← hlast]
      have hbool := bool_eq_after_switch (interiorColour C (f p))
        (interiorColour C (f l)) (interiorColour C (f r)) hchange
      rw [hbool, hprev, ← hc]
      omega
  have colEq : (interiorColour C (f p) = interiorColour C (f q)) ↔
      (f p ∈ inside C ↔ f q ∈ inside C) := by
    constructor
    · intro he
      rw [← colour_iff, ← colour_iff, he]
    · intro h
      exact Bool.eq_iff_iff.mpr (colour_iff.trans (h.trans colour_iff.symm))
  exact colEq.symm.trans parity

#print axioms colour_parity_of_finite_switches

end ThrackleGeometry
