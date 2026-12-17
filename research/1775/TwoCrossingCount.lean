import SignedRegionCount

open Set
open scoped Topology

namespace ThrackleGeometry

open Classical in
/-- Count the jumps at two possible crossing parameters, allowing either
crossing to be absent and taking the last value just before the endpoint. -/
theorem two_crossing_count {J V : Set Schoenflies.Plane}
    (hJ : Schoenflies.IsSeparating J) (hV : Schoenflies.IsRegionOf J V)
    (f : ℝ → Schoenflies.Plane) (hf : Continuous f) {b t₁ t₂ : ℝ}
    (hb : 0 < b) (P₁ P₂ : Prop) (s₁ s₂ last : ℤ)
    (h₁ : P₁ → t₁ ∈ Ioo 0 b) (h₂ : P₂ → t₂ ∈ Ioo 0 b)
    (hne : P₁ → P₂ → t₁ ≠ t₂)
    (hm : ∀ t ∈ Ico 0 b, f t ∈ J ↔ (P₁ ∧ t = t₁) ∨ (P₂ ∧ t = t₂))
    (hj₁ : P₁ → ∃ δ > 0, ∀ u ∈ Ioo (t₁-δ) t₁, ∀ v ∈ Ioo t₁ (t₁+δ),
      s₁ = (if f u ∈ V then 1 else 0) - (if f v ∈ V then 1 else 0))
    (hj₂ : P₂ → ∃ δ > 0, ∀ u ∈ Ioo (t₂-δ) t₂, ∀ v ∈ Ioo t₂ (t₂+δ),
      s₂ = (if f u ∈ V then 1 else 0) - (if f v ∈ V then 1 else 0))
    (hLast : ∀ᶠ t : ℝ in 𝓝[<] b, (if f t ∈ V then 1 else 0) = last) :
    (if P₁ then s₁ else 0) + (if P₂ then s₂ else 0) = (if f 0 ∈ V then 1 else 0) - last := by
  let S₁ : Finset ℝ := if P₁ then {t₁} else ∅
  let S₂ : Finset ℝ := if P₂ then {t₂} else ∅
  let S := S₁ ∪ S₂
  let jump (t : ℝ) := if P₁ ∧ t = t₁ then s₁ else s₂
  have hmem (t : ℝ) : t ∈ S ↔ (P₁ ∧ t = t₁) ∨ (P₂ ∧ t = t₂) := by
    by_cases h₁ : P₁ <;> by_cases h₂ : P₂ <;> simp [S,S₁,S₂,h₁,h₂]
  have hB (t : ℝ) (ht : t ∈ S) : t ∈ Ioo 0 b := by
    rcases (hmem t).mp ht with ⟨hp,rfl⟩ | ⟨hp,rfl⟩
    · exact h₁ hp
    · exact h₂ hp
  have hnear₁ : ∀ᶠ q : ℝ in 𝓝[<] b, P₁ → t₁ < q := by
    by_cases h : P₁
    · exact ((show ∀ᶠ q : ℝ in 𝓝[<] b, q ∈ Ioo t₁ b from
        Ioo_mem_nhdsLT (h₁ h).2)).mono fun _ hq _ => hq.1
    · exact Filter.Eventually.of_forall fun _ hh => (h hh).elim
  have hnear₂ : ∀ᶠ q : ℝ in 𝓝[<] b, P₂ → t₂ < q := by
    by_cases h : P₂
    · exact ((show ∀ᶠ q : ℝ in 𝓝[<] b, q ∈ Ioo t₂ b from
        Ioo_mem_nhdsLT (h₂ h).2)).mono fun _ hq _ => hq.1
    · exact Filter.Eventually.of_forall fun _ hh => (h hh).elim
  have hnear : ∀ᶠ q : ℝ in 𝓝[<] b, q ∈ Ioo 0 b := Ioo_mem_nhdsLT hb
  obtain ⟨q,hq,hq₁,hq₂,hqV⟩ := (hnear.and (hnear₁.and (hnear₂.and hLast))).exists
  have hSq (t : ℝ) (ht : t ∈ S) : t ∈ Ioo 0 q := by
    refine ⟨(hB t ht).1,?_⟩
    rcases (hmem t).mp ht with ⟨hp,rfl⟩ | ⟨hp,rfl⟩
    · exact hq₁ hp
    · exact hq₂ hp
  have hm' (t : ℝ) (ht : t ∈ Icc 0 q) : f t ∈ J ↔ t ∈ S :=
    (hm t ⟨ht.1,ht.2.trans_lt hq.2⟩).trans (hmem t).symm
  have hJump (t : ℝ) (ht : t ∈ S) :
      ∃ δ > 0, ∀ u ∈ Ioo (t-δ) t, ∀ v ∈ Ioo t (t+δ),
        jump t = (if f u ∈ V then 1 else 0) - (if f v ∈ V then 1 else 0) := by
    rcases (hmem t).mp ht with ⟨hp,rfl⟩ | ⟨hp,rfl⟩
    · simpa only [jump,hp,true_and,ite_true] using hj₁ hp
    · have hn : ¬ (P₁ ∧ t = t₁) := fun h => hne h.1 hp h.2.symm
      simpa only [jump,ite_eq_right hn] using hj₂ hp
  have hsum := signed_count_for_region hJ hV f hf 0 q hq.1.le S jump hSq hm' hJump
  rw [hqV] at hsum
  have hterms : (∑ t ∈ S, jump t) = (if P₁ then s₁ else 0) + (if P₂ then s₂ else 0) := by
    have hd : Disjoint S₁ S₂ := by
      by_cases h₁ : P₁ <;> by_cases h₂ : P₂ <;> simp [S₁,S₂,h₁,h₂,hne]
    rw [show S = S₁ ∪ S₂ from rfl,Finset.sum_union hd]
    by_cases h₁ : P₁ <;> by_cases h₂ : P₂ <;> simp [S₁,S₂,jump,h₁,h₂,hne,Ne.symm]
  exact hterms.symm.trans hsum

#print axioms two_crossing_count

end ThrackleGeometry
