import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open Set
open scoped BigOperators

namespace ThrackleGeometry

/-- A signed transition count along an interval is the endpoint difference.
The jump at a parameter is the value immediately before it minus the value
immediately after it. -/
theorem signed_count_on_interval
    (value jump : ℝ → ℤ) (p q : ℝ) (hpq : p ≤ q) (S : Finset ℝ)
    (hS : ∀ x ∈ S, x ∈ Ioo p q)
    (hconst : ∀ a b, p ≤ a → a ≤ b → b ≤ q →
      (∀ x ∈ Icc a b, x ∉ S) → value a = value b)
    (hjump : ∀ t ∈ S, ∃ δ > 0, ∀ a ∈ Ioo (t-δ) t, ∀ b ∈ Ioo t (t+δ),
      jump t = value a - value b) :
    (∑ x ∈ S, jump x) = value p - value q := by
  classical
  induction S using Finset.strongInductionOn generalizing p q with
  | _ S ih =>
    by_cases hSne : S.Nonempty
    swap
    · have he := Finset.not_nonempty_iff_eq_empty.mp hSne
      subst S
      simp only [Finset.sum_empty]
      exact (sub_eq_zero.mpr (hconst p q le_rfl hpq le_rfl (by simp))).symm
    let t := S.max' hSne
    have htS : t ∈ S := S.max'_mem hSne
    have ht := hS _ htS
    obtain ⟨δ,hδ,hchange⟩ := hjump t htS
    let rest := S.erase t
    let bound := max (max p (t-δ)) (if h : rest.Nonempty then rest.max' h else p)
    have hbound : bound < t := by
      apply max_lt (max_lt ht.1 (by linarith))
      by_cases hr : rest.Nonempty
      · rw [dite_eq_left hr]
        exact Finset.lt_max'_of_mem_erase_max' S hSne (rest.max'_mem hr)
      · simpa [hr] using ht.1
    let left := (bound+t)/2
    let right := (t + min q (t+δ))/2
    have hleft : bound < left ∧ left < t := by dsimp [left]; constructor <;> linarith
    have hright : t < right ∧ right < min q (t+δ) := by
      have hmin : t < min q (t+δ) := lt_min ht.2 (by linarith)
      dsimp [right]
      constructor <;> linarith
    have hpL : p ≤ left := (le_max_left p (t-δ)).trans ((le_max_left _ _).trans hleft.1.le)
    have hLq : left ≤ q := (hleft.2.trans ht.2).le
    have hpR : p ≤ right := (ht.1.trans hright.1).le
    have hRq : right ≤ q := hright.2.le.trans (min_le_left _ _)
    have hrest_left (x : ℝ) (hx : x ∈ rest) : x < left := by
      have hn : rest.Nonempty := ⟨x,hx⟩
      have hm : rest.max' hn ≤ bound := by
        unfold bound
        rw [dite_eq_left hn]
        exact le_max_right _ _
      exact (rest.le_max' x hx).trans_lt (hm.trans_lt hleft.1)
    have hlast : value right = value q :=
      hconst right q hpR hRq le_rfl fun x hx hxS =>
        (hright.1.trans_le hx.1).not_ge (S.le_max' x hxS)
    have hfirst : (∑ x ∈ rest, jump x) = value p - value left := by
      apply ih rest (Finset.erase_ssubset htS) p left hpL
      · intro x hx
        exact ⟨(hS _ (Finset.mem_of_mem_erase hx)).1,hrest_left x hx⟩
      · intro a b ha hab hb hclear
        refine hconst a b ha hab (hb.trans hLq) (fun x hx hxS => hclear x hx ?_)
        exact Finset.mem_erase.mpr ⟨((hx.2.trans hb).trans_lt hleft.2).ne,hxS⟩
      · exact fun x hx => hjump x (Finset.mem_of_mem_erase hx)
    have hflip := hchange left
      ⟨(le_max_right p (t-δ)).trans_lt ((le_max_left _ _).trans_lt hleft.1),hleft.2⟩
      right ⟨hright.1,hright.2.trans_le (min_le_right _ _)⟩
    rw [← Finset.sum_erase_add _ _ htS, hfirst,hflip,hlast]
    omega

#print axioms signed_count_on_interval

end ThrackleGeometry
