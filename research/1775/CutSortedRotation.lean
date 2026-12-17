import CutCyclicAngle
import Mathlib.Data.List.Basic

open Set

namespace ThrackleGeometry

private theorem list_lt_of_before {X : Type*} {l : List X} {f : X → ℝ}
    (hl : l.Pairwise (fun x y => f x < f y)) {m n : ℕ}
    (hm : m < l.length) (hn : n < l.length) (hmn : m < n) :
    f l[m] < f l[n] :=
  List.pairwise_iff_getElem.mp hl m n hm hn hmn

/-- When a sorted list is cut at rank `k` and read from the item after
`k`, it is sorted by the counterclockwise separation from that item at
rank `k`. -/
theorem pairwise_ccw_of_sorted_cut {X : Type*} {l : List X} (f : X → ℝ)
    (hs : l.Pairwise (fun x y => f x < f y))
    (hm : ∀ x ∈ l, f x ∈ Ioc (-Real.pi) Real.pi)
    {k : ℕ} (hk : k < l.length) :
    (l.drop (k+1) ++ l.take k).Pairwise
      (fun x y => ccwSeparation (f l[k]) (f x) < ccwSeparation (f l[k]) (f y)) := by
  let b := f l[k]
  have hlow (x : X) (hx : x ∈ l.take k) : f x < b := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_take]
    have hik : i < k := by simpa [List.length_take, Nat.min_eq_left hk.le] using hi
    exact list_lt_of_before hs (hik.trans hk) hk hik
  have hhigh (x : X) (hx : x ∈ l.drop (k+1)) : b < f x := by
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_drop]
    have hlen : k + 1 + i < l.length := by simp only [List.length_drop] at hi; omega
    exact list_lt_of_before hs hk hlen (by omega)
  apply List.pairwise_append.mpr
  refine ⟨?_,?_,?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have hxy := List.pairwise_iff_getElem.mp (hs.drop (i := k+1)) i j hi hj hij
    have h₁ := hhigh _ (List.getElem_mem hi)
    have h₂ := hhigh _ (List.getElem_mem hj)
    change ccwSeparation b (f (l.drop (k+1))[i]) < ccwSeparation b (f (l.drop (k+1))[j])
    simp only [ccwSeparation, ite_eq_right h₁.not_gt, ite_eq_right h₂.not_gt]
    linarith
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have hxy := List.pairwise_iff_getElem.mp (hs.take (i := k)) i j hi hj hij
    have h₁ := hlow _ (List.getElem_mem hi)
    have h₂ := hlow _ (List.getElem_mem hj)
    change ccwSeparation b (f (l.take k)[i]) < ccwSeparation b (f (l.take k)[j])
    simp only [ccwSeparation, ite_eq_left h₁, ite_eq_left h₂]
    linarith
  · intro x hx y hy
    have hx' := hm x (List.mem_of_mem_drop hx)
    have hy' := hm y (List.mem_of_mem_take hy)
    change ccwSeparation b (f x) < ccwSeparation b (f y)
    simp [ccwSeparation,(hhigh x hx).not_gt,hlow y hy]
    linarith [hx'.2,hy'.1]

#print axioms pairwise_ccw_of_sorted_cut

end ThrackleGeometry
