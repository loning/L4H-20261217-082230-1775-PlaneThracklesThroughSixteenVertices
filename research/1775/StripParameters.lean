import NormalCrossingMonotone
import Mathlib.Topology.Order.IntermediateValue

open Set

namespace ThrackleGeometry

/-- A strictly increasing coordinate through zero cuts a small strip in one
closed parameter interval, with exactly one parameter on each side. -/
theorem monotone_strip_parameters {f : ℝ → ℝ} {a t b : ℝ} (hat : a < t) (htb : t < b)
    (hcont : ContinuousOn f (Icc a b)) (hmono : StrictMonoOn f (Icc a b)) (hzero : f t = 0) :
    ∃ ε > 0, ∀ δ ∈ Ioo (0 : ℝ) ε,
      ∃ x ∈ Ioo a t, ∃ y ∈ Ioo t b,
        f x = -δ ∧ f y = δ ∧
        (∀ u ∈ Icc a b, f u ∈ Icc (-δ) δ ↔ u ∈ Icc x y) ∧
        (∀ u ∈ Icc a b, f u ∈ Ioo (-δ) δ ↔ u ∈ Ioo x y) := by
  have hab : a < b := hat.trans htb
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have ht : t ∈ Icc a b := ⟨hat.le,htb.le⟩
  have hfa := hmono ha ht hat
  have hfb := hmono ht hb htb
  rw [hzero] at hfa hfb
  let ε := min (-f a) (f b)
  have hε : 0 < ε := lt_min (neg_pos.mpr hfa) hfb
  refine ⟨ε,hε,?_⟩
  rintro δ ⟨hδ,hδε⟩
  have hδa : δ < -f a := hδε.trans_le (min_le_left ..)
  have hδb : δ < f b := hδε.trans_le (min_le_right ..)
  have hleft : -δ ∈ Icc (f a) (f b) := ⟨by linarith,by linarith⟩
  have hright : δ ∈ Icc (f a) (f b) := ⟨by linarith,hδb.le⟩
  obtain ⟨x,hx,hxval⟩ := intermediate_value_Icc hab.le hcont hleft
  obtain ⟨y,hy,hyval⟩ := intermediate_value_Icc hab.le hcont hright
  have hxat : x ∈ Ioo a t := by
    constructor
    · rcases hx.1.eq_or_lt with heq | hlt
      · subst x
        linarith
      · exact hlt
    · by_contra! heq
      have hh := hmono.monotoneOn ht hx heq
      rw [hzero, hxval] at hh
      linarith
  have hytb : y ∈ Ioo t b := by
    constructor
    · by_contra! heq
      have hh := hmono.monotoneOn hy ht heq
      rw [hzero,hyval] at hh
      linarith
    · rcases hy.2.lt_or_eq with hlt | heq
      · exact hlt
      · subst y
        linarith
  refine ⟨x,hxat,y,hytb,hxval,hyval,?_ ,?_⟩
  · intro u hu
    rw [← hxval, ← hyval]
    exact and_congr (hmono.le_iff_le hx hu) (hmono.le_iff_le hu hy)
  · intro u hu
    rw [← hxval, ← hyval]
    exact and_congr (hmono.lt_iff_lt hx hu) (hmono.lt_iff_lt hu hy)

#print axioms monotone_strip_parameters

end ThrackleGeometry
