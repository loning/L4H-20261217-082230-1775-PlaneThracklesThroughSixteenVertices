import CompactInjectiveThickening
import SmoothCrossings
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.LinearCombination

open Set Metric Topology ContinuousLinearMap
open SmoothCrossings (Plane)

namespace ThrackleGeometry

/-- Counterclockwise quarter-turn in the real coordinate plane. -/
def quarterTurn (v : Plane) : Plane := (-v.2, v.1)

/-- Normal coordinates along a parametrised planar curve. -/
noncomputable def normalCoordinates (g : ℝ → Plane) (z : Plane) : Plane :=
  g z.1 + z.2 • quarterTurn (deriv g z.1)

private theorem continuous_normalCoordinates (g : ℝ → Plane) (hg : ContDiff ℝ 2 g) :
    Continuous (normalCoordinates g) := by
  have hn : Continuous (fun t => quarterTurn (deriv g t)) := by
    have hd := hg.continuous_deriv (by decide)
    exact (continuous_snd.comp hd).neg.prodMk (continuous_fst.comp hd)
  exact (hg.continuous.comp continuous_fst).add (continuous_snd.smul (hn.comp continuous_fst))

theorem normalCoordinates_hasStrictFDerivAt (g : ℝ → Plane) (hg : ContDiff ℝ 2 g)
    (s : ℝ) (hs : deriv g s ≠ 0) :
    ∃ E : Plane ≃L[ℝ] Plane,
      (∀ z : Plane, E z = z.1 • deriv g s + z.2 • quarterTurn (deriv g s)) ∧
      HasStrictFDerivAt (normalCoordinates g) (E : Plane →L[ℝ] Plane) (s, 0) := by
  let v := deriv g s
  let n := quarterTurn v
  let A : Plane →L[ℝ] Plane :=
    (toSpanSingleton ℝ v).comp (fst ℝ ℝ ℝ) + (snd ℝ ℝ ℝ).smulRight n
  have hA (z : Plane) : A z = z.1 • v + z.2 • n := by
    simp [A, toSpanSingleton_apply]
  have hv : 0 < v.1 ^ 2 + v.2 ^ 2 := by
    by_contra! h
    have h₁ : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have h₂ : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    exact hs (Prod.ext h₁ h₂)
  have hAinj : Function.Injective A := by
    apply A.toLinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro z hz
    change A z = 0 at hz
    rw [hA] at hz
    have h₁ : z.1 * v.1 - z.2 * v.2 = 0 := by
      simpa [n, quarterTurn, sub_eq_add_neg, mul_neg] using congrArg Prod.fst hz
    have h₂ : z.1 * v.2 + z.2 * v.1 = 0 := by
      simpa [n, quarterTurn] using congrArg Prod.snd hz
    have hz₁ : z.1 * (v.1 ^ 2 + v.2 ^ 2) = 0 := by linear_combination v.1 * h₁ + v.2 * h₂
    have hz₂ : z.2 * (v.1 ^ 2 + v.2 ^ 2) = 0 := by linear_combination -v.2 * h₁ + v.1 * h₂
    exact Prod.ext ((mul_eq_zero.mp hz₁).resolve_right hv.ne')
      ((mul_eq_zero.mp hz₂).resolve_right hv.ne')
  let E := (LinearEquiv.ofInjectiveEndo A.toLinearMap hAinj).toContinuousLinearEquiv
  have hnormal : ContDiff ℝ 1 (fun t => quarterTurn (deriv g t)) := by
    have hd : ContDiff ℝ 1 (deriv g) := hg.deriv'
    exact (contDiff_snd.comp hd).neg.prodMk (contDiff_fst.comp hd)
  let z : Plane := (s, 0)
  have hg' : HasStrictFDerivAt g (toSpanSingleton ℝ v) s :=
    ((hg.of_le (by decide : 1 ≤ (2 : WithTop ℕ∞))).contDiffAt.hasStrictFDerivAt
      (by decide)).hasStrictDerivAt.hasStrictFDerivAt
  let normal (t : ℝ) := quarterTurn (deriv g t)
  have hn' : HasStrictFDerivAt normal (fderiv ℝ normal s) s :=
    hnormal.contDiffAt.hasStrictFDerivAt (by decide)
  have hscale := (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := z)).smul
    (hn'.comp z hasStrictFDerivAt_fst)
  have hderiv : HasStrictFDerivAt (normalCoordinates g) (E : Plane →L[ℝ] Plane) z := by
    have heq : (E : Plane →L[ℝ] Plane) = A := rfl
    rw [heq]
    have heqfun : normalCoordinates g = (fun x : Plane => g x.1) +
        (Prod.snd : Plane → ℝ) • (fun x : Plane => quarterTurn (deriv g x.1)) := by
      funext x
      rfl
    rw [heqfun]
    simpa [z, A, normal, n, v] using (hg'.comp z hasStrictFDerivAt_fst).add hscale
  exact ⟨E, hA, hderiv⟩

private theorem normalCoordinates_open_chart (g : ℝ → Plane) (hg : ContDiff ℝ 2 g)
    (s : ℝ) (hs : deriv g s ≠ 0) :
    ∃ e : OpenPartialHomeomorph Plane Plane, (s, 0) ∈ e.source ∧
      (e : Plane → Plane) = normalCoordinates g := by
  obtain ⟨_, _, hderiv⟩ := normalCoordinates_hasStrictFDerivAt g hg s hs
  exact ⟨hderiv.toOpenPartialHomeomorph _, hderiv.mem_toOpenPartialHomeomorph_source,
    hderiv.toOpenPartialHomeomorph_coe⟩

/-- The normal coordinates of a regular embedded compact arc are injective
on a whole open thickening of its zero section, including both ends. -/
theorem normalCoordinates_injective_thickening (g : ℝ → Plane)
    (hg : ContDiff ℝ 2 g) (hinj : InjOn g (Icc 0 1))
    (hregular : ∀ s ∈ Icc (0 : ℝ) 1, deriv g s ≠ 0) :
    ∃ ε > 0, InjOn (normalCoordinates g)
      (thickening ε (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ))) := by
  apply injective_on_compact_thickening (isCompact_Icc.prod isCompact_singleton)
    (continuous_normalCoordinates g hg)
  · rintro ⟨s,t⟩ ⟨hs,ht⟩ ⟨u,w⟩ ⟨hu,hw⟩ heq
    have ht' : t = 0 := ht
    have hw' : w = 0 := hw
    subst t
    subst w
    exact Prod.ext (hinj hs hu (by simpa [normalCoordinates] using heq)) rfl
  · rintro ⟨s,t⟩ ⟨hs,ht⟩
    have ht' : t = 0 := ht
    subst t
    obtain ⟨e,hz,he⟩ := normalCoordinates_open_chart g hg s (hregular s hs)
    exact ⟨e.source, e.open_source, hz, he ▸ e.injOn⟩

#print axioms normalCoordinates_injective_thickening

/-- A regular embedded compact arc has one open normal-coordinate chart around
its entire zero section. -/
theorem normalCoordinates_regular_arc (g : ℝ → Plane)
    (hg : ContDiff ℝ 2 g) (hinj : InjOn g (Icc 0 1))
    (hregular : ∀ s ∈ Icc (0 : ℝ) 1, deriv g s ≠ 0) :
    ∃ ε > 0,
      ∃ e : OpenPartialHomeomorph Plane Plane,
        e.source = thickening ε (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) ∧
        (e : Plane → Plane) = normalCoordinates g := by
  let K := Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)
  let U : Set Plane := ⋃ e : OpenPartialHomeomorph Plane Plane,
    ⋃ (_ : (e : Plane → Plane) = normalCoordinates g), e.source
  have hU : IsOpen U := isOpen_iUnion fun e => isOpen_iUnion fun _ => e.open_source
  have hKU : K ⊆ U := by
    rintro ⟨s,t⟩ ⟨hs,ht⟩
    have ht' : t = 0 := ht
    subst t
    obtain ⟨e,he,h⟩ := normalCoordinates_open_chart g hg s (hregular s hs)
    exact mem_iUnion.mpr ⟨e,mem_iUnion.mpr ⟨h,he⟩⟩
  obtain ⟨ε₁,h₁,hinj₁⟩ := normalCoordinates_injective_thickening g hg hinj hregular
  obtain ⟨ε₂,h₂,hsub₂⟩ := (isCompact_Icc.prod isCompact_singleton : IsCompact K)
    |>.exists_thickening_subset_open hU hKU
  let ε := min ε₁ ε₂
  let V := thickening ε K
  have hV : IsOpen V := isOpen_thickening
  have hVU : V ⊆ U := (thickening_mono (min_le_right _ _) K).trans hsub₂
  have hVinj : InjOn (normalCoordinates g) V :=
    hinj₁.mono (thickening_mono (min_le_left _ _) K)
  let f : V → Plane := fun z => normalCoordinates g z
  have hfopen : IsOpenMap f := by
    intro A hA
    obtain ⟨B,hB,rfl⟩ := isOpen_induced_iff.mp hA
    have himage : f '' (Subtype.val ⁻¹' B) = normalCoordinates g '' (V ∩ B) := by
      ext x
      constructor
      · rintro ⟨⟨z,hz⟩,hzB,rfl⟩
        exact ⟨z,⟨hz,hzB⟩,rfl⟩
      · rintro ⟨z,⟨hz,hzB⟩,rfl⟩
        exact ⟨⟨z,hz⟩,hzB,rfl⟩
    rw [himage]
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨z,⟨hzV,hzB⟩,rfl⟩
    obtain ⟨e,he⟩ := mem_iUnion.mp (hVU hzV)
    obtain ⟨heq,hze⟩ := mem_iUnion.mp he
    let W := (V ∩ B) ∩ e.source
    have hW : IsOpen W := (hV.inter hB).inter e.open_source
    have hOpen := e.isOpen_image_of_subset_source hW (show W ⊆ e.source from inter_subset_right)
    rw [heq] at hOpen
    exact ⟨normalCoordinates g '' W,image_mono inter_subset_left,hOpen,
      mem_image_of_mem _ ⟨⟨hzV,hzB⟩,hze⟩⟩
  let pe := hVinj.toPartialEquiv (normalCoordinates g) V
  let chart := OpenPartialHomeomorph.ofContinuousOpenRestrict pe
    (continuous_normalCoordinates g hg).continuousOn hfopen hV
  exact ⟨ε, lt_min h₁ h₂, chart, rfl, rfl⟩

#print axioms normalCoordinates_regular_arc

end ThrackleGeometry
