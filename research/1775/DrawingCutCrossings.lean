import CrossingCutStrip
import CutEdgeLocalization

open Set Metric SmoothCrossings Filter
open scoped Topology

namespace ThrackleGeometry

theorem cut_crossing_data
    {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}
    (h : drawing30 p a b c) (r i : Fin m) (hi : i ≠ r) (hir : independent a b i r)
    (τ : ℝ) (hτ : 0 < τ) (e : OpenPartialHomeomorph Plane Plane)
    (hsource : ∀ s ∈ Icc (0 : ℝ) 1, (s,0) ∈ e.source)
    (heq : (e : Plane → Plane) = normalCoordinates (c r)) :
    ∃ l u : ℝ, l ∈ Ioo 0 (meeting h i r).1 ∧ u ∈ Ioo (meeting h i r).1 1 ∧
      (∀ t ∈ Icc l u, c i t ∈ e.target ∧ (e.symm (c i t)).1 ∈ Ioo 0 1 ∧
        |(e.symm (c i t)).1 - (meeting h i r).2| < τ ∧
        deriv (fun u => (e.symm (c i u)).2) t ≠ 0) ∧
      ∃ ε > 0, ∀ δ ∈ Ioo (0 : ℝ) ε, ∀ w > 0,
        ∃ x ∈ Ioo l (meeting h i r).1, ∃ y ∈ Ioo (meeting h i r).1 u,
          (e.symm (c i x)).2 = (if crossingSign h i r = 1 then δ else -δ) ∧
          (e.symm (c i y)).2 = (if crossingSign h i r = 1 then -δ else δ) ∧
          (∀ t ∈ Icc l u, e.symm (c i t) ∈ cutRectangleWithCaps w δ ↔ t ∈ Icc x y) ∧
          (∀ t ∈ Icc l u, e.symm (c i t) ∈ cutRectangleInteriorWithCaps w δ ↔ t ∈ Ioo x y) := by
  obtain ⟨ht,hs⟩ := meeting_interior h hi hir
  obtain ⟨ht',hs',hmeet⟩ := meeting_spec h hi
  let t := (meeting h i r).1
  let s := (meeting h i r).2
  have hrreg : deriv (c r) s ≠ 0 := (h.2.2.2.1 r).2.2.2.2.1 _ hs'
  have hireg : deriv (c i) t ≠ 0 := (h.2.2.2.1 i).2.2.2.2.1 _ ht'
  have htrans := (h.2.2.2.2 r i hi.symm).2 s hs' t ht' hmeet.symm
  have hdet : crossingDet (deriv (c r) s) (deriv (c i) t) ≠ 0 :=
    det_ne_zero_of_transverse hireg htrans
  have hg : ContDiff ℝ 2 (c r) := (h.2.2.2.1 r).2.2.1.of_le (by simp)
  have hf : ContDiff ℝ 1 (c i) := (h.2.2.2.1 i).2.2.1.of_le (by simp)
  obtain ⟨l,u,hl,hu,hlocal,ε,hε,hstrip⟩ :=
    crossing_cut_strip_with_caps (c r) (c i) hg hf s t τ hτ hs ht hrreg hmeet hdet e (hsource _ hs') heq
  refine ⟨l,u,hl,hu,hlocal,ε,hε,?_⟩
  intro δ hδ w hw
  obtain ⟨x,hx,y,hy,hx',hy',hc,ho⟩ := hstrip δ hδ w hw
  have hs' : (0 < crossingDet (deriv (c r) s) (deriv (c i) t)) ↔
      crossingSign h i r ≠ 1 := by
    unfold crossingSign
    have he : crossingDet (deriv (c i) t) (deriv (c r) s) =
        -crossingDet (deriv (c r) s) (deriv (c i) t) := by unfold crossingDet; ring
    change _ ↔ (if 0 < crossingDet (deriv (c i) t) (deriv (c r) s) then (1 : ℤ)
      else -1) ≠ 1
    rw [he]
    rcases lt_or_gt_of_ne hdet with hneg | hpos
    · simp [hneg.not_gt, neg_pos.mpr hneg]
    · simp [hpos, (neg_neg_of_pos hpos).not_gt]
  refine ⟨x,hx,y,hy,?_,?_,hc,ho⟩
  · by_cases hsign : crossingSign h i r = 1
    · have hnot : ¬ 0 < crossingDet (deriv (c r) s) (deriv (c i) t) :=
        fun hp => hs'.mp hp hsign
      simpa [hsign,hnot] using hx'
    · simpa [hsign,hs'.mpr hsign] using hx'
  · by_cases hsign : crossingSign h i r = 1
    · have hnot : ¬ 0 < crossingDet (deriv (c r) s) (deriv (c i) t) :=
        fun hp => hs'.mp hp hsign
      simpa [hsign,hnot] using hy'
    · simpa [hsign,hs'.mpr hsign] using hy'

theorem in_chart_image_iff {e : OpenPartialHomeomorph Plane Plane} {Q : Set Plane}
    (hQ : Q ⊆ e.source) {z : Plane} (hz : z ∈ e.target) :
    z ∈ e '' Q ↔ e.symm z ∈ Q := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    rw [e.left_inv (hQ hw)]
    exact hw
  · intro h
    exact ⟨e.symm z,h,e.right_inv hz⟩

#print axioms cut_crossing_data

/-- One normal cut works for all edges crossing the cut edge in its interior.
Each crossed edge meets the cut in exactly one closed parameter interval, with
the entry and exit sides determined by its sign in the extracted pattern. -/
theorem drawing_cut_crossings
    {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}
    (h : drawing30 p a b c) (r : Fin m) :
    ∃ (δ : ℝ) (e : OpenPartialHomeomorph Plane Plane),
      0 < δ ∧ (e : Plane → Plane) = normalCoordinates (c r) ∧
      cutRectangle δ ⊆ e.source ∧
      IsCompact (e '' cutRectangle δ) ∧
      IsOpen (e '' cutRectangleInterior δ) ∧
      c r '' Icc 0 1 ⊆ e '' cutRectangleInterior δ ∧
      ∀ i, i ≠ r → independent a b i r →
        ∃ x ∈ Ioo 0 (meeting h i r).1, ∃ y ∈ Ioo (meeting h i r).1 1,
          (e.symm (c i x)).2 = (if crossingSign h i r = 1 then δ else -δ) ∧
          (e.symm (c i y)).2 = (if crossingSign h i r = 1 then -δ else δ) ∧
          (e.symm (c i x)).1 ∈ Ioo 0 1 ∧ (e.symm (c i y)).1 ∈ Ioo 0 1 ∧
          (∀ t ∈ Icc (0 : ℝ) 1, c i t ∈ e '' cutRectangle δ ↔ t ∈ Icc x y) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, c i t ∈ e '' cutRectangleInterior δ ↔ t ∈ Ioo x y) := by
  classical
  let g := c r
  have hg : ContDiff ℝ 2 g := (h.2.2.2.1 r).2.2.1.of_le (by simp)
  have hgI := (h.2.2.2.1 r).2.2.2.1
  have hgR := (h.2.2.2.1 r).2.2.2.2.1
  obtain ⟨e,heq,hsource,η,hη,hbox⟩ :=
    normal_cut_rectangle g hg hgI hgR (O := univ) isOpen_univ (subset_univ _)
  let J := {i : Fin m // i ≠ r ∧ independent a b i r}
  have hdata (i : J) := cut_crossing_data h r i.1 i.2.1 i.2.2 1 zero_lt_one e hsource heq
  choose l u hl hu hloc ε hε hstrip using hdata
  let U (i : Fin m) : Set ℝ :=
    if hi : i ≠ r ∧ independent a b i r then Ioo (l ⟨i,hi⟩) (u ⟨i,hi⟩) else univ
  have hU (i : Fin m) : IsOpen (U i) := by unfold U; split <;> simp [isOpen_Ioo, isOpen_univ]
  have hmeet (i : Fin m) (_ : i ≠ r) : (meeting h i r).1 ∈ U i := by
    unfold U
    split
    · rename_i hi
      exact ⟨(hl ⟨i,hi⟩).2,(hu ⟨i,hi⟩).1⟩
    · exact mem_univ _
  obtain ⟨κ,hκ,hκlocal⟩ := cut_edge_neighborhood_localizes_meetings h r U hU hmeet
  have hparamOpen : IsOpen (e.source ∩ e ⁻¹' thickening κ (g '' Icc 0 1)) :=
    e.continuousOn.isOpen_inter_preimage e.open_source isOpen_thickening
  have hparamBase : Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ⊆
      e.source ∩ e ⁻¹' thickening κ (g '' Icc 0 1) := by
    rintro ⟨s,t⟩ ⟨hs,ht⟩
    have ht' : t = 0 := ht
    subst t
    refine ⟨hsource s hs,?_⟩
    change e (s,0) ∈ thickening κ (g '' Icc 0 1)
    rw [heq]
    simpa [normalCoordinates] using self_subset_thickening hκ _
      (show g s ∈ g '' Icc 0 1 from mem_image_of_mem g hs)
  obtain ⟨L,hL,hfit⟩ := (isCompact_Icc.prod isCompact_singleton)
    |>.exists_thickening_subset_open hparamOpen hparamBase
  have hbound (b : ℝ) (hb : 0 < b) : ∀ᶠ d in 𝓝[>] (0 : ℝ), d ∈ Ioo (0 : ℝ) b :=
    Ioo_mem_nhdsGT hb
  have hall : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ i : J, d ∈ Ioo (0 : ℝ) (ε i) :=
    eventually_all.mpr fun i => hbound (ε i) (hε i)
  obtain ⟨δ,hδη,hδL,hδε⟩ := ((hbound η hη).and ((hbound L hL).and hall)).exists
  obtain ⟨hQ,hcompact,hopen,hcovers,_⟩ := hbox δ hδη
  have hN : e '' cutRectangle δ ⊆ thickening κ (g '' Icc 0 1) :=
    image_subset_iff.mpr ((cutRectangle_subset_thickening hδL.1 hδL.2).trans
      (hfit.trans inter_subset_right))
  have hI : cutRectangleInterior δ ⊆ cutRectangle δ :=
    fun _ hx => ⟨Ioo_subset_Icc_self hx.1,Ioo_subset_Icc_self hx.2⟩
  refine ⟨δ,e,hδη.1,heq,hQ,hcompact,hopen,hcovers,?_⟩
  intro i hi hir
  let j : J := ⟨i,hi,hir⟩
  obtain ⟨x,hx,y,hy,hx',hy',hc,ho⟩ := hstrip j δ (hδε j) δ hδη.1
  have hxB : x ∈ Icc (l j) (u j) := ⟨hx.1.le,(hx.2.trans (hu j).1).le⟩
  have hyB : y ∈ Icc (l j) (u j) := ⟨((hl j).2.trans hy.1).le,hy.2.le⟩
  have action (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hm : c i t ∈ e '' cutRectangle δ) :
      t ∈ Icc (l j) (u j) := by
    have hloc' := hκlocal i hi t ht (hN hm)
    have hindex : i ≠ r ∧ independent a b i r := ⟨hi,hir⟩
    change t ∈ (if hi' : i ≠ r ∧ independent a b i r then
      Ioo (l ⟨i,hi'⟩) (u ⟨i,hi'⟩) else univ) at hloc'
    rw [dite_eq_left hindex] at hloc'
    exact Ioo_subset_Icc_self hloc'
  refine ⟨x,⟨(hl j).1.trans hx.1,hx.2⟩,y,⟨hy.1,hy.2.trans (hu j).2⟩,
      hx',hy',(hloc j x hxB).2.1,(hloc j y hyB).2.1,?_,?_⟩
  · intro t ht
    constructor
    · intro hm
      have hb := action t ht hm
      exact (hc _ hb).mp ((in_chart_image_iff hQ (hloc j t hb).1).mp hm)
    · intro hm
      have hb := Icc_subset_Icc hx.1.le hy.2.le hm
      exact (in_chart_image_iff hQ (hloc j t hb).1).mpr ((hc _ hb).mpr hm)
  · intro t ht
    constructor
    · intro hm
      have hb := action t ht (image_mono hI hm)
      exact (ho _ hb).mp ((in_chart_image_iff (hI.trans hQ) (hloc j t hb).1).mp hm)
    · intro hm
      have hb := Icc_subset_Icc hx.1.le hy.2.le (Ioo_subset_Icc_self hm)
      exact (in_chart_image_iff (hI.trans hQ) (hloc j t hb).1).mpr ((ho _ hb).mpr hm)

#print axioms drawing_cut_crossings

end ThrackleGeometry
