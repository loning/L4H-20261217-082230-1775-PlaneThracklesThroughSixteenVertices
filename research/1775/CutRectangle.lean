import NormalCoordinates

open Set Metric SmoothCrossings

namespace ThrackleGeometry

/-- A closed rectangular neighborhood of the zero section in normal coordinates. -/
def cutRectangle (δ : ℝ) : Set Plane := Icc (-δ) (1+δ) ×ˢ Icc (-δ) δ

/-- The open rectangle inside the boundary of the cut. -/
def cutRectangleInterior (δ : ℝ) : Set Plane := Ioo (-δ) (1+δ) ×ˢ Ioo (-δ) δ

theorem cutRectangle_subset_thickening {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε) :
    cutRectangle δ ⊆ thickening ε (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) := by
  intro q hq
  let s := max 0 (min 1 q.1)
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨le_max_left ..,max_le (by norm_num) (min_le_left ..)⟩
  have hs' : dist q.1 s ≤ δ := by
    rw [Real.dist_eq, abs_le]
    change -δ ≤ q.1 - s ∧ q.1 - s ≤ δ
    change (-δ ≤ q.1 ∧ q.1 ≤ 1 + δ) ∧ (-δ ≤ q.2 ∧ q.2 ≤ δ) at hq
    dsimp [s]
    rcases le_total q.1 0 with h₀ | h₀
    · rw [min_eq_right (h₀.trans (by norm_num)), max_eq_left h₀]
      constructor <;> linarith [hq.1.1]
    · rcases le_total q.1 1 with h₁ | h₁
      · rw [min_eq_right h₁, max_eq_right h₀]
        constructor <;> linarith
      · rw [min_eq_left h₁, max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
        constructor <;> linarith [hq.1.2]
  have ht' : dist q.2 0 ≤ δ := by simpa [Real.dist_eq, abs_le] using hq.2
  exact mem_thickening_iff.mpr ⟨(s,0),⟨hs,rfl⟩,by
    rw [Prod.dist_eq]
    exact max_lt (hs'.trans_lt hδε) (ht'.trans_lt hδε)⟩

/-- The cut edge is contained in an open rectangle in a normal chart. The
closed rectangle stays inside any prescribed open neighborhood of the edge. -/
theorem normal_cut_rectangle (g : ℝ → Plane) (hg : ContDiff ℝ 2 g)
    (hinj : InjOn g (Icc 0 1)) (hregular : ∀ s ∈ Icc (0 : ℝ) 1, deriv g s ≠ 0)
    {O : Set Plane} (hO : IsOpen O) (hgO : g '' Icc 0 1 ⊆ O) :
    ∃ e : OpenPartialHomeomorph Plane Plane,
      (e : Plane → Plane) = normalCoordinates g ∧
      (∀ s ∈ Icc (0 : ℝ) 1, (s,0) ∈ e.source) ∧
      ∃ η > 0, ∀ δ ∈ Ioo (0 : ℝ) η, cutRectangle δ ⊆ e.source ∧
      IsCompact (e '' cutRectangle δ) ∧
      IsOpen (e '' cutRectangleInterior δ) ∧
      g '' Icc 0 1 ⊆ e '' cutRectangleInterior δ ∧
      e '' cutRectangle δ ⊆ O := by
  obtain ⟨ε,hε,e,he,heq⟩ := normalCoordinates_regular_arc g hg hinj hregular
  let K := Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_singleton
  have hopen : IsOpen (e.source ∩ e ⁻¹' O) :=
    e.continuousOn.isOpen_inter_preimage e.open_source hO
  have hsub : K ⊆ e.source ∩ e ⁻¹' O := by
    rintro ⟨s,t⟩ ⟨hs,ht⟩
    have ht' : t = 0 := ht
    subst t
    refine ⟨he ▸ self_subset_thickening hε K ⟨hs,rfl⟩,?_⟩
    change e (s,0) ∈ O
    rw [heq]
    simpa [normalCoordinates] using hgO (mem_image_of_mem g hs)
  obtain ⟨η,hη,hsmall⟩ := hK.exists_thickening_subset_open hopen hsub
  refine ⟨e,heq,fun s hs => (hsub (show (s, (0 : ℝ)) ∈ K from ⟨hs,rfl⟩)).1,η,hη,?_⟩
  rintro δ ⟨hδ,hδε⟩
  have hQ := (cutRectangle_subset_thickening hδ hδε).trans hsmall
  have hS : cutRectangle δ ⊆ e.source := hQ.trans inter_subset_left
  have hI : cutRectangleInterior δ ⊆ cutRectangle δ :=
    fun _ hx => ⟨Ioo_subset_Icc_self hx.1,Ioo_subset_Icc_self hx.2⟩
  refine ⟨hS,?_,?_,?_,image_subset_iff.mpr (hQ.trans inter_subset_right)⟩
  · exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (e.continuousOn.mono hS)
  · exact e.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) (hI.trans hS)
  · rintro _ ⟨s,hs,rfl⟩
    refine ⟨(s,0),⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,
      by constructor <;> linarith⟩,?_⟩
    rw [heq]
    simp [normalCoordinates]

#print axioms normal_cut_rectangle

end ThrackleGeometry
