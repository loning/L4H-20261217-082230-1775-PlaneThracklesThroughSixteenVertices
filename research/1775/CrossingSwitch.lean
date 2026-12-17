import CrossingAxisChart

open Set Metric
open scoped Topology

namespace ThrackleGeometry

/-- If a neighbourhood of a Jordan curve agrees with one arc of a transverse
crossing, the other arc passes between the two complementary regions. -/
theorem transverse_crossing_switches_regions (f g : ℝ → P30) (s t : ℝ)
    (C : Set Schoenflies.Plane) (hC : Schoenflies.IsSeparating C)
    (e : OpenPartialHomeomorph P30 P30) (he : (s,t) ∈ e.source)
    (ef : e (s,t) = f s) (eg : ∀ v, e (s,v) = g v)
    (hlocal : ∀ᶠ z : P30 in 𝓝 (s,t), euclideanHomeomorph (e z) ∈ C ↔ z.2 = t) :
      ∃ δ : ℝ, 0 < δ ∧
        (((fun v => euclideanHomeomorph (g v)) '' Ioo (t-δ) t) ⊆ Schoenflies.inside C ∧
          ((fun v => euclideanHomeomorph (g v)) '' Ioo t (t+δ)) ⊆ Schoenflies.outside C ∨
         ((fun v => euclideanHomeomorph (g v)) '' Ioo (t-δ) t) ⊆ Schoenflies.outside C ∧
          ((fun v => euclideanHomeomorph (g v)) '' Ioo t (t+δ)) ⊆ Schoenflies.inside C) := by
  have hc : euclideanHomeomorph (f s) ∈ C := by
    rw [← ef]
    exact ((Filter.Eventually.self_of_nhds hlocal).mpr rfl)
  obtain ⟨δ,hδ,hd⟩ := eventually_nhds_iff_ball.mp
    (hlocal.and (e.open_source.mem_nhds he))
  let Q := Ioo (s-δ) (s+δ) ×ˢ Ioo (t-δ) (t+δ)
  let L₀ := Ioo (s-δ) (s+δ) ×ˢ Ioo (t-δ) t
  let H₀ := Ioo (s-δ) (s+δ) ×ˢ Ioo t (t+δ)
  let E (z : P30) := euclideanHomeomorph (e z)
  let V := E '' Q
  have hQ : IsOpen Q := isOpen_Ioo.prod isOpen_Ioo
  have hs₀ : s ∈ Ioo (s-δ) (s+δ) := ⟨by linarith,by linarith⟩
  have hstQ : (s,t) ∈ Q := ⟨hs₀, by constructor <;> linarith⟩
  have hQball : Q = ball ((s,t) : P30) δ := by
    rw [← ball_prod_same, Real.ball_eq_Ioo, Real.ball_eq_Ioo]
  have hQsub : Q ⊆ e.source := fun z hz => (hd z (hQball ▸ hz)).2
  have hV : IsOpen V := by
    change IsOpen ((euclideanHomeomorph ∘ (e : P30 → P30)) '' Q)
    exact (image_image (euclideanHomeomorph : P30 → Schoenflies.Plane) (e : P30 → P30) Q) ▸ euclideanHomeomorph.isOpenMap _ (e.isOpen_image_of_subset_source hQ hQsub)
  have hv : euclideanHomeomorph (f s) ∈ V := ⟨(s,t),hstQ,congrArg euclideanHomeomorph ef⟩
  have hsplit : E '' L₀ ∪ E '' H₀ = V \ C := by
    ext x
    constructor
    · rintro (⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩)
      · have hz' : z ∈ Q := ⟨hz.1,hz.2.1,hz.2.2.trans (by linarith)⟩
        exact ⟨mem_image_of_mem _ hz',fun hc' => hz.2.2.ne ((hd z (hQball ▸ hz')).1.mp hc')⟩
      · have hz' : z ∈ Q := ⟨hz.1,(by linarith [hz.2.1]),hz.2.2⟩
        exact ⟨mem_image_of_mem _ hz',fun hc' => hz.2.1.ne ((hd z (hQball ▸ hz')).1.mp hc').symm⟩
    · rintro ⟨⟨z,hz,rfl⟩,hn⟩
      have ht' : z.2 ≠ t := fun ht' => hn ((hd z (hQball ▸ hz)).1.mpr ht')
      rcases lt_or_gt_of_ne ht' with hl | hh
      · exact Or.inl (mem_image_of_mem E ⟨hz.1,hz.2.1,hl⟩)
      · exact Or.inr (mem_image_of_mem E ⟨hz.1,hh,hz.2.2⟩)
  have hcont : ContinuousOn E Q :=
    euclideanHomeomorph.continuous.comp_continuousOn (e.continuousOn.mono hQsub)
  have hLsub : L₀ ⊆ Q := fun _ hz => ⟨hz.1,hz.2.1,hz.2.2.trans (by linarith)⟩
  have hHsub : H₀ ⊆ Q := fun _ hz => ⟨hz.1,(by linarith [hz.2.1]),hz.2.2⟩
  have hconnL : IsPreconnected (E '' L₀) :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (hcont.mono hLsub)
  have hconnH : IsPreconnected (E '' H₀) :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (hcont.mono hHsub)
  have lower (v : ℝ) (hv : v ∈ Ioo (t-δ) t) : euclideanHomeomorph (g v) ∈ E '' L₀ :=
    ⟨(s,v),⟨hs₀,hv⟩,congrArg euclideanHomeomorph (eg v)⟩
  have upper (v : ℝ) (hv : v ∈ Ioo t (t+δ)) : euclideanHomeomorph (g v) ∈ E '' H₀ :=
    ⟨(s,v),⟨hs₀,hv⟩,congrArg euclideanHomeomorph (eg v)⟩
  obtain h | h := jordan_local_regions hC hc (hV.mem_nhds hv) hsplit hconnL hconnH
  · exact ⟨δ,hδ,Or.inl ⟨fun _ ⟨v,hv,heq⟩ => heq ▸ h.1 (lower v hv),
      fun _ ⟨v,hv,heq⟩ => heq ▸ h.2 (upper v hv)⟩⟩
  · exact ⟨δ,hδ,Or.inr ⟨fun _ ⟨v,hv,heq⟩ => heq ▸ h.1 (lower v hv),
      fun _ ⟨v,hv,heq⟩ => heq ▸ h.2 (upper v hv)⟩⟩

#print axioms transverse_crossing_switches_regions

end ThrackleGeometry
