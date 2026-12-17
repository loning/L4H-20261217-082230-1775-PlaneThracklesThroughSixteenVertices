import NormalSideConstant

open Set SmoothCrossings
open scoped Topology

namespace ThrackleGeometry

/-- A region assignment at one point of a connected side determines the
assignment of both normal directions everywhere along the side. -/
theorem normal_chart_transport_sides
    (e : OpenPartialHomeomorph Plane Plane) (J W V : Set Schoenflies.Plane)
    (hJ : Schoenflies.IsSeparating J) (hWV : Schoenflies.IsRegionPair J W V)
    (S : Set ℝ) (hS : IsPreconnected S)
    (hsource : ∀ s ∈ S, (s,0) ∈ e.source)
    (hlocal : ∀ s ∈ S, ∀ᶠ z : Plane in 𝓝 (s,0),
      euclideanHomeomorph (e z) ∈ J ↔ z.2 = 0)
    {s : ℝ} (hs : s ∈ S)
    (hanchor : (∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), euclideanHomeomorph (e (s,-u)) ∈ W) ∨
      (∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), euclideanHomeomorph (e (s,u)) ∈ V)) :
    ∀ t ∈ S,
      (∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), euclideanHomeomorph (e (t,-u)) ∈ W) ∧
      (∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), euclideanHomeomorph (e (t,u)) ∈ V) := by
  let negSide (t : ℝ) (U : Set Schoenflies.Plane) :=
    ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), euclideanHomeomorph (e (t,-u)) ∈ U
  let posSide (t : ℝ) (U : Set Schoenflies.Plane) :=
    ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), euclideanHomeomorph (e (t,u)) ∈ U
  have hloc (t : ℝ) (ht : t ∈ S) :
      (negSide t W ∧ posSide t V) ∨ (negSide t V ∧ posSide t W) := by
    obtain ⟨ε,hε,hbox⟩ := normal_chart_jordan_half_boxes e (hsource t ht) hJ (hlocal t ht)
    have htε : t ∈ Ioo (t-ε) (t+ε) := ⟨by linarith,by linarith⟩
    have hN : ∀ᶠ u : ℝ in 𝓝[>] (0 : ℝ), u ∈ Ioo 0 ε := Ioo_mem_nhdsGT hε
    have hneg (U : Set Schoenflies.Plane)
        (h : (euclideanHomeomorph ∘ e) '' (Ioo (t-ε) (t+ε) ×ˢ Ioo (-ε) 0) ⊆ U) :
        negSide t U := hN.mono fun u hu =>
      h (mem_image_of_mem _ ⟨htε,neg_lt_neg hu.2,neg_neg_of_pos hu.1⟩)
    have hpos (U : Set Schoenflies.Plane)
        (h : (euclideanHomeomorph ∘ e) '' (Ioo (t-ε) (t+ε) ×ˢ Ioo 0 ε) ⊆ U) :
        posSide t U := hN.mono fun u hu => h (mem_image_of_mem _ ⟨htε,hu⟩)
    rcases hWV with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases hbox with h | h
    · exact Or.inl ⟨hneg _ h.1,hpos _ h.2⟩
    · exact Or.inr ⟨hneg _ h.1,hpos _ h.2⟩
    · exact Or.inr ⟨hneg _ h.1,hpos _ h.2⟩
    · exact Or.inl ⟨hneg _ h.1,hpos _ h.2⟩
  have hn (t : ℝ) (h₁ : negSide t W) (h₂ : negSide t V) : False := by
    obtain ⟨_,hm,hn⟩ := (h₁.and h₂).exists
    exact disjoint_left.mp hWV.disjoint hm hn
  have hp (t : ℝ) (h₁ : posSide t W) (h₂ : posSide t V) : False := by
    obtain ⟨_,hm,hn⟩ := (h₁.and h₂).exists
    exact disjoint_left.mp hWV.disjoint hm hn
  have hstart : negSide s W ∧ posSide s V :=
    (hloc s hs).resolve_right fun h => hanchor.elim (fun hs => hn s hs h.1) (fun hs => hp s h.2 hs)
  have hconstant := normal_chart_positive_side_constant e J hJ S hS hsource hlocal
  intro t ht
  refine (hloc t ht).resolve_right fun hbad => ?_
  have heq : posSide s (Schoenflies.inside J) ↔ posSide t (Schoenflies.inside J) :=
    hconstant s hs t ht
  rcases hWV with ⟨hwi,hvo⟩ | ⟨hwo,hvi⟩
  · exact hp s (hwi.symm ▸ heq.mpr (hwi ▸ hbad.2)) hstart.2
  · exact hp t hbad.2 (hvi.symm ▸ heq.mp (hvi ▸ hstart.2))


#print axioms normal_chart_transport_sides

end ThrackleGeometry
