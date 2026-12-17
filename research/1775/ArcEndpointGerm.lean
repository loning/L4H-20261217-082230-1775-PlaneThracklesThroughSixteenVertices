import Schoenflies.Subarc

open Set
open scoped Topology

namespace Schoenflies

/-- A connected initial segment contained in an arc contains all
points of that arc sufficiently close to the common endpoint. -/
theorem IsArcBetween.eventually_mem_initial_piece {A S : Set Plane} {p q : Plane}
    (hA : IsArcBetween A p q) (hS : IsPreconnected S) (hsub : S ⊆ A)
    (hp : p ∈ S) (hne : ∃ v ∈ S, v ≠ p) :
    ∀ᶠ v in 𝓝 p, v ∈ A ↔ v ∈ S := by
  obtain ⟨f,hf,hi,himg,h0,_⟩ := hA
  obtain ⟨v,hv,hvp⟩ := hne
  obtain ⟨t,ht,hft⟩ := himg.symm ▸ hsub hv
  let g : Icc (0 : ℝ) 1 → Plane := fun u => f u.val
  let : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hg : Continuous g := continuousOn_iff_continuous_domRestrict.mp hf
  have hgi : Function.Injective g := fun s t he => Subtype.ext (hi s.property t.property he)
  have hSRange : S ⊆ range g := by
    intro z hz
    obtain ⟨u,hu,he⟩ := himg.symm ▸ hsub hz
    exact ⟨⟨u,hu⟩,he⟩
  have hpre : IsPreconnected (g ⁻¹' S) := hS.preimage_of_isClosedMap hgi hg.isClosedMap hSRange
  have hc : IsPreconnected ((↑) '' (g ⁻¹' S) : Set ℝ) :=
    hpre.image Subtype.val continuous_subtype_val.continuousOn
  have hS₀ : (0 : ℝ) ∈ ((↑) '' (g ⁻¹' S) : Set ℝ) :=
    ⟨⟨0,zero_mem_I⟩,show f 0 ∈ S from h0.symm ▸ hp,rfl⟩
  have hSt : t ∈ ((↑) '' (g ⁻¹' S) : Set ℝ) :=
    ⟨⟨t,ht⟩,show f t ∈ S from hft.symm ▸ hv,rfl⟩
  have hP : f '' Icc 0 t ⊆ S := by
    rintro _ ⟨s,hs,rfl⟩
    obtain ⟨u,hu,he⟩ := hc.Icc_subset hS₀ hSt hs
    change f u.val ∈ S at hu
    rwa [he] at hu
  have ht₀ : 0 < t := lt_of_le_of_ne ht.1 (fun he => hvp (hft.symm.trans (he ▸ h0)))
  have hfar : IsClosed (f '' Icc t 1) :=
    (isCompact_Icc.image_of_continuousOn (hf.mono (Icc_subset_Icc ht.1 le_rfl))).isClosed
  have hnot : p ∉ f '' Icc t 1 := by
    rintro ⟨u,hu,he⟩
    exact ht₀.not_ge (hi ⟨ht.1.trans hu.1,hu.2⟩ zero_mem_I (he.trans h0.symm) ▸ hu.1)
  filter_upwards [hfar.isOpen_compl.mem_nhds hnot] with z hz
  refine ⟨fun h => ?_,fun h => hsub h⟩
  obtain ⟨u,hu,rfl⟩ := himg.symm ▸ h
  have hu' : u ≤ t := le_of_not_gt fun hn => hz ⟨u,⟨hn.le,hu.2⟩,rfl⟩
  exact hP (mem_image_of_mem _ ⟨hu.1,hu'⟩)

#print axioms IsArcBetween.eventually_mem_initial_piece

end Schoenflies
