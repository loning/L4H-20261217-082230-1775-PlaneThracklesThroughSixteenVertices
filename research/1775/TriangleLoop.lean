import NoTripleThrackle
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Piecewise

open Set

namespace ThrackleGeometry

private noncomputable def triangleLoop (f g h : ℝ → P30) (x : ℝ) : P30 :=
  if x ≤ 1 then f x else if x ≤ 2 then g (x-1) else h (x-2)

theorem triangle_arcs_form_embedded_circle (f g h : ℝ → P30)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (join₁ : f 1 = g 0) (join₂ : g 1 = h 0) (join₃ : h 1 = f 0)
    (inj₁ : InjOn f (Icc 0 1)) (inj₂ : InjOn g (Icc 0 1)) (inj₃ : InjOn h (Icc 0 1))
    (meet₁ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, f x = g y → x = 1 ∧ y = 0)
    (meet₂ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, g x = h y → x = 1 ∧ y = 0)
    (meet₃ : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, h x = f y → x = 1 ∧ y = 0) :
    ∃ γ : AddCircle (3 : ℝ) → P30, Continuous γ ∧ Function.Injective γ ∧
      range γ = f '' Icc 0 1 ∪ g '' Icc 0 1 ∪ h '' Icc 0 1 := by
  letI : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩
  let F := triangleLoop f g h
  have closed : F 0 = F 3 := by
    norm_num [F,triangleLoop]
    exact join₃.symm
  have cont₂ : Continuous (fun x : ℝ => if x ≤ 2 then g (x-1) else h (x-2)) := by
    let g' (x : ℝ) := g (x-1)
    let h' (x : ℝ) := h (x-2)
    apply Continuous.piecewise (s := Iic (2 : ℝ)) (f := g') (g := h')
    · intro u hu
      obtain rfl : u = 2 := frontier_Iic_subset _ hu
      norm_num [g',h']
      exact join₂
    · exact hg.comp (continuous_id.sub continuous_const)
    · exact hh.comp (continuous_id.sub continuous_const)
  have cont : Continuous F := by
    apply Continuous.piecewise (s := Iic (1 : ℝ))
    · intro u hu
      obtain rfl : u = 1 := frontier_Iic_subset _ hu
      simpa using join₁
    · exact hf
    · exact cont₂
  have hinj : InjOn F (Ico 0 3) := by
    have aux (x y : ℝ) (hx : x ∈ Ico (0 : ℝ) 3) (hy : y ∈ Ico (0 : ℝ) 3)
        (hxy : x ≤ y) (he : F x = F y) : x = y := by
      by_cases hy₁ : y ≤ 1
      · have hx₁ : x ≤ 1 := hxy.trans hy₁
        exact inj₁ ⟨hx.1,hx₁⟩ ⟨hy.1,hy₁⟩ (by simpa [F,triangleLoop,hx₁,hy₁] using he)
      by_cases hy₂ : y ≤ 2
      · have hyg : y-1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith,by linarith⟩
        by_cases hx₁ : x ≤ 1
        · have he' : f x = g (y-1) := by simpa [F,triangleLoop,hx₁,hy₁,hy₂] using he
          obtain ⟨_,hy'⟩ := meet₁ x ⟨hx.1,hx₁⟩ _ hyg he'
          linarith
        · have hxx : x-1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith,by linarith⟩
          have he' : g (x-1) = g (y-1) := by
            simpa [F,triangleLoop,hx₁,hy₁,hy₂,hxy.trans hy₂] using he
          linarith [inj₂ hxx hyg he']
      have hy₁' : ¬ y ≤ 1 := fun h => hy₂ (h.trans (by norm_num))
      have hyh : y-2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith,by linarith [hy.2]⟩
      by_cases hx₁ : x ≤ 1
      · have he' : f x = h (y-2) := by simpa [F,triangleLoop,hx₁,hy₁',hy₂] using he
        obtain ⟨hy',_⟩ := meet₃ _ hyh _ ⟨hx.1,hx₁⟩ he'.symm
        linarith [hy.2]
      by_cases hx₂ : x ≤ 2
      · have hxg : x-1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith,by linarith⟩
        have he' : g (x-1) = h (y-2) := by simpa [F,triangleLoop,hx₁,hx₂,hy₁',hy₂] using he
        obtain ⟨_,hy'⟩ := meet₂ _ hxg _ hyh he'
        linarith
      · have hxh : x-2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith,by linarith [hx.2]⟩
        have he' : h (x-2) = h (y-2) := by simpa [F,triangleLoop,hx₁,hx₂,hy₁',hy₂] using he
        linarith [inj₃ hxh hyh he']
    intro x hx y hy he
    rcases le_total x y with hxy | hyx
    · exact aux x y hx hy hxy he
    · exact (aux y x hy hx hyx he.symm).symm
  let γ := AddCircle.liftIco (3 : ℝ) 0 F
  have γval (x : AddCircle (3 : ℝ)) :
      γ x = F (AddCircle.equivIco (3 : ℝ) 0 x).val := rfl
  have γreal (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 3) : γ x = F x :=
    AddCircle.liftIco_zero_coe_apply hx
  refine ⟨γ,AddCircle.liftIco_zero_continuous closed cont.continuousOn,?_,?_⟩
  · intro x y hxy
    rw [γval,γval] at hxy
    apply (AddCircle.equivIco (3 : ℝ) 0).injective
    apply Subtype.ext
    exact hinj (by simpa using (AddCircle.equivIco (3 : ℝ) 0 x).2)
      (by simpa using (AddCircle.equivIco (3 : ℝ) 0 y).2) hxy
  · ext w
    constructor
    · rintro ⟨x,rfl⟩
      rw [γval]
      let u := (AddCircle.equivIco (3 : ℝ) 0 x).val
      have hu : u ∈ Ico (0 : ℝ) 3 := by
        simpa [u] using (AddCircle.equivIco (3 : ℝ) 0 x).2
      change F u ∈ f '' Icc 0 1 ∪ g '' Icc 0 1 ∪ h '' Icc 0 1
      by_cases h₁ : u ≤ 1
      · exact Or.inl (Or.inl ⟨u,⟨hu.1,h₁⟩,by simp [F,triangleLoop,h₁]⟩)
      by_cases h₂ : u ≤ 2
      · exact Or.inl (Or.inr ⟨u-1,⟨by linarith,by linarith⟩,by simp [F,triangleLoop,h₁,h₂]⟩)
      · exact Or.inr ⟨u-2,⟨by linarith,by linarith [hu.2]⟩,by simp [F,triangleLoop,h₁,h₂]⟩
    · rintro ((⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩) | ⟨u,hu,rfl⟩)
      · refine ⟨(u : AddCircle (3 : ℝ)), ?_⟩
        rw [γreal u ⟨hu.1,by linarith [hu.2]⟩]
        simp [F,triangleLoop,hu.2]
      · refine ⟨((u+1 : ℝ) : AddCircle (3 : ℝ)), ?_⟩
        rw [γreal (u+1) ⟨by linarith [hu.1],by linarith [hu.2]⟩]
        rcases hu.1.eq_or_lt with hz | hp
        · rw [← hz]
          norm_num [F,triangleLoop]
          exact join₁
        · have hn : ¬ u+1 ≤ 1 := by linarith
          have hl : u+1 ≤ 2 := by linarith [hu.2]
          simp [F,triangleLoop,hn,hl]
      · rcases hu.2.lt_or_eq with hl | he
        · refine ⟨((u+2 : ℝ) : AddCircle (3 : ℝ)), ?_⟩
          rw [γreal (u+2) ⟨by linarith [hu.1],by linarith⟩]
          rcases hu.1.eq_or_lt with hz | hp
          · rw [← hz]
            norm_num [F,triangleLoop]
            exact join₂
          · have hn : ¬ u+2 ≤ 1 := by linarith
            have hn' : ¬ u+2 ≤ 2 := by linarith
            simp [F,triangleLoop,hn,hn']
        · refine ⟨((0 : ℝ) : AddCircle (3 : ℝ)), ?_⟩
          rw [γreal 0 (by norm_num : (0 : ℝ) ∈ Ico 0 3),he]
          simpa [F,triangleLoop] using join₃.symm

#print axioms triangle_arcs_form_embedded_circle

end ThrackleGeometry
