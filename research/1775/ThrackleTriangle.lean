import TriangleLoop
import VertexRotation

open Set

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

private def subarc (f : ℝ → P30) (x y : ℝ) (t : ℝ) : P30 :=
  f (x + t * (y-x))

private theorem subarc_param {x y t : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1)
    (ht : t ∈ Icc 0 1) : x + t * (y-x) ∈ Icc 0 1 := by
  have h := (convex_Icc (0 : ℝ) 1) hx hy (sub_nonneg.mpr ht.2) ht.1
    (show 1 - t + t = 1 by ring)
  convert h using 1
  simp only [smul_eq_mul]
  ring

private theorem subarc_inj {f : ℝ → P30} {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1)
    (hne : x ≠ y) (hf : InjOn f (Icc 0 1)) :
    InjOn (subarc f x y) (Icc 0 1) := by
  intro s hs t ht heq
  have hh := hf (subarc_param hx hy hs) (subarc_param hx hy ht) heq
  have he : (s-t)*(y-x) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hne.symm))

private theorem affine_param_eq {x y s t : ℝ} (hne : x ≠ y)
    (he : x + s * (y-x) = x + t * (y-x)) : s = t := by
  have hh : (s-t)*(y-x) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hne.symm))

theorem thrackle_triangle_embeds_circle (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ)
    {u : Fin n} {i j r : Fin m} (hi : incident a b u i) (hj : incident a b u j)
    (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r)
    (hri : independent a b r i) (hrj : independent a b r j) :
    ∃ (x y : ℝ) (γ : AddCircle (3 : ℝ) → P30),
      (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1) ∧ c i x = p u ∧ c j y = p u ∧
      Continuous γ ∧ Function.Injective γ ∧
      range γ =
        subarc (c i) x (meeting h r i).2 '' Icc 0 1 ∪
        subarc (c r) (meeting h r i).1 (meeting h r j).1 '' Icc 0 1 ∪
        subarc (c j) (meeting h r j).2 y '' Icc 0 1 := by
  obtain ⟨x,hx,hxv⟩ : ∃ x : ℝ, (x = 0 ∨ x = 1) ∧ c i x = p u := by
    rcases hi with he | he
    · exact ⟨0,Or.inl rfl,(h.2.2.2.1 i).1.trans (congrArg p he)⟩
    · exact ⟨1,Or.inr rfl,(h.2.2.2.1 i).2.1.trans (congrArg p he)⟩
  obtain ⟨y,hy,hyv⟩ : ∃ y : ℝ, (y = 0 ∨ y = 1) ∧ c j y = p u := by
    rcases hj with he | he
    · exact ⟨0,Or.inl rfl,(h.2.2.2.1 j).1.trans (congrArg p he)⟩
    · exact ⟨1,Or.inr rfl,(h.2.2.2.1 j).2.1.trans (congrArg p he)⟩
  let ri := meeting h r i
  let rj := meeting h r j
  obtain ⟨hri₁,hri₂⟩ := meeting_interior h hir.symm hri
  obtain ⟨hrj₁,hrj₂⟩ := meeting_interior h hjr.symm hrj
  have hxi : x ∈ Icc 0 1 := by rcases hx with rfl | rfl <;> norm_num
  have hyj : y ∈ Icc 0 1 := by rcases hy with rfl | rfl <;> norm_num
  have hxne : x ≠ ri.2 := by
    rcases hx with rfl | rfl
    · exact hri₂.1.ne
    · exact hri₂.2.ne.symm
  have hyne : rj.2 ≠ y := by
    rcases hy with rfl | rfl
    · exact hrj₂.1.ne.symm
    · exact hrj₂.2.ne
  have hne : ri.1 ≠ rj.1 := meeting_parameters_ne h hgp hir.symm hjr.symm hij hri hrj
  have hi' := Ioo_subset_Icc_self hri₂
  have hj' := Ioo_subset_Icc_self hrj₂
  have hr₁ := Ioo_subset_Icc_self hri₁
  have hr₂ := Ioo_subset_Icc_self hrj₁
  have cont (e : Fin m) (v w : ℝ) : Continuous (subarc (c e) v w) :=
    (h.2.2.2.1 e).2.2.1.continuous.comp (continuous_const.add (continuous_id.mul continuous_const))
  have meet1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      subarc (c i) x ri.2 s = subarc (c r) ri.1 rj.1 t → s = 1 ∧ t = 0 := by
    intro s hs t ht he
    have H := meeting_unique h hir.symm (ri.1 + t * (rj.1 - ri.1), x + s * (ri.2 - x))
      (subarc_param hr₁ hr₂ ht) (subarc_param hxi hi' hs) he.symm
    exact ⟨affine_param_eq hxne (by simpa using congrArg Prod.snd H),
      affine_param_eq hne (t := 0) (by rw [zero_mul,add_zero]; exact congrArg Prod.fst H)⟩
  have meet2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      subarc (c r) ri.1 rj.1 s = subarc (c j) rj.2 y t → s = 1 ∧ t = 0 := by
    intro s hs t ht he
    have H := meeting_unique h hjr.symm (ri.1 + s * (rj.1 - ri.1), rj.2 + t * (y-rj.2))
      (subarc_param hr₁ hr₂ hs) (subarc_param hj' hyj ht) he
    exact ⟨affine_param_eq hne (by simpa using congrArg Prod.fst H),
      affine_param_eq hyne (t := 0) (by rw [zero_mul,add_zero]; exact congrArg Prod.snd H)⟩
  have meet3 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      subarc (c j) rj.2 y s = subarc (c i) x ri.2 t → s = 1 ∧ t = 0 := by
    intro s hs t ht he
    have Hv := meeting_unique h hij (x,y) hxi hyj (hxv.trans hyv.symm)
    have H := meeting_unique h hij (x + t * (ri.2-x), rj.2 + s * (y-rj.2))
      (subarc_param hxi hi' ht) (subarc_param hj' hyj hs) he.symm
    have Hp := H.trans Hv.symm
    exact ⟨affine_param_eq hyne (by simpa using congrArg Prod.snd Hp),
      affine_param_eq hxne (by simpa using congrArg Prod.fst Hp)⟩
  obtain ⟨γ,hcont,hγ,him⟩ := triangle_arcs_form_embedded_circle
    (subarc (c i) x ri.2) (subarc (c r) ri.1 rj.1) (subarc (c j) rj.2 y)
    (cont i _ _) (cont r _ _) (cont j _ _)
    (by simpa [subarc] using (meeting_spec h hir.symm).2.2.symm)
    (by simpa [subarc] using (meeting_spec h hjr.symm).2.2)
    (by simpa [subarc] using hyv.trans hxv.symm)
    (subarc_inj hxi hi' hxne (h.2.2.2.1 i).2.2.2.1)
    (subarc_inj hr₁ hr₂ hne (h.2.2.2.1 r).2.2.2.1)
    (subarc_inj hj' hyj hyne (h.2.2.2.1 j).2.2.2.1) meet1 meet2 meet3

  exact ⟨x,y,γ,hx,hy,hxv,hyv,hcont,hγ,him⟩

#print axioms thrackle_triangle_embeds_circle

end ThrackleGeometry
