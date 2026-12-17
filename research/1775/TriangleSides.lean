import ThrackleTriangle
import TriangleSeparation

open Set

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

/-- If two edges meet at an interior point of either edge, their graph endpoints
are disjoint. -/
theorem independent_of_interior_meeting (h : drawing30 p a b c)
    {i j : Fin m} (hij : i ≠ j) {s t : ℝ}
    (hs : s ∈ Ioo 0 1) (ht : t ∈ Icc 0 1) (he : c i s = c j t) :
    independent a b i j := by
  have core (x y : ℝ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
      (hxy : c i x = c j y) : False := by
    have hI (z : ℝ) (hz : z = 0 ∨ z = 1) : z ∈ Icc 0 1 := by
      rcases hz with rfl | rfl <;> norm_num
    have hsz := meeting_unique h hij (s,t) (Ioo_subset_Icc_self hs) ht he
    have hxy' := meeting_unique h hij (x,y) (hI x hx) (hI y hy) hxy
    have hsn := congrArg Prod.fst (hsz.trans hxy'.symm)
    change s = x at hsn
    rcases hx with rfl | rfl
    · exact hs.1.ne hsn.symm
    · exact hs.2.ne hsn
  have si₀ := (h.2.2.2.1 i).1
  have si₁ := (h.2.2.2.1 i).2.1
  have sj₀ := (h.2.2.2.1 j).1
  have sj₁ := (h.2.2.2.1 j).2.1
  exact ⟨fun eq => core 0 0 (.inl rfl) (.inl rfl) (si₀.trans ((congrArg p eq).trans sj₀.symm)),
    fun eq => core 0 1 (.inl rfl) (.inr rfl) (si₀.trans ((congrArg p eq).trans sj₁.symm)),
    fun eq => core 1 0 (.inr rfl) (.inl rfl) (si₁.trans ((congrArg p eq).trans sj₀.symm)),
    fun eq => core 1 1 (.inr rfl) (.inr rfl) (si₁.trans ((congrArg p eq).trans sj₁.symm))⟩

theorem affine_subarc_image (f : ℝ → P30) (x y : ℝ) :
    (fun t => f (x + t*(y-x))) '' Icc (0 : ℝ) 1 = f '' uIcc x y := by
  have param : (fun t : ℝ => x + t * (y-x)) '' Icc (0 : ℝ) 1 = uIcc x y := by
    simpa only [smul_eq_mul, segment_eq_uIcc] using (segment_eq_image' ℝ x y).symm
  rw [← param, image_image]

theorem thrackle_triangle_isSeparating (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ)
    {u : Fin n} {i j r : Fin m} (hi : incident a b u i) (hj : incident a b u j)
    (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r)
    (hri : independent a b r i) (hrj : independent a b r j) :
    ∃ (x y : ℝ),
      (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1) ∧ c i x = p u ∧ c j y = p u ∧
      Schoenflies.IsSeparating (euclideanHomeomorph ''
        (c i '' uIcc x (meeting h r i).2 ∪
          c r '' uIcc (meeting h r i).1 (meeting h r j).1 ∪
          c j '' uIcc (meeting h r j).2 y)) := by
  obtain ⟨x,y,γ,hx,hy,hxi,hyj,hγ,hγinj,hγrange⟩ :=
    thrackle_triangle_embeds_circle h hgp hi hj hij hir hjr hri hrj
  obtain ⟨C,hC,hCe⟩ := embedded_circle_separates hγ hγinj
  refine ⟨x,y,hx,hy,hxi,hyj,?_⟩
  rw [hCe] at hC
  change Schoenflies.IsSeparating (euclideanHomeomorph '' range γ) at hC
  rw [hγrange] at hC
  change Schoenflies.IsSeparating (euclideanHomeomorph ''
    ((fun t => c i (x+t*((meeting h r i).2-x))) '' Icc (0 : ℝ) 1 ∪
      (fun t => c r ((meeting h r i).1+t*((meeting h r j).1-(meeting h r i).1))) '' Icc (0 : ℝ) 1 ∪
      (fun t => c j ((meeting h r j).2+t*(y-(meeting h r j).2))) '' Icc (0 : ℝ) 1)) at hC
  simpa only [affine_subarc_image] using hC

#print axioms independent_of_interior_meeting
#print axioms thrackle_triangle_isSeparating

end ThrackleGeometry
