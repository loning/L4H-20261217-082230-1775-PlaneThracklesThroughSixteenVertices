import TriangleSides
import CrossingSide
import TriangleColourParity

open Set Schoenflies

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

theorem side_parity_of_drawing (h : drawing30 p a b c) (hgp : noTripleOn c Finset.univ)
    {ι : Type*} [Fintype ι] (side : ι → Fin m) (lo hi : ι → ℝ)
    (sideInj : Function.Injective side)
    (sideBounds : ∀ i, lo i ∈ Icc 0 1 ∧ hi i ∈ Icc 0 1)
    (e : Fin m) (he : ∀ i, e ≠ side i)
    (C : Set Schoenflies.Plane)
    (hCe : C = euclideanHomeomorph '' ⋃ i, c (side i) '' Icc (lo i) (hi i))
    (hC : IsSeparating C)
    (endClear : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, c e t ≠ c (side i) (lo i) ∧
      c e t ≠ c (side i) (hi i))
    (p₁ p₂ : ℝ) (hp₁ : p₁ ∈ Icc 0 1) (hp₂ : p₂ ∈ Icc 0 1) (hp : p₁ ≤ p₂)
    (off₁ : euclideanHomeomorph (c e p₁) ∉ C) (off₂ : euclideanHomeomorph (c e p₂) ∉ C) :
    by
      classical
      exact (euclideanHomeomorph (c e p₁) ∈ inside C ↔ euclideanHomeomorph (c e p₂) ∈ inside C) ↔
        (Finset.univ.filter fun i => independent a b e (side i) ∧
          (meeting h e (side i)).1 ∈ Ioo p₁ p₂ ∧
          (meeting h e (side i)).2 ∈ Ioo (lo i) (hi i)).card % 2 = 0 := by
  classical
  let crossing (i : ι) := meeting h e (side i)
  let S := Finset.univ.filter fun i =>
    independent a b e (side i) ∧ (crossing i).1 ∈ Ioo p₁ p₂ ∧
      (crossing i).2 ∈ Ioo (lo i) (hi i)
  let parameters := S.image fun i => (crossing i).1
  let f : ℝ → Schoenflies.Plane := fun t => euclideanHomeomorph (c e t)
  have sideI (i : ι) : Icc (lo i) (hi i) ⊆ Icc (0 : ℝ) 1 := fun _ hx =>
    ⟨(sideBounds i).1.1.trans hx.1,hx.2.trans (sideBounds i).2.2⟩
  have cf (i : Fin m) : ContDiff ℝ 1 (c i) := (h.2.2.2.1 i).2.2.1.of_le (by simp)
  have fcont : Continuous f := euclideanHomeomorph.continuous.comp (cf e).continuous
  have count : parameters.card = S.card := by
    apply Finset.card_image_of_injOn
    intro i hi' j hj' heq
    by_contra hin
    have iind := (Finset.mem_filter.mp hi').2.1
    have jind := (Finset.mem_filter.mp hj').2.1
    exact meeting_parameters_ne h hgp (he i) (he j)
      (fun eq => hin (sideInj eq)) iind jind heq
  change _ ↔ S.card % 2 = 0
  rw [← count]
  apply colour_parity_of_finite_switches hC f fcont p₁ p₂ hp parameters
  · intro t ht
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp ht
    exact (Finset.mem_filter.mp hi').2.2.1
  · intro t ht
    constructor
    · intro hcurve
      have ht₁ : p₁ < t := ht.1.lt_of_ne (fun eq => off₁ (eq.symm ▸ hcurve))
      have ht₂ : t < p₂ := ht.2.lt_of_ne (fun eq => off₂ (eq ▸ hcurve))
      have htI : t ∈ Ioo 0 1 := ⟨hp₁.1.trans_lt ht₁,ht₂.trans_le hp₂.2⟩
      change euclideanHomeomorph (c e t) ∈ C at hcurve
      rw [hCe, euclideanHomeomorph.injective.mem_set_image] at hcurve
      obtain ⟨i,v,hv,heq⟩ := mem_iUnion.mp hcurve
      have hvi := sideI i hv
      have ind := independent_of_interior_meeting h (he i) htI hvi heq.symm
      have him := meeting_unique h (he i) (t,v) (Ioo_subset_Icc_self htI) hvi heq.symm
      have hi' : v ∈ Ioo (lo i) (hi i) := ⟨hv.1.lt_of_ne
        (fun eq => (endClear i t htI).1 (eq ▸ heq.symm)),
        hv.2.lt_of_ne (fun eq => (endClear i t htI).2 (eq ▸ heq.symm))⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,ind,congrArg Prod.fst him ▸ ⟨ht₁,ht₂⟩,
          congrArg Prod.snd him ▸ hi'⟩, (congrArg Prod.fst him).symm⟩
    · intro him
      obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp him
      have hmeet := (meeting_spec h (he i)).2.2
      change euclideanHomeomorph (c e (crossing i).1) ∈ C
      rw [hCe, euclideanHomeomorph.injective.mem_set_image]
      exact mem_iUnion.mpr ⟨i,(crossing i).2,Ioo_subset_Icc_self (Finset.mem_filter.mp hi').2.2.2,
        hmeet.symm⟩
  · intro z hz
    obtain ⟨i,hsi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨_,hfind,_,hside⟩ := Finset.mem_filter.mp hsi
    let K : Set P30 := ⋃ j : {j : ι // j ≠ i}, c (side j.1) '' Icc (lo j.1) (hi j.1)
    have hK : IsClosed K := isClosed_iUnion_of_finite
      (fun _ => (isCompact_Icc.image (cf _).continuous).isClosed)
    have hjoin : c (side i) (crossing i).2 = c e (crossing i).1 :=
      (meeting_spec h (he i)).2.2.symm
    obtain ⟨heI,hiI⟩ := meeting_interior h (he i) hfind
    have notK : c (side i) (crossing i).2 ∉ K := by
      intro hmem
      obtain ⟨j,u,hu,hju⟩ := mem_iUnion.mp hmem
      have huI := sideI j.1 hu
      have hind := independent_of_interior_meeting h (he j.1) heI huI (hjoin.symm.trans hju.symm)
      have hu' := meeting_unique h (he j.1) ((crossing i).1,u) (Ioo_subset_Icc_self heI) huI
        (hjoin.symm.trans hju.symm)
      have hun := meeting_parameters_ne h hgp (he i) (he j.1)
        (fun eq => j.2 (sideInj eq).symm) hfind hind
      have hparam := congrArg Prod.fst hu'
      exact hun hparam
    have hC' : C = euclideanHomeomorph '' (c (side i) '' Icc (lo i) (hi i) ∪ K) := by
      rw [hCe]
      congr 1
      ext w
      constructor
      · intro hw
        obtain ⟨j,hj⟩ := mem_iUnion.mp hw
        by_cases eq : j = i
        · exact Or.inl (eq ▸ hj)
        · exact Or.inr (mem_iUnion.mpr ⟨⟨j,eq⟩,hj⟩)
      · rintro (hwi | hwK)
        · exact mem_iUnion.mpr ⟨i,hwi⟩
        · obtain ⟨j,hj⟩ := mem_iUnion.mp hwK
          exact mem_iUnion.mpr ⟨j.1,hj⟩
    have dv := (h.2.2.2.1 e).2.2.2.2.1 _ (Ioo_subset_Icc_self heI)
    have htr := (h.2.2.2.2 (side i) e (he i).symm).2 _
      (Ioo_subset_Icc_self hiI) _ (Ioo_subset_Icc_self heI) hjoin
    obtain ⟨δ,hd,h⟩ := transverse_crossing_of_side_switches_regions
      (c (side i)) (c e) (crossing i).2 (crossing i).1 (cf _) (cf _) dv htr hjoin
      (Icc (lo i) (hi i)) isCompact_Icc
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hside) Ioo_subset_Icc_self)
      ((h.2.2.2.1 (side i)).2.2.2.1.mono (sideI i)) K hK notK C hC hC'
    refine ⟨δ,hd,fun x hx y hy => ?_⟩
    rcases h with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact Or.inl ⟨hl (mem_image_of_mem _ hx),hr (mem_image_of_mem _ hy)⟩
    · exact Or.inr ⟨hl (mem_image_of_mem _ hx),hr (mem_image_of_mem _ hy)⟩

#print axioms side_parity_of_drawing

end ThrackleGeometry
