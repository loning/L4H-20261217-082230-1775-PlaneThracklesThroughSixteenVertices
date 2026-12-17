import ChartCutWalk

open Set SmoothCrossings Thrackle

namespace ThrackleGeometry

private theorem loop_middle_mem_iff {f : ℝ → Schoenflies.Plane} (hf : Schoenflies.IsLoop f)
    {a b x : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1)
    (hx : x ∈ Ico (0 : ℝ) 1) (hab : a < b) :
    f x ∈ (f '' Icc a b) \ {f a,f b} ↔ a < x ∧ x < b := by
  constructor
  · rintro ⟨⟨z,hz,hzx⟩,hn⟩
    have hz' : z ∈ Ico (0 : ℝ) 1 := ⟨ha.1.trans hz.1,hz.2.trans_lt hb.2⟩
    have he := hf.injOn hz' hx hzx
    subst z
    refine ⟨lt_of_le_of_ne hz.1 ?_,lt_of_le_of_ne hz.2 ?_⟩
    · rintro rfl
      exact hn (mem_insert _ _)
    · rintro rfl
      exact hn (mem_insert_of_mem _ rfl)
  · rintro ⟨hax,hxb⟩
    refine ⟨mem_image_of_mem _ ⟨hax.le,hxb.le⟩,?_⟩
    intro h
    rcases mem_insert_iff.mp h with he | he
    · exact hax.ne (hf.injOn hx ha he).symm
    · exact hxb.ne (hf.injOn hx hb he)

private theorem loop_outside_mem_iff {f : ℝ → Schoenflies.Plane} (hf : Schoenflies.IsLoop f)
    {a b x : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1)
    (hx : x ∈ Ico (0 : ℝ) 1) (hab : a < b) :
    f x ∈ (f '' Icc 0 a ∪ f '' Icc b 1) \ {f b,f a} ↔ x < a ∨ b < x := by
  have hpre (z : ℝ) (hz : z ∈ Icc 0 a) (he : f z = f x) : z = x :=
    hf.injOn ⟨hz.1,hz.2.trans_lt ha.2⟩ hx he
  have hnot (hn : f x ∉ ({f b,f a} : Set Schoenflies.Plane)) : x ≠ b ∧ x ≠ a := by
    refine ⟨?_,?_⟩
    · rintro rfl
      exact hn (mem_insert _ _)
    · rintro rfl
      exact hn (mem_insert_of_mem _ rfl)
  constructor
  · rintro ⟨⟨z,hz,he⟩ | ⟨z,hz,he⟩,hn⟩
    · have hh := hpre z hz he
      exact Or.inl (lt_of_le_of_ne (hh ▸ hz.2) (hnot hn).2)
    · rcases hz.2.lt_or_eq with hlt | rfl
      · have he' := hf.injOn ⟨hb.1.trans hz.1,hlt⟩ hx he
        exact Or.inr (lt_of_le_of_ne (he' ▸ hz.1) (Ne.symm (hnot hn).1))
      · rw [← hf.closes] at he
        have hx0 := hf.injOn ⟨le_rfl,zero_lt_one⟩ hx he
        exact Or.inl (lt_of_le_of_ne (hx0 ▸ ha.1) (hnot hn).2)
  · intro h
    refine ⟨?_,?_⟩
    · exact h.elim (fun hlt => Or.inl (mem_image_of_mem _ ⟨hx.1,hlt.le⟩))
        (fun hlt => Or.inr (mem_image_of_mem _ ⟨hlt.le,hx.2.le⟩))
    · intro he
      have hh : x = b ∨ x = a :=
        (mem_insert_iff.mp he).imp (hf.injOn hx hb) (hf.injOn hx ha)
      rcases h with hl | hl <;> rcases hh with rfl | rfl <;> linarith

/-- The strict cyclic interval of a parametrized boundary agrees with
the open arc in the forward direction. -/
theorem loop_forward_arc {f : ℝ → Schoenflies.Plane} (hf : Schoenflies.IsLoop f)
    {a b : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1) (hab : a ≠ b) :
    ∃ A B : Set Schoenflies.Plane,
      Schoenflies.IsCutPair (f '' Icc 0 1) (f a) (f b) A B ∧
      ∀ x ∈ Ico (0 : ℝ) 1,
        f x ∈ A \ {f a, f b} ↔
          (if a < b then a < x ∧ x < b else a < x ∨ x < b) := by
  have ha' := Ico_subset_Icc_self ha
  have hb' := Ico_subset_Icc_self hb
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · refine ⟨f '' Icc a b,f '' Icc 0 a ∪ f '' Icc b 1,⟨?_,?_,?_,?_⟩,?_⟩
    · exact hf.middle_IsArcBetween ha' hb' hb.2.ne hlt
    · exact (hf.outside_IsArcBetween ha' hb' ha.2.ne hb.2.ne hlt).reverse
    · exact Schoenflies.IsLoop.pieces_cover ha' hb'
    · exact hf.pieces_meet_at_ends ha' hb' ha.2.ne hb.2.ne hlt
    · intro x hx
      rw [ite_eq_left hlt]
      exact loop_middle_mem_iff hf ha hb hx hlt
  · refine ⟨f '' Icc 0 b ∪ f '' Icc a 1,f '' Icc b a,⟨?_,?_,?_,?_⟩,?_⟩
    · exact hf.outside_IsArcBetween hb' ha' hb.2.ne ha.2.ne hlt
    · exact (hf.middle_IsArcBetween hb' ha' ha.2.ne hlt).reverse
    · rw [union_comm]
      exact Schoenflies.IsLoop.pieces_cover hb' ha'
    · rw [inter_comm, pair_comm]
      exact hf.pieces_meet_at_ends hb' ha' hb.2.ne ha.2.ne hlt
    · intro x hx
      rw [ite_eq_right hlt.not_gt, or_comm]
      exact loop_outside_mem_iff hf hb ha hx hlt

#print axioms loop_forward_arc

end ThrackleGeometry
