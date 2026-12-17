import CutWalkExits

open Set SmoothCrossings

namespace ThrackleGeometry

private theorem cutBoundaryWalk_cases {w δ s d : ℝ} (hw : 0 < w) (hδ : 0 < δ)
    (hs : s ∈ Ioo (-w) (1+w)) (hd : d ∈ Ico 0 (2*(1+2*w)+4*δ)) :
    let A := 1+w-s
    let B := A + 2*δ
    let C := B + (1+w - -w)
    let D := C + 2*δ
    (d ∈ Ico 0 A ∧ cutBoundaryWalk w δ s d = (s+d,δ)) ∨
    (d ∈ Ico A B ∧ cutBoundaryWalk w δ s d = (1+w, δ-(d-A))) ∨
    (d ∈ Ico B C ∧ cutBoundaryWalk w δ s d = (1+w-(d-B),-δ)) ∨
    (d ∈ Ico C D ∧ cutBoundaryWalk w δ s d = (-w,-δ+(d-C))) ∨
    (d ∈ Ico D (2*(1+2*w)+4*δ) ∧ cutBoundaryWalk w δ s d = (-w+(d-D),δ)) := by
  dsimp only
  by_cases h₁ : d < 1+w-s
  · exact Or.inl ⟨⟨hd.1,h₁⟩,cutBoundaryWalk_upper_right hw hδ hs ⟨hd.1,h₁.le⟩⟩
  by_cases h₂ : d < 1+w-s+2*δ
  · have hd' : d ∈ Ico (1+w-s) (1+w-s+2*δ) := ⟨le_of_not_gt h₁,h₂⟩
    exact Or.inr (Or.inl ⟨hd',cutBoundaryWalk_right hw hδ hs ⟨hd'.1,hd'.2.le⟩⟩)
  by_cases h₃ : d < 1+w-s+2*δ+(1+w - -w)
  · have hd' : d ∈ Ico (1+w-s+2*δ) (1+w-s+2*δ+(1+w - -w)) := ⟨le_of_not_gt h₂,h₃⟩
    exact Or.inr (Or.inr (Or.inl ⟨hd',cutBoundaryWalk_bottom hδ hs ⟨hd'.1,hd'.2.le⟩⟩))
  by_cases h₄ : d < 1+w-s+2*δ+(1+w - -w)+2*δ
  · have hd' : d ∈ Ico (1+w-s+2*δ+(1+w - -w)) (1+w-s+2*δ+(1+w - -w)+2*δ) := ⟨le_of_not_gt h₃,h₄⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hd',cutBoundaryWalk_left hw hδ hs ⟨hd'.1,hd'.2.le⟩⟩)))
  · have hd' : d ∈ Ico (1+w-s+2*δ+(1+w - -w)+2*δ) (2*(1+2*w)+4*δ) := ⟨le_of_not_gt h₄,hd.2⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hd',cutBoundaryWalk_upper_left hw hδ hs ⟨hd'.1,hd'.2.le⟩⟩)))

theorem cutBoundaryWalk_injOn {w δ s : ℝ} (hw : 0 < w) (hδ : 0 < δ)
    (hs : s ∈ Ioo (-w) (1+w)) :
    InjOn (cutBoundaryWalk w δ s) (Ico 0 (2*(1+2*w)+4*δ)) := by
  intro x hx y hy he
  rcases cutBoundaryWalk_cases hw hδ hs hx with ⟨hx,ex⟩ | ⟨hx,ex⟩ | ⟨hx,ex⟩ | ⟨hx,ex⟩ | ⟨hx,ex⟩ <;>
    rcases cutBoundaryWalk_cases hw hδ hs hy with ⟨hy,ey⟩ | ⟨hy,ey⟩ | ⟨hy,ey⟩ | ⟨hy,ey⟩ | ⟨hy,ey⟩ <;>
    rw [ex,ey] at he <;>
    have h₁ := congrArg Prod.fst he <;>
    have h₂ := congrArg Prod.snd he <;>
    dsimp only at h₁ h₂ <;>
    linarith [hx.1,hx.2,hy.1,hy.2,hs.1,hs.2]

theorem cutBoundaryWalk_frontier {w δ s : ℝ} (hw : 0 < w) (hδ : 0 < δ)
    (hs : s ∈ Ioo (-w) (1+w)) :
    MapsTo (cutBoundaryWalk w δ s) (Icc 0 (2*(1+2*w)+4*δ))
      (frontier (cutRectangleWithCaps w δ)) := by
  intro d hd
  rw [cutRectangle_frontier]
  have hd' := hd.2.lt_or_eq
  rcases hd' with hd' | hd'
  · rcases cutBoundaryWalk_cases hw hδ hs ⟨hd.1,hd'⟩ with
      ⟨h,he⟩ | ⟨h,he⟩ | ⟨h,he⟩ | ⟨h,he⟩ | ⟨h,he⟩ <;>
      rw [he] <;>
      refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩ <;>
      try (dsimp; linarith [h.1,h.2,hs.1,hs.2])
    · exact fun h => lt_irrefl δ h.2.2
    · exact fun h => lt_irrefl (1+w) h.1.2
    · exact fun h => lt_irrefl (-δ) h.2.1
    · exact fun h => lt_irrefl (-w) h.1.1
    · exact fun h => lt_irrefl δ h.2.2
  · subst d
    rw [cutBoundaryWalk_upper_left hw hδ hs ⟨by linarith [hs.1],le_rfl⟩]
    refine ⟨⟨⟨?_,?_⟩,⟨by dsimp; linarith,le_rfl⟩⟩,fun h => lt_irrefl δ h.2.2⟩ <;>
      dsimp <;> linarith [hs.1,hs.2]

#print axioms cutBoundaryWalk_injOn
#print axioms cutBoundaryWalk_frontier

end ThrackleGeometry
