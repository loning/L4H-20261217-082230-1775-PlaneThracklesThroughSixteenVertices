import DeterminantCCW

open Set SmoothCrossings

namespace ThrackleGeometry

theorem crossingDet_swap_values (u v : Plane) : crossingDet u v = -crossingDet v u := by
  unfold crossingDet
  ring

theorem crossingDet_linear_coordinates (u v x : Plane) :
    crossingDet u (x.1 • u + x.2 • v) = x.2 * crossingDet u v ∧
      crossingDet (x.1 • u + x.2 • v) v = x.1 * crossingDet u v := by
  constructor <;> simp [crossingDet] <;> ring

theorem ccwSeparation_lt_iff_coordinate_sector (u v w x : Plane)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hxy : x.1 • u + x.2 • v = w) (huv : crossingDet u v ≠ 0)
    (huw : crossingDet u w ≠ 0) :
    ccwSeparation (planeToComplex u).arg (planeToComplex w).arg <
      ccwSeparation (planeToComplex u).arg (planeToComplex v).arg ↔
      (if 0 < crossingDet u v then 0 < x.1 ∧ 0 < x.2 else x.1 < 0 ∨ x.2 < 0) := by
  let a := (planeToComplex u).arg
  let b := (planeToComplex v).arg
  let c := (planeToComplex w).arg
  let B := ccwSeparation a b
  let C := ccwSeparation a c
  have hB : B ∈ Ico 0 (2*Real.pi) := ccwSeparation_mem_Ico (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _)
  have hC : C ∈ Ico 0 (2*Real.pi) := ccwSeparation_mem_Ico (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _)
  have hdet₁ : crossingDet u w = x.2 * crossingDet u v :=
    hxy ▸ (crossingDet_linear_coordinates u v x).1
  have hdet₂ : crossingDet w v = x.1 * crossingDet u v :=
    hxy ▸ (crossingDet_linear_coordinates u v x).2
  have hBp : 0 < crossingDet u v ↔ B ∈ Ioo 0 Real.pi := crossingDet_positive_iff_ccw hu hv
  have hCp : 0 < crossingDet u w ↔ C ∈ Ioo 0 Real.pi := crossingDet_positive_iff_ccw hu hw
  have hsine : Real.sin (B-C) = Real.sin (b-c) := by
    have he : ((B-C : ℝ) : Real.Angle) = (b : Real.Angle) - c := by
      rw [Real.Angle.coe_sub, ccwSeparation_coe, ccwSeparation_coe]
      abel
    have hh := congrArg Real.Angle.sin he
    rw [← Real.Angle.coe_sub] at hh
    simpa only [Real.Angle.sin_coe] using hh
  have hdif : crossingDet w v =
      ‖planeToComplex w‖ * ‖planeToComplex v‖ * Real.sin (B-C) := by
    rw [hsine]
    exact crossingDet_as_sin w v
  have hn {v : Plane} (hv : v ≠ 0) : 0 < ‖planeToComplex v‖ := by
    apply norm_pos_iff.mpr
    intro he
    exact hv (Prod.ext (congrArg Complex.re he) (congrArg Complex.im he))
  have factor : 0 < ‖planeToComplex w‖ * ‖planeToComplex v‖ := mul_pos (hn hw) (hn hv)
  have hdiffsign (hlo : -Real.pi < B-C) (hhi : B-C < Real.pi) :
      0 < crossingDet w v ↔ C < B := by
    rw [hdif,mul_pos_iff_of_pos_left factor]
    constructor
    · intro hp
      by_contra! hn
      rcases (sub_nonpos.mpr hn).lt_or_eq with hh | hh
      · exact (Real.sin_neg_of_neg_of_neg_pi_lt hh hlo).not_gt hp
      · rw [hh,Real.sin_zero] at hp
        exact lt_irrefl 0 hp
    · intro h
      exact Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) hhi
  have hnonzero (z : Plane) (hd : crossingDet u z ≠ 0) :
      0 < ccwSeparation a (planeToComplex z).arg ∧
      ccwSeparation a (planeToComplex z).arg ≠ Real.pi := by
    let d := ccwSeparation a (planeToComplex z).arg
    have hr : d ∈ Ico 0 (2*Real.pi) :=
      ccwSeparation_mem_Ico (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _)
    have hd' : crossingDet u z = ‖planeToComplex u‖ * ‖planeToComplex z‖ * Real.sin d := by
      rw [crossingDet_as_sin]
      change ‖planeToComplex u‖ * ‖planeToComplex z‖ * Real.sin ((planeToComplex z).arg - a) = _
      have hsin : Real.sin d = Real.sin ((planeToComplex z).arg - a) := by
        unfold d ccwSeparation
        split
        · exact Real.sin_add_two_pi _
        · rfl
      rw [hsin]
    exact ⟨hr.1.lt_of_ne (fun he => hd (by rw [hd', ← he, Real.sin_zero,mul_zero])),
      fun he => hd (by change d = Real.pi at he; rw [hd',he,Real.sin_pi,mul_zero])⟩
  have hB0 := hnonzero v huv
  have hC0 := hnonzero w huw
  change (C < B) ↔ _
  by_cases hpos : 0 < crossingDet u v
  · rw [ite_eq_left hpos]
    have hBlt := (hBp.mp hpos).2
    by_cases hCpos : 0 < crossingDet u w
    · have hClt := (hCp.mp hCpos).2
      have h₂ := (mul_pos_iff_of_pos_right hpos).mp (hdet₁ ▸ hCpos)
      have hsign := hdiffsign (by linarith [hB0.1,hClt]) (by linarith [hC0.1,hBlt])
      rw [hdet₂,mul_pos_iff_of_pos_right hpos] at hsign
      exact ⟨fun h => ⟨hsign.mpr h,h₂⟩,fun h => hsign.mp h.1⟩
    · have hCgt : Real.pi < C := by
        by_contra! he
        exact hCpos (hCp.mpr ⟨hC0.1,he.lt_of_ne hC0.2⟩)
      refine ⟨fun h => (hBlt.not_ge (hCgt.le.trans h.le)).elim,?_⟩
      rintro ⟨_,hx⟩
      exact (hCpos (hdet₁.symm ▸ mul_pos hx hpos)).elim
  · rw [ite_eq_right hpos]
    have hneg : crossingDet u v < 0 := lt_of_le_of_ne (le_of_not_gt hpos) huv
    have hBgt : Real.pi < B := by
      by_contra! he
      exact hpos (hBp.mpr ⟨hB0.1,he.lt_of_ne hB0.2⟩)
    by_cases hCpos : 0 < crossingDet u w
    · have hClt := (hCp.mp hCpos).2
      have h₂ : x.2 < 0 := ((mul_pos_iff.mp (hdet₁ ▸ hCpos)).resolve_left
        (fun h => hneg.not_gt h.2)).1
      exact ⟨fun _ => Or.inr h₂,fun _ => hClt.trans hBgt⟩
    · have hCgt : Real.pi < C := by
        by_contra! he
        exact hCpos (hCp.mpr ⟨hC0.1,he.lt_of_ne hC0.2⟩)
      have h₂ : ¬ x.2 < 0 := fun hx => hCpos (hdet₁.symm ▸ mul_pos_of_neg_of_neg hx hneg)
      have hsign := hdiffsign (by linarith [hBgt,hC.2]) (by linarith [hB.2,hCgt])
      rw [hdet₂,mul_pos_iff] at hsign
      exact ⟨fun h => Or.inl ((hsign.mpr h).resolve_left (fun h => hneg.not_gt h.2)).1,
        fun h => hsign.mp (Or.inr ⟨h.resolve_right h₂,hneg⟩)⟩

#print axioms ccwSeparation_lt_iff_coordinate_sector

end ThrackleGeometry
