import ThrackleTriangle

open Set

namespace ThrackleGeometry

theorem circle_embedding_to_unit_loop {γ : AddCircle (3 : ℝ) → P30}
    (hγ : Continuous γ) (hinj : Function.Injective γ) :
    ∃ f : ℝ → P30, ContinuousOn f (Icc 0 1) ∧ f 0 = f 1 ∧
      InjOn f (Ico 0 1) ∧ f '' Icc 0 1 = range γ := by
  let hperiod : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩
  let f (x : ℝ) := γ (((3 : ℝ) * x : ℝ) : AddCircle (3 : ℝ))
  have hcont : Continuous f :=
    hγ.comp ((AddCircle.continuous_mk' (3 : ℝ)).comp (continuous_const.mul continuous_id))
  have hperiodEq : ((3 : ℝ) : AddCircle (3 : ℝ)) = ((0 : ℝ) : AddCircle (3 : ℝ)) :=
    by simp
  refine ⟨f,hcont.continuousOn,by simp [f,hperiodEq],?_,?_⟩
  · intro a ha b hb he
    change a ∈ Ico (0 : ℝ) 1 at ha
    change b ∈ Ico (0 : ℝ) 1 at hb
    have ha' : (3 : ℝ) * a ∈ Ico (0 : ℝ) (0+3) :=
      ⟨by linarith [ha.1],by linarith [ha.2]⟩
    have hb' : (3 : ℝ) * b ∈ Ico (0 : ℝ) (0+3) :=
      ⟨by linarith [hb.1],by linarith [hb.2]⟩
    have he' := (AddCircle.coe_eq_coe_iff_of_mem_Ico ha' hb').mp (hinj he)
    linarith
  · ext y
    constructor
    · rintro ⟨x,_,rfl⟩
      exact ⟨_,rfl⟩
    · rintro ⟨z,rfl⟩
      let x := (AddCircle.equivIco (3 : ℝ) 0 z).val
      have hx : x ∈ Ico (0 : ℝ) (0+3) := (AddCircle.equivIco (3 : ℝ) 0 z).2
      refine ⟨x/3,⟨by linarith [hx.1],by linarith [hx.2]⟩,?_⟩
      have hprod : (3 : ℝ) * (x/3) = x := by ring
      simp only [f,hprod]
      exact congrArg γ (AddCircle.coe_equivIco (p := (3 : ℝ)) (a := 0) (y := z))

#print axioms circle_embedding_to_unit_loop

end ThrackleGeometry
