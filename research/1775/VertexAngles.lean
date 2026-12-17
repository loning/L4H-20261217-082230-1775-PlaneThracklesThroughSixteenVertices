import DrawingPattern
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open Set

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

def incident (a b : Fin m → Fin n) (v : Fin n) (i : Fin m) : Prop :=
  a i = v ∨ b i = v

private def endpoint (a : Fin m → Fin n) (v : Fin n) (i : Fin m) : ℝ :=
  if a i = v then 0 else 1

private def directionFactor (a : Fin m → Fin n) (v : Fin n) (i : Fin m) : ℝ :=
  if a i = v then 1 else -1

noncomputable def outgoingTangent (a : Fin m → Fin n) (c : Fin m → ℝ → P30)
    (v : Fin n) (i : Fin m) : P30 :=
  directionFactor a v i • deriv (c i) (endpoint a v i)

private theorem factor_nonzero (v : Fin n) (i : Fin m) : directionFactor a v i ≠ 0 := by
  unfold directionFactor
  split <;> norm_num

private theorem endpoint_valid (v : Fin n) (i : Fin m) : endpoint a v i ∈ Icc 0 1 := by
  unfold endpoint
  split <;> norm_num

private theorem endpoint_at_vertex (h : drawing30 p a b c) {i : Fin m} {v : Fin n}
    (hi : incident a b v i) : c i (endpoint a v i) = p v := by
  by_cases he : a i = v
  · simpa [endpoint,he] using (h.2.2.2.1 i).1
  · simpa [endpoint,he,hi.resolve_left he] using (h.2.2.2.1 i).2.1

theorem outgoingTangent_nonzero (h : drawing30 p a b c) (v : Fin n) (i : Fin m) :
    outgoingTangent a c v i ≠ 0 :=
  smul_ne_zero (factor_nonzero v i) ((h.2.2.2.1 i).2.2.2.2.1 _ (endpoint_valid v i))

theorem outgoingTangent_transverse (h : drawing30 p a b c) {v : Fin n} {i j : Fin m}
    (hi : incident a b v i) (hj : incident a b v j) (hij : i ≠ j) :
    ∀ r : ℝ, outgoingTangent a c v i ≠ r • outgoingTangent a c v j := by
  intro r he
  let x := directionFactor a v i
  let y := directionFactor a v j
  let u := deriv (c i) (endpoint a v i)
  let w := deriv (c j) (endpoint a v j)
  have hx : x ≠ 0 := factor_nonzero v i
  have he' : x • u = r • (y • w) := he
  have htrans := (h.2.2.2.2 i j hij).2 _ (endpoint_valid v i) _ (endpoint_valid v j)
    ((endpoint_at_vertex h hi).trans (endpoint_at_vertex h hj).symm)
  apply htrans (x⁻¹ * r * y)
  change u = (x⁻¹ * r * y) • w
  calc
    u = x⁻¹ • (x • u) := by rw [smul_smul, inv_mul_cancel₀ hx, one_smul]
    _ = (x⁻¹ * r * y) • w := by rw [he', smul_smul, smul_smul]

private def asComplex (v : P30) : ℂ := ⟨v.1,v.2⟩

private theorem asComplex_nonzero {v : P30} (hv : v ≠ 0) : asComplex v ≠ 0 := by
  intro he
  exact hv (Prod.ext (congrArg Complex.re he) (congrArg Complex.im he))

noncomputable def outgoingAngle (a : Fin m → Fin n) (c : Fin m → ℝ → P30)
    (v : Fin n) (i : Fin m) : ℝ :=
  (asComplex (outgoingTangent a c v i)).arg

theorem outgoingAngle_injective (h : drawing30 p a b c) (v : Fin n) :
    InjOn (outgoingAngle a c v) {i | incident a b v i} := by
  intro i hi j hj hangle
  by_contra hne
  let u := outgoingTangent a c v i
  let w := outgoingTangent a c v j
  have hu := asComplex_nonzero (outgoingTangent_nonzero h v i)
  have hw := asComplex_nonzero (outgoingTangent_nonzero h v j)
  have harg : (asComplex u).arg = (asComplex w).arg := hangle
  have he := (Complex.arg_eq_arg_iff hu hw).mp harg
  let r : ℝ := ‖asComplex w‖ / ‖asComplex u‖
  have he' : (r : ℂ) * asComplex u = asComplex w := by simpa only [r, Complex.ofReal_div] using he
  apply outgoingTangent_transverse h hj hi (fun heq => hne heq.symm) r
  change w = r • u
  apply Prod.ext
  · simpa [asComplex,Complex.mul_re] using (congrArg Complex.re he').symm
  · simpa [asComplex,Complex.mul_im] using (congrArg Complex.im he').symm

#print axioms outgoingAngle_injective

end ThrackleGeometry
