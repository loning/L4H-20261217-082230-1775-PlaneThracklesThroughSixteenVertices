import DrawingSideCounts

open Set Schoenflies Thrackle

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

private theorem bool_triangle_equation (A B I J R : Bool)
    (h : ((A = true) ↔ B = true) ↔ ¬ Xor (I = true) (Xor (J = true) (R = true))) :
    (A != B) = (I != (J != R)) := by
  cases A <;> cases B <;> cases I <;> cases J <;> cases R <;> simp_all [Xor]

theorem drawingPattern_satisfies_T (h : drawing30 p a b c)
    (hgp : noTripleOn c Finset.univ) (rot : List (ℕ × List ℕ)) :
    ∀ u i j r, IsTriangle (drawingInstance a b rot) u i j r →
      T (drawingPattern h hgp rot) u i j r := by
  intro u₀ i₀ j₀ r₀ tri
  obtain ⟨hi₀,hj₀,hr₀,hij₀,hi,hj,hri,hrj⟩ := tri
  let i : Fin m := ⟨i₀,by simpa using hi₀⟩
  let j : Fin m := ⟨j₀,by simpa using hj₀⟩
  let r : Fin m := ⟨r₀,by simpa using hr₀⟩
  have hu₀ : u₀ < n := by
    simp only [Inst.isAt, show i₀ = i.val from rfl, instance_tail, instance_head,
      Bool.or_eq_true, beq_iff_eq] at hi
    rcases hi with he | he
    · rw [← he]; exact (a i).isLt
    · rw [← he]; exact (b i).isLt
  let u : Fin n := ⟨u₀,hu₀⟩
  have hii : incident a b u i := (instance_incidence rot i u).mp hi
  have hji : incident a b u j := (instance_incidence rot j u).mp hj
  have hij : i ≠ j := fun he => hij₀ (congrArg Fin.val he)
  obtain ⟨hriN,hriI⟩ := (drawingInstance_indep rot r i).mp hri
  obtain ⟨hrjN,hrjI⟩ := (drawingInstance_indep rot r j).mp hrj
  obtain ⟨α,β,C,hα,hβ,ha,hb,hOffVertex,hOffCross,hpar⟩ :=
    thrackle_triangle_side_parity h hgp hii hji hij hriN.symm hrjN.symm hriI hrjI
  refine ⟨drawingColouring h C,?_⟩
  intro e₀ P Q he₀ hei₀ hej₀ her₀ hP₀ hQ₀ hPQ₀
  let e : Fin m := ⟨e₀,by simpa using he₀⟩
  have hei : e ≠ i := fun he => hei₀ (congrArg Fin.val he)
  have hej : e ≠ j := fun he => hej₀ (congrArg Fin.val he)
  have her : e ≠ r := fun he => her₀ (congrArg Fin.val he)
  have hP := admitted_point rot u i j r e P hP₀
  have hQ := admitted_point rot u i j r e Q hQ₀
  have off {A : Pt} (hA : AdmittedPoint a b u i j r e A) :
      euclideanHomeomorph (c e (drawingPointParameter h e A)) ∉ C := by
    cases hA with
    | tail hu => simpa only [drawingPointParameter, (h.2.2.2.1 e).1] using hOffVertex _ hu
    | head hu => simpa only [drawingPointParameter, (h.2.2.2.1 e).2.1] using hOffVertex _ hu
    | cross f hef hind hfi hfj hfr =>
      simpa only [drawingPointParameter_cross] using hOffCross hef hind hei hej her hfi hfj hfr
  have ord := (drawingPointParameter_order h hgp rot hP hQ).mp hPQ₀
  have parity := hpar e hei hej her _ (drawingPointParameter_mem h hP) _
    (drawingPointParameter_mem h hQ) ord.le (off hP) (off hQ)
  dsimp only at parity
  have hi' := sideCounts_drawing h hgp rot hP hQ hei α (meeting h r i).2
    (fun hind => meetsSide_at_vertex h hgp rot u i j r e i hriN.symm hei.symm hα ha
      (meeting_interior h hriN hriI).2 (meeting_interior h hei hind).2)
  have hj' := sideCounts_drawing h hgp rot hP hQ hej β (meeting h r j).2
    (fun hind => meetsSide_at_vertex h hgp rot u i j r e j hrjN.symm hej.symm hβ hb
      (meeting_interior h hrjN hrjI).2 (meeting_interior h hej hind).2)
  have hr' := sideCounts_drawing h hgp rot hP hQ her (meeting h r i).1 (meeting h r j).1
    (fun _ => by rw [meetsSide_base h hgp rot u i j r e, meeting_swap h her]; rfl)
  apply bool_triangle_equation
  rw [drawingColouring_correct h C rot hP, drawingColouring_correct h C rot hQ, hi', hj', hr']
  exact parity

#print axioms drawingPattern_satisfies_T

end ThrackleGeometry
