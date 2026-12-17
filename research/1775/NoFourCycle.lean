import DrawingSatisfies

open Set Thrackle

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

private theorem four_cycle_exits_agree {G : Inst} (P : Pattern G) (r i j k u v : ℕ)
    (hi : place P r i u = .cornerY) (hk : place P r k v = .cornerX)
    (h : (place P r j u = .left ∧ place P r j v = .right) ∨
      (place P r j u = .right ∧ place P r j v = .left)) :
    inside P r (i,u) (j,u) (k,v) = inside P r (i,u) (j,u) (j,v) := by
  rcases h with ⟨hu,hv⟩ | ⟨hu,hv⟩ <;>
    simp [inside,precedes,hi,hk,hu,hv,Place.item]

/-- A smooth thrackle cannot contain a cycle of length four. Use condition
(K2) at one cycle edge. The second crosscut intersects the first once,
while both of its exits lie in the same region. -/
theorem drawing_no_four_cycle (h : drawing30 p a b c)
    (r i j k : Fin m) (u v : Fin n)
    (hri : r ≠ i) (hrk : r ≠ k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hu : u ≠ a r ∧ u ≠ b r) (hv : v ≠ a r ∧ v ≠ b r) (huv : u ≠ v)
    (hi : incident a b (b r) i) (hiu : incident a b u i)
    (hju : incident a b u j) (hjv : incident a b v j)
    (hk : incident a b (a r) k) (hkv : incident a b v k) : False := by
  obtain ⟨d,hd,hgp,hsat⟩ := exists_drawing_pattern_satisfies h
  let rot := drawingRotations hd
  let G := drawingInstance a b rot
  let P := tangentialDrawingPattern hd hgp
  have hjr : independent a b j r := by
    rcases hju with hju | hju <;> rcases hjv with hjv | hjv <;>
      simp_all [independent,ne_comm]
  have hiK : independent a b i k := by
    rcases hi with hi | hi <;> rcases hiu with hiu | hiu <;>
    rcases hk with hk | hk <;> rcases hkv with hkv | hkv <;>
    simp_all [independent,ne_comm,show a r ≠ b r from (h.2.1 r).ne]
  have hjK : ¬ independent a b j k := by
    rcases hjv with ha | ha <;> rcases hkv with hb | hb <;> simp_all [independent]
  have hiJ : ¬ independent a b i j := by
    rcases hiu with ha | ha <;> rcases hju with hb | hb <;> simp_all [independent]
  have hpI : place P r.val i.val u.val = .cornerY := by
    rw [drawingPattern_place_corner hd hgp hri.symm hi (Or.inr rfl)]
    exact ite_eq_right (h.2.1 r).ne
  have hpK : place P r.val k.val v.val = .cornerX := by
    rw [drawingPattern_place_corner hd hgp hrk.symm hk (Or.inl rfl)]
    exact ite_eq_left rfl
  have hpJ : (place P r.val j.val u.val = .left ∧ place P r.val j.val v.val = .right) ∨
      (place P r.val j.val u.val = .right ∧ place P r.val j.val v.val = .left) := by
    rw [drawingPattern_place_independent hd hgp hjr,drawingPattern_place_independent hd hgp hjr]
    have hEnds : (u = a j ∧ v ≠ a j) ∨ (u ≠ a j ∧ v = a j) := by
      rcases hju with hju | hju <;> rcases hjv with hjv | hjv <;> grind
    rcases hEnds with hh | hh <;> rcases crossingSign_cases hd j r with hs | hs <;>
      simp [hh.1,hh.2,hs]
  have hsame := four_cycle_exits_agree P r.val i.val j.val k.val u.val v.val hpI hpK hpJ
  have hix : G.indep i.val k.val = true := (drawingInstance_indep rot i k).mpr ⟨hik,hiK⟩
  have hiy : G.indep i.val j.val = false :=
    Bool.eq_false_iff.mpr fun h => hiJ ((drawingInstance_indep rot i j).mp h).2
  have hjx : G.indep j.val k.val = false :=
    Bool.eq_false_iff.mpr fun h => hjK ((drawingInstance_indep rot j k).mp h).2
  have hjy : G.indep j.val j.val = false :=
    Bool.eq_false_iff.mpr fun h => ((drawingInstance_indep rot j j).mp h).1 rfl
  have hti : G.touches r.val i.val = true := (drawingInstance_touches rot i r).mpr (by
    rcases hi with hi | hi <;> simp [independent,hi])
  have htk : G.touches r.val k.val = true := (drawingInstance_touches rot k r).mpr (by
    rcases hk with hk | hk <;> simp [independent,hk])
  have hs := P.sgn_val _ _ hix
  have he := hsat.k2 r.val (by simp) u.val v.val i.val j.val k.val j.val
    (by simp) (by simp)
    (by simp) (by simp)
    (Fin.val_ne_iff.mpr huv)
    (by rw [instance_tail]; exact Fin.val_ne_iff.mpr hu.1)
    (by rw [instance_head]; exact Fin.val_ne_iff.mpr hu.2)
    (by rw [instance_tail]; exact Fin.val_ne_iff.mpr hv.1)
    (by rw [instance_head]; exact Fin.val_ne_iff.mpr hv.2)
    (Fin.val_ne_iff.mpr hij) (Fin.val_ne_iff.mpr hjk.symm)
    ((instance_incidence rot i u).mpr hiu) ((instance_incidence rot j u).mpr hju)
    ((instance_incidence rot k v).mpr hkv) ((instance_incidence rot j v).mpr hjv)
  change _ = (if inside P r.val (i.val,u.val) (j.val,u.val) (k.val,v.val) then (1 : ℤ) else 0) -
    (if inside P r.val (i.val,u.val) (j.val,u.val) (j.val,v.val) then 1 else 0) at he
  rw [hsame,sub_self] at he
  change k2term P r.val u.val v.val i.val (epsIn G i.val u.val) k.val (epsIn G k.val v.val) +
    k2term P r.val u.val v.val i.val (epsIn G i.val u.val) j.val (epsOut G j.val v.val) +
    k2term P r.val u.val v.val j.val (epsOut G j.val u.val) k.val (epsIn G k.val v.val) +
    k2term P r.val u.val v.val j.val (epsOut G j.val u.val) j.val (epsOut G j.val v.val) = 0 at he
  dsimp only [G,rot] at hix hiy hjx hjy hti htk
  simp only [k2term,meetsLeg,hix,hiy,hjx,hjy,hti,htk,Bool.true_and,Bool.false_and,
    Bool.false_eq_true,ite_false,add_zero] at he
  have hn (e v : ℕ) : epsIn G e v ≠ 0 := by
    unfold epsIn
    split <;> norm_num
  exact (mul_ne_zero (mul_ne_zero (hn i.val u.val) (hn k.val v.val))
    (hs.elim (fun hp => hp.symm ▸ one_ne_zero) (fun hp => hp.symm ▸ neg_ne_zero.mpr one_ne_zero))) he

#print axioms drawing_no_four_cycle

end ThrackleGeometry
