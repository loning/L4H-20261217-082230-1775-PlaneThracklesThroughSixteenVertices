import Target1775
import MoveArcCrossings

open Set SmoothCrossings

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

def noTripleOn (c : Fin m → ℝ → P30) (S : Finset (Fin m)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k →
    ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Ioo (0 : ℝ) 1,
      c i x = c j y → c i x ≠ c k z

private theorem transverse_swap {x y : Plane} (hy : y ≠ 0)
    (h : ∀ r : ℝ, x ≠ r • y) : ∀ r : ℝ, y ≠ r • x := by
  intro r he
  by_cases hr : r = 0
  · exact hy (by simpa [hr] using he)
  · exact h r⁻¹ (by rw [he, smul_smul, inv_mul_cancel₀ hr, one_smul])

theorem move_one_edge (h : drawing30 p a b c) (k : Fin m) :
    ∃ c' : Fin m → ℝ → P30, drawing30 p a b c' ∧
      (∀ i, i ≠ k → c' i = c i) ∧
      ∀ i j, i ≠ k → j ≠ k → i ≠ j →
        ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Ioo (0 : ℝ) 1,
          c' i x = c' j y → c' i x ≠ c' k z := by
  classical
  let E := {i : Fin m // i ≠ k}
  let Pair := {ij : E × E // ij.1 ≠ ij.2}
  choose w hw hwu using fun i : E => (h.2.2.2.2 i.1 k i.2).1
  choose v hv hvu using fun ij : Pair =>
    (h.2.2.2.2 ij.1.1.1 ij.1.2.1 (fun he => ij.2 (Subtype.ext he))).1
  have hEdge := h.2.2.2.1
  have hEdgeSmooth (i : Fin m) : ContDiff ℝ 1 (c i) :=
    (hEdge i).2.2.1.of_le (by simp)
  have hi (i : E) (ht : (w i).2 ∈ Ioo 0 1) : (w i).1 ∈ Ioo 0 1 := by
    rcases (hw i).1.1.eq_or_lt with hx | hx
    · have he := (hw i).2.2
      rw [← hx,(hEdge i.1).1] at he
      exact ((hEdge k).2.2.2.2.2 _ ht _ he.symm).elim
    rcases (hw i).1.2.lt_or_eq with hx' | hx'
    · exact ⟨hx,hx'⟩
    · have he := (hw i).2.2
      rw [hx',(hEdge i.1).2.1] at he
      exact ((hEdge k).2.2.2.2.2 _ ht _ he.symm).elim
  obtain ⟨g,h0,h1,hgs,hgi,hgn,hga,hgm⟩ := move_arc_crossings
    (fun i : E => c i.1) (c k) (fun i => (w i).1) (fun i => (w i).2) p
    (fun ij : Pair => c ij.1.1.1 (v ij).1)
    (fun i => hEdgeSmooth i.1) (hEdge k).2.2.1 (hEdge k).2.2.2.1
    (hEdge k).2.2.2.2.1 (hEdge k).2.2.2.2.2
    (fun i => (hw i).1) (fun i => (hw i).2.1) hi (fun i => (hw i).2.2)
    (fun i => (h.2.2.2.2 i.1 k i.2).2 _ (hw i).1 _ (hw i).2.1 (hw i).2.2)
    (fun i z h₁ h₂ he => hwu i z ⟨h₁,h₂,he⟩)
  let c' (i : Fin m) := if i = k then g else c i
  have ck : c' k = g := ite_eq_left rfl
  have ci (i : Fin m) (hik : i ≠ k) : c' i = c i := ite_eq_right hik
  have meet (i : E) :
      (∃! z : Plane, z.1 ∈ Icc 0 1 ∧ z.2 ∈ Icc 0 1 ∧ c i.1 z.1 = g z.2) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, c i.1 x = g y →
        ∀ r : ℝ, deriv (c i.1) x ≠ r • deriv g y := by
    obtain ⟨z,hz₁,hz₂,he,hztrans,_,_,huniq⟩ := hgm i
    refine ⟨⟨z,⟨hz₁,hz₂,he⟩,fun z' hz' => huniq z' hz'.1 hz'.2.1 hz'.2.2⟩, ?_⟩
    intro x hx y hy hxy
    have hh := huniq (x,y) hx hy hxy
    rw [show x = z.1 from congrArg Prod.fst hh, show y = z.2 from congrArg Prod.snd hh]
    exact hztrans
  refine ⟨c', ⟨h.1,h.2.1,h.2.2.1,?_,?_⟩, ci, ?_⟩
  · intro i
    by_cases hik : i = k
    · subst i
      rw [ck]
      exact ⟨h0.trans (hEdge k).1,h1.trans (hEdge k).2.1,hgs,hgi,hgn,hga⟩
    · rw [ci i hik]
      exact hEdge i
  · intro i j hij
    by_cases hik : i = k
    · subst i
      have hjk : j ≠ k := hij.symm
      rw [ck,ci j hjk]
      obtain ⟨⟨z,hz,huniq⟩,htrans⟩ := meet ⟨j,hjk⟩
      refine ⟨⟨z.swap,⟨hz.2.1,hz.1,hz.2.2.symm⟩,?_⟩,?_⟩
      · intro z' hz'
        simpa using congrArg Prod.swap (huniq z'.swap ⟨hz'.2.1,hz'.1,hz'.2.2.symm⟩)
      · intro x hx y hy he
        exact transverse_swap (hgn x hx) (htrans y hy x hx he.symm)
    · by_cases hjk : j = k
      · subst j
        rw [ci i hik,ck]
        exact meet ⟨i,hik⟩
      · rw [ci i hik, ci j hjk]
        exact h.2.2.2.2 i j hij
  · intro i j hik hjk hij x hx y hy z hz he hmeet
    rw [ci i hik,ci j hjk] at he
    rw [ci i hik,ck] at hmeet
    let ij : Pair := ⟨(⟨i,hik⟩,⟨j,hjk⟩), fun hh => hij (congrArg Subtype.val hh)⟩
    have hvx : (x,y) = v ij :=
      hvu ij (x,y) ⟨Ioo_subset_Icc_self hx,Ioo_subset_Icc_self hy,he⟩
    obtain ⟨u,_,_,_,_,havoid,hfix,huniq⟩ := hgm ⟨i,hik⟩
    have hu : (x,z) = u := huniq (x,z) (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hz) hmeet
    by_cases hwi : (w ⟨i,hik⟩).2 ∈ Ioo 0 1
    · exact havoid hwi ij (by rw [← hu]; exact congrArg (fun z' => c i z'.1) hvx)
    · have hzEq : z = (w ⟨i,hik⟩).2 := congrArg Prod.snd (hu.trans (hfix hwi))
      exact hwi (hzEq ▸ hz)

#print axioms move_one_edge

end ThrackleGeometry
