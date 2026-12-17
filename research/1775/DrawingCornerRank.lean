import CutCornerAngle
import DrawingVertexRotation

open Set SmoothCrossings

namespace ThrackleGeometry

private theorem before_iff_of_pairwise_order {X : Type*} [BEq X] [LawfulBEq X]
    {l : List X} {key : X → ℝ} (h : l.Pairwise fun i j => key i < key j)
    {i j : X} (hi : i ∈ l) (hj : j ∈ l) :
    l.idxOf i < l.idxOf j ↔ key i < key j := by
  have hi' := List.idxOf_lt_length_iff.mpr hi
  have hj' := List.idxOf_lt_length_iff.mpr hj
  have atIdx (v : X) (hv : v ∈ l) : l[l.idxOf v]'(List.idxOf_lt_length_iff.mpr hv) = v :=
    List.getElem_idxOf _
  have hforward (x y : X) (hx : x ∈ l) (hy : y ∈ l) (hlt : l.idxOf x < l.idxOf y) :
      key x < key y := by
    simpa only [atIdx x hx, atIdx y hy] using
      List.pairwise_iff_getElem.mp h _ _ (List.idxOf_lt_length_iff.mpr hx)
        (List.idxOf_lt_length_iff.mpr hy) hlt
  refine ⟨hforward i j hi hj,fun hlt => ?_⟩
  rcases lt_trichotomy (l.idxOf i) (l.idxOf j) with hf | he | hr
  · exact hf
  · have he' : i = j := by
      have hsi := List.getElem_idxOf hi'
      have hsj := List.getElem_idxOf hj'
      have hh : (⟨l.idxOf i,hi'⟩ : Fin l.length) = ⟨l.idxOf j,hj'⟩ := Fin.ext he
      exact hsi.symm.trans ((congrArg (fun k : Fin l.length => l[k.val]) hh).trans hsj)
    exact (hlt.ne (congrArg key he')).elim
  · exact (lt_asymm hlt (hforward j i hj hi hr)).elim

/-- The rank in the author's rotated list is the rank by the angle from
the distinguished edge, whenever both compared edges occur in that list. -/
theorem ccwFrom_rank_matches_separation
    {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}
    (h : drawing30 p a b c) (v : Fin n) (r i j : Fin m)
    (hr : incident a b v r)
    (hi : i.val ∈ (drawingInstance a b (drawingRotations h)).ccwFrom v.val r.val)
    (hj : j.val ∈ (drawingInstance a b (drawingRotations h)).ccwFrom v.val r.val) :
    let G := drawingInstance a b (drawingRotations h)
    (G.ccwFrom v.val r.val).idxOf i.val < (G.ccwFrom v.val r.val).idxOf j.val ↔
      ccwSeparation (outgoingAngle a c v r) (outgoingAngle a c v i) <
        ccwSeparation (outgoingAngle a c v r) (outgoingAngle a c v j) := by
  classical
  let G := drawingInstance a b (drawingRotations h)
  let l := G.rotAt v.val
  let s (k : ℕ) : ℝ := if hk : k < m then outgoingAngle a c v ⟨k,hk⟩ else 0
  have hs (k : Fin m) : s k.val = outgoingAngle a c v k := by simp [s,k.isLt]
  have hl : l = (vertexRotation h v).map (fun x => x.1.val) := drawingInstance_rotAt h v
  have hrot : l.Pairwise (fun x y => s x < s y) := by
    rw [hl,List.pairwise_map]
    exact (vertexRotation_pairwise h v).imp fun {x y} hxy => by simpa only [hs x.1,hs y.1]
  have hr' : r.val ∈ l := by
    rw [hl]
    exact List.mem_map.mpr ⟨⟨r,hr⟩,vertexRotation_mem h v ⟨r,hr⟩,rfl⟩
  have hk := List.idxOf_lt_length_iff.mpr hr'
  have hmem (x : ℕ) (hx : x ∈ l) : s x ∈ Ioc (-Real.pi) Real.pi := by
    rw [hl] at hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    rw [hs i.1]
    exact Complex.arg_mem_Ioc _
  have hp := pairwise_ccw_of_sorted_cut s hrot hmem hk
  rw [List.getElem_idxOf hk] at hp
  change (G.ccwFrom v.val r.val).idxOf i.val < (G.ccwFrom v.val r.val).idxOf j.val ↔ _
  change (G.ccwFrom v.val r.val).Pairwise
    (fun x y => ccwSeparation (s r.val) (s x) < ccwSeparation (s r.val) (s y)) at hp
  simpa only [hs r,hs i,hs j] using before_iff_of_pairwise_order hp hi hj

#print axioms ccwFrom_rank_matches_separation

end ThrackleGeometry
