import OutgoingArcSector
import ExteriorLegMeet

open Set SmoothCrossings Thrackle
open scoped Topology

namespace ThrackleGeometry

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

/-- A third exterior leg at the vertex has no other meeting with the
crosscut formed by the first two legs. Its open interval stays in one
Jordan region after closing the crosscut by a boundary arc. -/
theorem third_leg_region_constant
    (h : drawing30 p a b c) {r : Fin m} {a₁ a₂ l : DrawingLeg a b r} {w δ : ℝ}
    {e : OpenPartialHomeomorph Plane Plane}
    (x : CutLegExit a₁ c w δ e) (y : CutLegExit a₂ c w δ e)
    (z : CutLegExit l c w δ e)
    (hQ : cutRectangleWithCaps w δ ⊆ e.source)
    (h₁ : a₁.edge ≠ l.edge) (h₂ : a₂.edge ≠ l.edge)
    (hv₁ : a₁.vertex = l.vertex) (hv₂ : a₂.vertex = l.vertex)
    (A : Set Schoenflies.Plane) (hA : A ⊆ frontier (euclideanHomeomorph '' (e '' cutRectangleWithCaps w δ))) :
    let f (q : DrawingLeg a b r) := euclideanHomeomorph ∘ outwardArc a c q.vertex q.edge
    let J := A ∪ (f a₁ '' Icc 0 x.parameter ∪ f a₂ '' Icc 0 y.parameter)
    Schoenflies.IsSeparating J →
    ∃ W V, Schoenflies.IsRegionPair J W V ∧ f l '' Ioo 0 z.parameter ⊆ W := by
  let f (q : DrawingLeg a b r) := euclideanHomeomorph ∘ outwardArc a c q.vertex q.edge
  let J := A ∪ (f a₁ '' Icc 0 x.parameter ∪ f a₂ '' Icc 0 y.parameter)
  change Schoenflies.IsSeparating J → _
  intro hJ
  have hK : IsCompact (euclideanHomeomorph '' (e '' cutRectangleWithCaps w δ)) := by
    have hk : IsCompact (cutRectangleWithCaps w δ) := isCompact_Icc.prod isCompact_Icc
    exact (hk.image_of_continuousOn (e.continuousOn.mono hQ)).image euclideanHomeomorph.continuous
  have hm (q : DrawingLeg a b r) (hq : q.edge ≠ l.edge) (hv : q.vertex = l.vertex)
      (u : CutLegExit q c w δ e) (s : ℝ) (hs : s ∈ Icc 0 u.parameter) (t : ℝ)
      (ht : t ∈ Ioo 0 z.parameter) : f q s ≠ f l t := by
    intro he
    rcases u.meeting_cases h z hq hs (Ioo_subset_Icc_self ht) (euclideanHomeomorph.injective he)
      with ⟨_,_,ht₀⟩ | ⟨hind,_,_⟩
    · exact ht.1.ne' ht₀
    · rcases q.incidence with hq' | hq' <;> rcases l.incidence with hl | hl
      · exact hind.1 (hq'.trans (hv.trans hl.symm))
      · exact hind.2.1 (hq'.trans (hv.trans hl.symm))
      · exact hind.2.2.1 (hq'.trans (hv.trans hl.symm))
      · exact hind.2.2.2 (hq'.trans (hv.trans hl.symm))
  have hdis : Disjoint (f l '' Ioo 0 z.parameter) J := by
    rw [disjoint_left]
    rintro _ ⟨t,ht,rfl⟩ (htA | ⟨s,hs,he⟩ | ⟨s,hs,he⟩)
    · have htK := hK.isClosed.closure_eq ▸ frontier_subset_closure (hA htA)
      have hm := (z.closedCut _ (Ioo_subset_Icc_self ht)).mp
        (euclideanHomeomorph.injective.mem_set_image.mp htK)
      exact ht.2.ne hm
    · exact hm a₁ h₁ hv₁ x s hs t ht he
    · exact hm a₂ h₂ hv₂ y s hs t ht he
  have hconn : IsConnected (f l '' Ioo 0 z.parameter) :=
    (isConnected_Ioo z.parameter_mem.1).image _
      (euclideanHomeomorph.continuous.comp (outwardArc_contDiff h l.vertex l.edge).continuous).continuousOn
  exact hJ.exists_isRegionPair_subset hconn.isPreconnected hconn.nonempty hdis

#print axioms third_leg_region_constant

end ThrackleGeometry
