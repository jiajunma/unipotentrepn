import CombUnipotent.CountingProof.HalfTopology

/-! # Connectedness from a path joining the two signs

Any clopen set in the total space contains the whole fibre of each of
its points. It descends along the quotient map to a clopen set in the
connected base. The hypothesis requires a single path over a loop.
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix
open BMSZ.Counting.Standard.UnitaryBlocks
open scoped ComplexConjugate unitInterval

variable {s : GroupLabel}

variable {S : Subgroup (group s)}

theorem clopen_saturated (p : ℝ → Half S) (hp : Continuous p)
    (h0 : p 0 = 1) (h1 : p 1 = centralSign S) {U : Set (Half S)} (hU : IsClopen U) :
    (project S) ⁻¹' (project S '' U) = U := by
  apply Set.Subset.antisymm _ (Set.subset_preimage_image _ _)
  rintro y ⟨x, hx, e⟩
  rcases (projection_fiber y x).mp e.symm with h | h
  · rw [h]
    exact hx
  · have hC := isPreconnected_range (hp.mul (show Continuous fun _ : ℝ ↦ x from continuous_const))
    have a : p 0 * x ∈ U := by rwa [h0, one_mul]
    have b : p 1 * x ∈ U :=
      hC.subset_isClopen hU ⟨_, ⟨0, rfl⟩, a⟩ ⟨1, rfl⟩
    rwa [h1, ← h] at b

theorem connected_of_sign [ConnectedSpace S] (hS : IsClosed (S : Set (group s)))
    (p : ℝ → Half S) (hp : Continuous p) (h0 : p 0 = 1) (h1 : p 1 = centralSign S) :
    ConnectedSpace (Half S) := by
  have hq := (projection_covering hS).isQuotientMap (project_onto S)
  refine ConnectedSpace.mk (toPreconnectedSpace := preconnectedSpace_iff_clopen.mpr ?_) inferInstance
  intro U hU
  have e := clopen_saturated p hp h0 h1 hU
  have hd : IsClopen (project S '' U) := by
    constructor
    · apply hq.isCoinducing.isClosed_preimage.mp
      rw [e]
      exact hU.isClosed
    · apply hq.isCoinducing.isOpen_preimage.mp
      rw [e]
      exact hU.isOpen
  rcases isClopen_iff.mp hd with h | h
  · left
    rw [h, Set.preimage_empty] at e
    exact e.symm
  · right
    rw [h, Set.preimage_univ] at e
    exact e.symm

end BMSZ.Counting.Metaplectic
