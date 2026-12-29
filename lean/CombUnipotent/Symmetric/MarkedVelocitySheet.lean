import CombUnipotent.Symmetric.MarkedVelocityGroup

/-! # The compact subgroup obstruction on the two determinant sheets -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Standard Standard.UnitaryBlocks BMSZ.UnitaryFock Covariant Covariant.Signature

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {g : GroupLabel} (B : Basis (Fin n) ℂ (V g))

theorem sheet_coordinates :
    Continuous (fun k ↦ Frame.coordinates B (Sheet.linear g k)) := by
  apply Frame.continuous_change (Pi.basisFun ℂ (Axis g)) B
  simp_rw [Sheet.projection_coordinates]
  exact projection_cont g

theorem sheet_tangent_intersection (K : Subgroup (group g)) (X : End ℂ (V g)) :
    Velocity (Sheet.linear g) (scalar g) K X ↔
      X ∈ unitaryLie (signatureSpace g) ∧ X ∈ complexTangent (Sheet.linear g) (scalar g) K := by
  let C := Module.finBasis ℂ (V g)
  have hs (k : group g) : Sheet.linear g k ∈ (signatureSpace g).group :=
    (UnitaryBlocks.action g k).property
  exact tangent_intersection C (ρ := Sheet.linear g) (φ := scalar g) (K := K)
    (unitary_isForm (signatureSpace g)) (fun _ h ↦ Velocity.unitary C (signatureSpace g) hs h) X

theorem sheet_no_expansion {K : Subgroup (group g)} (hk : IsCompact (K : Set (group g)))
    {X : End ℂ (V g)} (hx : X ∈ unitaryLie (signatureSpace g))
    (ht : X ∈ complexTangent (Sheet.linear g) (scalar g) K)
    {v : V g} {r : ℝ} (hr : r ≠ 0) (he : X v = (r : ℂ) • v) : v = 0 :=
  compact_real_eigenvalue (Module.finBasis ℂ (V g)) (sheet_coordinates _) hk
    ((sheet_tangent_intersection K X).mpr ⟨hx, ht⟩) hr he

end BMSZ.Counting.Symmetric.Marked.Cartan
