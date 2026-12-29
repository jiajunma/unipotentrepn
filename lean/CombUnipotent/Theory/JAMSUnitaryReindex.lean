import CombUnipotent.Theory.JAMSUnitaryColumns

/-! # The actual unitary projections in the matrix Lie algebra -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis
open scoped ComplexConjugate Matrix.Norms.Operator
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.UnitaryFock.Opposition

theorem unitary_reindexed_pair (cv : Bool) (s : BMSZ.Orbit.Signs) :
    Function.Bijective (fun p : unitaryTangent (cv,s) × unitaryTangent (cv,s) ↦ unitaryColumns
      cv s p.1.val + Complex.I • unitaryColumns cv s p.2.val) := by
  let E : Sq (cv, s) ≃ₗ[ℂ] Mat (s.1 + s.2) :=
    Matrix.reindexLinearEquiv ℂ ℂ finSumFinEquiv finSumFinEquiv
  have hfun :
      (fun p : unitaryTangent (cv, s) × unitaryTangent (cv, s) ↦
        unitaryColumns cv s p.1.val + Complex.I • unitaryColumns cv s p.2.val) =
      E ∘ (fun p : unitaryTangent (cv, s) × unitaryTangent (cv, s) ↦
        p.1.val + Complex.I • p.2.val) := by
    funext p
    change E p.1.val + Complex.I • E p.2.val =
      E (p.1.val + Complex.I • p.2.val)
    rw [map_add, map_smul]
  rw [hfun]
  exact E.bijective.comp (unitary_skew_pair (cv, s))

theorem unitary_reindexed_mul (cv : Bool) (s : BMSZ.Orbit.Signs) (A B : Sq (cv,s)) :
    unitaryColumns cv s (A * B) = unitaryColumns cv s A * unitaryColumns cv s B := by
  let E : Sq (cv, s) ≃ₐ[ℂ] Mat (s.1 + s.2) :=
    Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv
  exact E.map_mul A B

end BMSZ.Theory.Paper.JAMS.Family
