import CombUnipotent.Analytic.MatrixChainBridge
import CombUnipotent.Analytic.ChainTriples
import CombUnipotent.Analytic.MatrixRaising
import CombUnipotent.Analytic.ChainMinimum

/-! # Commutator spectrum on the powers of a raising matrix -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting BMSZ.Orbit BMSZ.Orbit.StringSpace
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem matrix_chain_difference_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι] {h e f : Matrix ι
    ι ℂ} (t : Triple h e f) (k : ℕ) :
    ⁅h, e ^ k⁆ = ((k : ℂ) * 2) • e ^ k := by
  let L := (@lieEquivMatrix' ℂ _ ι _ _).symm
  let A := (Matrix.toLinAlgEquiv' : Matrix ι ι ℂ ≃ₐ[ℂ] Module.End ℂ (ι → ℂ))
  have s := chain_triple_lie_map L t
  apply A.injective
  change A (h * e ^ k - e ^ k * h) = A (((k : ℂ) * 2) • e ^ k)
  rw [map_sub, map_mul, map_mul, map_smul, map_pow]
  apply LinearMap.ext
  intro x
  exact chain_power_weights s k x

end BMSZ.Counting.Analytic
