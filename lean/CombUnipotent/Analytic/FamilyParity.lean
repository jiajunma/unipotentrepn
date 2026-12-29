import CombUnipotent.Analytic.FamilyGeometry
import CombUnipotent.Analytic.FamilyCoordinates
import CombUnipotent.Analytic.FamilySupported
import CombUnipotent.Analytic.MatrixFixDimension

/-! # Parity of the centralizer dimension in a product -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem family_fix_parity {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {x : FamilyAlgebra
    n} (hx : ∀ i, IsNilpotent (x i)) :
    finrank ℂ (lieFix x) % 2 = (∑ i, n i) % 2 := by
  rw [family_fix_dimension]
  have hi (i : ι) : finrank ℂ (lieFix (x i)) ≡ n i [MOD 2] := by
    simpa only [Nat.ModEq, Fintype.card_fin] using matrix_fix_parity (hx i)
  have hs (s : Finset ι) :
      (∑ j ∈ s, finrank ℂ (lieFix (x j))) ≡ (∑ j ∈ s, n j) [MOD 2] := by
    induction s using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert i s his ih =>
      rw [Finset.sum_insert his, Finset.sum_insert his]
      exact (hi i).add ih
  exact hs Finset.univ

end BMSZ.Counting.Analytic
