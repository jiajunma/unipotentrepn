import CombUnipotent.Fock.CovariantSignature
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Instances.Matrix

/-! # The Gram and phase equations for a definite signature -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.CompactRow
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature Matrix
open scoped ComplexConjugate

theorem positive_columns {g : GroupLabel} (A : Sq g)
    (h : ∀ v w : V g, (∑ k, conj ((A *ᵥ w) k) * (A *ᵥ v) k) = ∑ k, conj (w k) * v k) :
    A ∈ Matrix.unitaryGroup (Axis g) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  apply Matrix.ext
  intro i j
  have hc := h (Pi.single j (1 : ℂ) : V g) (Pi.single i (1 : ℂ) : V g)
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hc
  rw [Matrix.mul_apply, Matrix.star_eq_conjTranspose]
  simp only [Matrix.conjTranspose_apply, Complex.star_def]
  refine hc.trans ?_
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · simp [Matrix.one_apply, Pi.single_apply, hij]
    · simp [Matrix.one_apply, Pi.single_apply, hij, Ne.symm hij]
  · intro k _ hki
    simp [Pi.single_apply, hki, Ne.symm hki]
  · simp

end BMSZ.Theory.Paper.JAMS.CompactRow
