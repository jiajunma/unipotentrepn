import CombUnipotent.Theory.JAMSDefiningColumns

/-! # Solvable trace vanishing and the original upper triangular coordinates -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Cartan Module
open BMSZ.Counting.Continuation.AV

theorem defining_injective (f : Family) (n : ℕ) :
    Function.Injective (definingColumns f n) := by
  intro x y h
  apply Subtype.ext
  apply (Matrix.toLinAlgEquiv (Pi.basisFun ℂ (Fin n))).injective
  exact h

theorem defining_triangular {f : Family} {n : ℕ} (x : f.Lie n) :
    definingColumns f n x ∈ triangular (Pi.basisFun ℂ (Fin n)) (Equiv.refl _) ↔ x ∈ matrixUpper
      f n := by
  rw [mem_triangular]
  have h : LinearMap.toMatrix (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n))
      (definingColumns f n x) = x.val := by
    exact LinearMap.toMatrixAlgEquiv_toLinAlgEquiv (Pi.basisFun ℂ (Fin n)) x.val
  simp only [entry_matrix, h, Equiv.refl_apply]
  change (∀ i j, j < i → x.val i j = 0) ↔
    ∀ i j, j < i → x.val i j = 0
  exact Iff.rfl

theorem defining_trace_mul {f : Family} {n : ℕ} (x y : f.Lie n) :
    LinearMap.trace ℂ (Fin n → ℂ) (definingColumns f n x * definingColumns f n y) = (x.val *
      y.val).trace := by
  change LinearMap.trace ℂ (Fin n → ℂ)
    (Matrix.toLinAlgEquiv (Pi.basisFun ℂ (Fin n)) x.val *
      Matrix.toLinAlgEquiv (Pi.basisFun ℂ (Fin n)) y.val) = (x.val * y.val).trace
  rw [← map_mul]
  exact Matrix.trace_toLin_eq (x.val * y.val) (Pi.basisFun ℂ (Fin n))

theorem solvable_column_trace {f : Family} {n : ℕ} (C : LieSubalgebra ℂ (f.Lie n))
    [LieAlgebra.IsSolvable C] (x y z : C) :
    LinearMap.trace ℂ (Fin n → ℂ) (definingColumns f n x.val * definingColumns f n
      ⁅y.val,z.val⁆) = 0 := by
  let r := (definingColumns f n).comp C.incl
  letI := LieRingModule.compLieHom (Fin n → ℂ) r
  letI := LieModule.compLieHom (Fin n → ℂ) r
  exact trace_commutator_zero C (Fin n → ℂ) x y z

end BMSZ.Theory.Paper.JAMS.Family
