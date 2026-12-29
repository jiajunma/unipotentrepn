import CombUnipotent.Analytic.MatrixPrincipalString
import CombUnipotent.Analytic.ChainTriples
import CombUnipotent.Analytic.ChainCyclic
import CombUnipotent.Analytic.ChainMinimum
import CombUnipotent.Analytic.MatrixChainBridge

/-! # Principal brackets, kernel and cyclic basis -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting BMSZ.Orbit BMSZ.Orbit.StringSpace
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem matrix_string_triple (n : ℕ) :
    Triple (matrixPrincipal n) (matrixRaising n) (matrixLowering n) := by
  cases n with
  | zero => exact matrix_string_empty
  | succ n =>
      have h0 :
          (@lieEquivMatrix' ℂ _ (Fin (n + 1)) _ _)
              (neutral (V := ℂ) n) = matrixPrincipal (n + 1) := by
        change LinearMap.toMatrix' (neutral (V := ℂ) n) = matrixPrincipal (n + 1)
        apply Matrix.toLin'.injective
        simp [matrix_string_neutral n]
      have h1 :
          (@lieEquivMatrix' ℂ _ (Fin (n + 1)) _ _) (shift (V := ℂ) n) =
            matrixRaising (n + 1) := rfl
      have h2 :
          (@lieEquivMatrix' ℂ _ (Fin (n + 1)) _ _) (lowering (V := ℂ) n) =
            matrixLowering (n + 1) := rfl
      have t := chain_triple_lie_map (@lieEquivMatrix' ℂ _ (Fin (n + 1)) _ _)
        (StringSpace.triple (V := ℂ) n)
      rw [← h0, ← h1, ← h2]
      exact t

theorem matrix_string_kernel (n : ℕ) :
    finrank ℂ (ker (Matrix.toLin' (matrixRaising n))) = min n 1 := by
  cases n with
  | zero => simpa using matrix_string_empty_kernel
  | succ n =>
      have h : Matrix.toLin' (matrixRaising (n + 1)) = shift (V := ℂ) n := by
        simp [matrixRaising]
      rw [h, chain_shift_kernel_dimension]
      omega

theorem matrix_string_kernel_line (n : ℕ) :
    ker (Matrix.toLin' (matrixRaising (n+1))) = LinearMap.range (slot (0 : Fin (n+1)) (V := ℂ))
      := by
  rw [matrixRaising]
  simpa using (chain_shift_kernel_range (V := ℂ) n)

theorem matrix_string_range_hyperplane (n : ℕ) (x : Fin (n+1) → ℂ) :
    x ∈ LinearMap.range (Matrix.toLin' (matrixRaising (n+1))) ↔ x (Fin.last n) = 0 := by
  have h : Matrix.toLin' (matrixRaising (n + 1)) = shift (V := ℂ) n := by
    rw [matrixRaising]
    simp
  rw [h]
  exact chain_shift_range_last n x

theorem matrix_string_cyclic_step (n : ℕ) (i : Fin n) (z : ℂ) :
    Matrix.toLin' (matrixRaising (n+1)) (slot i.succ z) = slot i.castSucc z := by
  have h : Matrix.toLin' (matrixRaising (n + 1)) = shift (V := ℂ) n := by
    rw [matrixRaising]
    simp
  rw [h]
  exact StringSpace.lower i z

theorem matrix_string_endpoint (n : ℕ) (i : Fin (n+1)) (z : ℂ) :
    Matrix.toLin' (matrixRaising (n+1) ^ i.val) (slot i z) = slot 0 z := by
  have hA : Matrix.toLin' (matrixRaising (n + 1)) = shift (V := ℂ) n := by
    rw [matrixRaising]
    simp
  change (Matrix.toLinAlgEquiv' (matrixRaising (n + 1) ^ i.val)) (slot i z) = slot 0 z
  rw [map_pow]
  change ((Matrix.toLin' (matrixRaising (n + 1))) ^ i.val) (slot i z) = slot 0 z
  rw [hA]
  exact StringSpace.endpoint (n := n) z i.val (Nat.le_of_lt_succ i.isLt)

theorem matrix_string_ranks (n : ℕ) (k : ℕ) :
    matrixPowerRank (matrixRaising n) k = n - k := by
  cases n with
  | zero =>
      simp only [matrixPowerRank, BMSZ.Orbit.powerRank, Nat.zero_sub]
      apply Nat.eq_zero_of_le_zero
      refine le_trans (Submodule.finrank_le _) ?_
      simp [finrank_pi]
  | succ n =>
      have hT : Matrix.toLin' (matrixRaising (n + 1)) = shift (V := ℂ) n := by
        rw [matrixRaising]
        simp
      have hn : IsNilpotent (shift (V := ℂ) n) :=
        chain_raising_nilpotent (StringSpace.triple (V := ℂ) n)
      have hk : finrank ℂ (LinearMap.ker (shift (V := ℂ) n)) ≤ 1 := by
        simp [chain_shift_kernel_dimension]
      simp only [matrixPowerRank]
      rw [hT]
      simpa [finrank_pi] using (chain_maximal_rank hn hk k)

end BMSZ.Counting.Analytic
