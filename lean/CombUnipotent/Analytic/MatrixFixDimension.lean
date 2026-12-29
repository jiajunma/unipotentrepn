import CombUnipotent.Analytic.ChainBoundary
import CombUnipotent.Analytic.ChainCentralizer
import CombUnipotent.Analytic.MatrixCompletion
import CombUnipotent.Analytic.MatrixOrbitProfile
import CombUnipotent.Analytic.PrincipalWitness

/-! # The dimension of the Lie centralizer and the standard minimum -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting BMSZ.Orbit BMSZ.Orbit.StringSpace
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem matrix_fix_kernel {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ} (hn :
    IsNilpotent X) :
    finrank ℂ (lieFix X) = Fintype.card ι ↔ finrank ℂ (ker (Matrix.toLin' X)) ≤ 1 := by
  have hn' : IsNilpotent (Matrix.toLin' X) := (matrix_chain_nilpotent_iff X).mpr hn
  have hd : finrank ℂ (ι → ℂ) = Fintype.card ι := by
    simpa using (Module.finrank_pi (R := ℂ) (ι := ι))
  rw [matrix_chain_fix_dimension X, ← hd]
  exact chain_centralizer_kernel hn'

theorem matrix_fix_cap {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ} (hn :
    IsNilpotent X) :
    finrank ℂ (lieFix X) ≤ Fintype.card ι * finrank ℂ (ker (Matrix.toLin' X)) := by
  rw [matrix_chain_fix_dimension X]
  have hn' : IsNilpotent (Matrix.toLin' X) := (matrix_chain_nilpotent_iff X).mpr hn
  have h := chain_centralizer_upper hn'
  have hd : finrank ℂ (ι → ℂ) = Fintype.card ι := by
    simp [Module.finrank_pi]
  rw [hd] at h
  exact h

theorem matrix_string_minimum (n : ℕ) :
    finrank ℂ (lieFix (matrixRaising n)) = n := by
  have ht : IsNilpotent (Matrix.toLin' (matrixRaising n)) :=
    (matrix_chain_nilpotent_iff _).mpr (matrix_chain_nilpotent (matrix_string_triple n))
  have hker : finrank ℂ (ker (Matrix.toLin' (matrixRaising n))) ≤ 1 := by
    rw [matrix_string_kernel]
    exact min_le_right n 1
  rw [matrix_chain_fix_dimension, (chain_centralizer_kernel ht).mpr hker]
  simp

theorem matrix_minimal_of_kernel {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ} (hn :
    IsNilpotent X) (hk : finrank ℂ (ker (Matrix.toLin' X)) ≤ 1) :
    MinimalCentralizer X := by
  intro h e f t
  rw [matrix_chain_fix_dimension X, matrix_chain_fix_dimension e]
  have hXnil : IsNilpotent (Matrix.toLin' X) := (matrix_chain_nilpotent_iff X).mpr hn
  have henil : IsNilpotent (Matrix.toLin' e) :=
    (matrix_chain_nilpotent_iff e).mpr (matrix_chain_nilpotent t)
  rw [(chain_centralizer_kernel hXnil).mpr hk]
  exact (chain_centralizer_minimum henil).1

theorem matrix_fix_columns {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ} (hn :
    IsNilpotent X) :
    finrank ℂ (lieFix X) = ∑ i ∈ Finset.range (Fintype.card ι), column (Matrix.toLin' X) i ^ 2
      := by
  rw [matrix_chain_fix_dimension X]
  have hn' := (matrix_chain_nilpotent_iff X).mpr hn
  have hd : finrank ℂ (ι → ℂ) = Fintype.card ι := by
    simp [Module.finrank_pi]
  have h := chain_centralizer_square (chain_vanish_at_dimension hn')
  rw [hd] at h
  exact h

theorem matrix_fix_minimum {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ} (hn :
    IsNilpotent X) :
    Fintype.card ι ≤ finrank ℂ (lieFix X) := by
  rw [matrix_chain_fix_dimension X]
  have hn' := (matrix_chain_nilpotent_iff X).mpr hn
  have hd : finrank ℂ (ι → ℂ) = Fintype.card ι := by
    simp [Module.finrank_pi]
  have h := (chain_centralizer_minimum hn').1
  rw [hd] at h
  exact h

theorem matrix_fix_gap {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ} (hn :
    IsNilpotent X) (hk : 1 < finrank ℂ (ker (Matrix.toLin' X))) :
    Fintype.card ι + 2 ≤ finrank ℂ (lieFix X) := by
  rw [matrix_chain_fix_dimension X]
  have hn' := (matrix_chain_nilpotent_iff X).mpr hn
  have hd : finrank ℂ (ι → ℂ) = Fintype.card ι := by
    simp [Module.finrank_pi]
  have h := chain_centralizer_gap hn' hk
  rw [hd] at h
  exact h

theorem matrix_fix_parity {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ} (hn :
    IsNilpotent X) :
    finrank ℂ (lieFix X) % 2 = (Fintype.card ι) % 2 := by
  rw [matrix_chain_fix_dimension X]
  have hn' := (matrix_chain_nilpotent_iff X).mpr hn
  have hd : finrank ℂ (ι → ℂ) = Fintype.card ι := by
    simp [Module.finrank_pi]
  have h := chain_centralizer_parity hn'
  rw [hd] at h
  exact h

end BMSZ.Counting.Analytic
