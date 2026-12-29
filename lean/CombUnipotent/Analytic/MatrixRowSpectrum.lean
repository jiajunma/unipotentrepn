import CombUnipotent.Analytic.MatrixSignForm
import CombUnipotent.Analytic.ChainSignSpectrum
import CombUnipotent.Analytic.ChainRowParity
import CombUnipotent.Analytic.MatrixEvenSigns

/-! # Sign multiplicities and scalar tests without a chosen grading -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting BMSZ.Orbit BMSZ.Orbit.StringSpace
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Orbit.Jordan

theorem matrix_sign_subspace {ι : Type*} [Fintype ι] [DecidableEq ι] {h e f : Matrix ι ι ℂ} (t :
    Triple h e f) {H : ℕ → Submodule ℂ (ι → ℂ)} (hh : ∀ i, Jordan.Head (Matrix.toLin' e) i (H i))
    {m : ℕ} (ht : (Matrix.toLin' e) ^ m = 0) :
    ∃ A : ChainSpace H m ≃ₗ[ℂ] (ι → ℂ), (∀ v, (Matrix.toLin' e) (A v) = A (chainShift H m v)) ∧
      ∀ s : ℂ, (LinearMap.range (chainSliceIn H m s)).map A.toLinearMap = (Module.End.eigenspace
      (Matrix.toLin' (neutralExp (unitData (Matrix ι ι ℂ)) h).val) s) := by
  obtain ⟨A, hA, hsign⟩ := matrix_sign_coordinates t hh ht
  refine ⟨A, hA, ?_⟩
  intro s
  rw [chain_sign_eigen_range]
  exact chain_eigenspace_transport A hsign s

theorem matrix_sign_dimension {ι : Type*} [Fintype ι] [DecidableEq ι] {h e f : Matrix ι ι ℂ} (t :
    Triple h e f) (s : ℂ) :
    finrank ℂ (Module.End.eigenspace (Matrix.toLin' (neutralExp (unitData (Matrix ι ι ℂ))
      h).val) s) = chainSignSize (Matrix.toLin' e) s := by
  have hn := (matrix_chain_nilpotent_iff e).mpr (matrix_chain_nilpotent t)
  have ht := chain_vanish_at_dimension hn
  choose H hh using fun i => Jordan.exists_head (Matrix.toLin' e) i
  obtain ⟨A, hA, hsign⟩ := matrix_sign_coordinates t hh ht
  calc
    finrank ℂ (Module.End.eigenspace (Matrix.toLin' (neutralExp (unitData (Matrix ι ι ℂ)) h).val) s) =
        finrank ℂ (Module.End.eigenspace (chainSign H (finrank ℂ (ι → ℂ))) s) :=
      chain_eigenspace_conjugate_dimension A hsign s
    _ = finrank ℂ (LinearMap.range (chainSliceIn H (finrank ℂ (ι → ℂ)) s)) := by
      rw [← chain_sign_eigen_range]
    _ = finrank ℂ (∀ i : Fin (finrank ℂ (ι → ℂ)), chainSlice H i.val s) := by
      rw [LinearMap.finrank_range_of_inj (chain_slice_injective H _ s)]
    _ = chainSignSize (Matrix.toLin' e) s := chain_slice_count hh ht s

theorem matrix_sign_scalar {ι : Type*} [Fintype ι] [DecidableEq ι] {h e f : Matrix ι ι ℂ} (t :
    Triple h e f) (s : ℂ) :
    (neutralExp (unitData (Matrix ι ι ℂ)) h).val = Matrix.scalar ι s ↔ chainUniform
      (Matrix.toLin' e) s := by
  have hn : IsNilpotent (Matrix.toLin' e) :=
    (matrix_chain_nilpotent_iff e).mpr (matrix_chain_nilpotent t)
  have ht : (Matrix.toLin' e) ^ finrank ℂ (ι → ℂ) = 0 :=
    chain_vanish_at_dimension hn
  choose H hh using Jordan.exists_head (Matrix.toLin' e)
  obtain ⟨A, hA, hsign⟩ := matrix_sign_coordinates t hh ht
  rw [matrix_phase_scalar_action]
  exact chain_uniform_transport hh ht A
    (Matrix.toLin' (neutralExp (unitData (Matrix ι ι ℂ)) h).val) hsign s

theorem matrix_sign_unit {ι : Type*} [Fintype ι] [DecidableEq ι] {h e f : Matrix ι ι ℂ} (t :
    Triple h e f) (k : ℕ) :
    (neutralExp (unitData (Matrix ι ι ℂ)) h) = (-1)^k ↔ chainUniform (Matrix.toLin' e) ((-1 :
      ℂ)^k) := by
  have hn : IsNilpotent (Matrix.toLin' e) :=
    (matrix_chain_nilpotent_iff e).mpr (matrix_chain_nilpotent t)
  have ht : (Matrix.toLin' e) ^ finrank ℂ (ι → ℂ) = 0 :=
    chain_vanish_at_dimension hn
  choose H hh using (fun i => Jordan.exists_head (Matrix.toLin' e) i)
  obtain ⟨A, hA, hsign⟩ := matrix_sign_coordinates t hh ht
  rw [matrix_phase_unit_sign]
  exact chain_uniform_transport hh ht A
    (Matrix.toLin' (neutralExp (unitData (Matrix ι ι ℂ)) h).val) hsign ((-1 : ℂ) ^ k)

theorem matrix_sign_single_rank {ι : Type*} [Fintype ι] [DecidableEq ι] {h e f : Matrix ι ι ℂ} (t
    : Triple h e f) (k : ℕ) :
    (neutralExp (unitData (Matrix ι ι ℂ)) h) = (-1)^k ↔ ∀ i, 2 * powerRank (Matrix.toLin' e)
      (i+1) < powerRank (Matrix.toLin' e) i + powerRank (Matrix.toLin' e) (i+2) → (-1 : ℂ)^i =
      (-1 : ℂ)^k := by
  have hn : IsNilpotent (Matrix.toLin' e) :=
    (matrix_chain_nilpotent_iff e).mpr (matrix_chain_nilpotent t)
  have ht : (Matrix.toLin' e) ^ finrank ℂ (ι → ℂ) = 0 :=
    chain_vanish_at_dimension hn
  choose H hh using Jordan.exists_head (Matrix.toLin' e)
  obtain ⟨A, hA, hsign⟩ := matrix_sign_coordinates t hh ht
  exact
    (matrix_phase_unit_sign (neutralExp (unitData (Matrix ι ι ℂ)) h) k).trans
      ((chain_uniform_transport hh ht A
        (Matrix.toLin' (neutralExp (unitData (Matrix ι ι ℂ)) h).val)
        hsign ((-1 : ℂ) ^ k)).trans
        (chain_uniform_rank_test (Matrix.toLin' e) ((-1 : ℂ) ^ k)))

theorem matrix_sign_even {ι : Type*} [Fintype ι] [DecidableEq ι] {h e f : Matrix ι ι ℂ} (t :
    Triple h e f) :
    EvenWeights h ↔ chainUniform (Matrix.toLin' e) 1 ∨ chainUniform (Matrix.toLin' e) (-1) := by
  classical
  have hn := (matrix_chain_nilpotent_iff e).mpr (matrix_chain_nilpotent t)
  have ht := chain_vanish_at_dimension hn
  choose H hh using Jordan.exists_head (Matrix.toLin' e)
  obtain ⟨A, hA, hsign⟩ := matrix_sign_coordinates t hh ht
  rw [matrix_even_sign t]
  have hk : ∀ k : ℕ,
      neutralExp (unitData (Matrix ι ι ℂ)) h = (-1)^k ↔
        chainUniform (Matrix.toLin' e) ((-1 : ℂ)^k) := by
    intro k
    rw [matrix_phase_unit_sign]
    exact chain_uniform_transport hh ht A
      (Matrix.toLin' (neutralExp (unitData (Matrix ι ι ℂ)) h).val) hsign _
  simpa only [pow_zero, pow_one] using or_congr (hk 0) (hk 1)

end BMSZ.Counting.Analytic
