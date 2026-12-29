import CombUnipotent.Analytic.MatrixRowSpectrum
import CombUnipotent.Analytic.UnitOrbitGeometry
import CombUnipotent.Analytic.SignedMatrixQuotients
import CombUnipotent.Analytic.MatrixGradingChain
import CombUnipotent.Analytic.MatrixDiagonalCriterion

/-! # Which central quotients kill the sign obstruction -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting BMSZ.Orbit BMSZ.Orbit.StringSpace
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem matrix_quotient_rows {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hx : IsNilpotent X) (N :
    Subgroup (Matrix (Fin n) (Fin n) ℂ)ˣ) [N.Normal] (hN : N ≤ Subgroup.center (Matrix (Fin n)
    (Fin n) ℂ)ˣ) (hd : IsDiscrete (N : Set (Matrix (Fin n) (Fin n) ℂ)ˣ)) :
    AnalyticOrbit (quotientData (unitData (Matrix (Fin n) (Fin n) ℂ)) N hN hd) (matrixPrincipal
      n) (adjointOrbit (unitData (Matrix (Fin n) (Fin n) ℂ)) X) ↔ ∃ k : ℕ, chainUniform
      (Matrix.toLin' X) ((-1 : ℂ)^k) ∧ (-1 : (Matrix (Fin n) (Fin n) ℂ)ˣ)^k * ((-1 : (Matrix
      (Fin n) (Fin n) ℂ)ˣ)^(n+1))⁻¹ ∈ N := by
  obtain ⟨h, f, r⟩ := matrix_nilpotent_represented hx
  constructor
  · intro ha
    have hdef := (unit_quotient_neutral N hN hd matrix_principal_generators r).mp ha
    have heven := quotient_orbit_even_source (unitData _) N hN hd matrix_principal_generators ha
    have hweights : EvenWeights h := (unit_orbit_even_spec r).mp heven
    rcases (matrix_even_sign r.1).mp hweights with hu | hu
    · have hk : neutralExp (unitData (Matrix (Fin n) (Fin n) ℂ)) h =
          (-1 : (Matrix (Fin n) (Fin n) ℂ)ˣ) ^ (0 : ℕ) := by
        simpa using hu
      refine ⟨0, (matrix_sign_unit r.1 0).mp hk, ?_⟩
      simpa only [neutralDefect, hk, matrix_principal_unit] using hdef
    · have hk : neutralExp (unitData (Matrix (Fin n) (Fin n) ℂ)) h =
          (-1 : (Matrix (Fin n) (Fin n) ℂ)ˣ) ^ (1 : ℕ) := by
        simpa using hu
      refine ⟨1, (matrix_sign_unit r.1 1).mp hk, ?_⟩
      simpa only [neutralDefect, hk, matrix_principal_unit] using hdef
  · rintro ⟨k, hcu, hmem⟩
    apply (unit_quotient_neutral N hN hd matrix_principal_generators r).mpr
    have hk := (matrix_sign_unit r.1 k).mpr hcu
    simpa only [neutralDefect, hk, matrix_principal_unit] using hmem

theorem matrix_quotient_fixed_sign {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hx : IsNilpotent X) (N
    : Subgroup (Matrix (Fin n) (Fin n) ℂ)ˣ) [N.Normal] (hN : N ≤ Subgroup.center (Matrix (Fin n)
    (Fin n) ℂ)ˣ) (hd : IsDiscrete (N : Set (Matrix (Fin n) (Fin n) ℂ)ˣ)) (k : ℕ) (hk :
    chainUniform (Matrix.toLin' X) ((-1 : ℂ)^k)) :
    AnalyticOrbit (quotientData (unitData (Matrix (Fin n) (Fin n) ℂ)) N hN hd) (matrixPrincipal
      n) (adjointOrbit (unitData (Matrix (Fin n) (Fin n) ℂ)) X) ↔ (-1 : (Matrix (Fin n) (Fin n)
      ℂ)ˣ)^k * ((-1 : (Matrix (Fin n) (Fin n) ℂ)ˣ)^(n+1))⁻¹ ∈ N := by
  obtain ⟨h, f, r⟩ := matrix_nilpotent_represented hx
  rw [unit_quotient_neutral N hN hd matrix_principal_generators r]
  unfold neutralDefect
  rw [(matrix_sign_unit r.1 k).mpr hk, matrix_principal_unit]

theorem matrix_quotient_even_rows {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hx : IsNilpotent X) (N :
    Subgroup (Matrix (Fin n) (Fin n) ℂ)ˣ) [N.Normal] (hN : N ≤ Subgroup.center (Matrix (Fin n)
    (Fin n) ℂ)ˣ) (hd : IsDiscrete (N : Set (Matrix (Fin n) (Fin n) ℂ)ˣ)) (hs : (-1 : (Matrix (Fin
    n) (Fin n) ℂ)ˣ) ∈ N) :
    AnalyticOrbit (quotientData (unitData (Matrix (Fin n) (Fin n) ℂ)) N hN hd) (matrixPrincipal
      n) (adjointOrbit (unitData (Matrix (Fin n) (Fin n) ℂ)) X) ↔ chainUniform (Matrix.toLin' X)
      1 ∨ chainUniform (Matrix.toLin' X) (-1) := by
  obtain ⟨h, f, r⟩ := matrix_nilpotent_represented hx
  rw [matrix_signed_quotient_orbit N hN hd hs, unit_orbit_even_spec r, matrix_sign_even r.1]

theorem matrix_quotient_no_negative {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hx : IsNilpotent X) (N
    : Subgroup (Matrix (Fin n) (Fin n) ℂ)ˣ) [N.Normal] (hN : N ≤ Subgroup.center (Matrix (Fin n)
    (Fin n) ℂ)ˣ) (hd : IsDiscrete (N : Set (Matrix (Fin n) (Fin n) ℂ)ˣ)) (hs : (-1 : (Matrix (Fin
    n) (Fin n) ℂ)ˣ) ∉ N) :
    AnalyticOrbit (quotientData (unitData (Matrix (Fin n) (Fin n) ℂ)) N hN hd) (matrixPrincipal
      n) (adjointOrbit (unitData (Matrix (Fin n) (Fin n) ℂ)) X) ↔ AnalyticOrbit (unitData
      (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n) (adjointOrbit (unitData (Matrix (Fin n)
      (Fin n) ℂ)) X) := by
  obtain ⟨h, f, r⟩ := matrix_nilpotent_represented hx
  constructor
  · intro ha
    have he : EvenWeights h :=
      (unit_orbit_even_spec r).mp
        (quotient_orbit_even_source (unitData _) N hN hd
          matrix_principal_generators ha)
    have hmem :=
      (unit_quotient_neutral N hN hd matrix_principal_generators r).mp ha
    unfold neutralDefect at hmem
    rw [matrix_principal_unit] at hmem
    apply (unit_orbit_neutral_spec matrix_principal_generators r).mpr
    rw [matrix_principal_unit]
    rcases (matrix_even_sign r.1).mp he with hu | hu
    · rcases neg_one_pow_eq_or (Matrix (Fin n) (Fin n) ℂ)ˣ (n + 1) with hp | hp
      · rw [hu, hp]
      · exfalso
        rw [hu, hp] at hmem
        simp only [one_mul] at hmem
        have hmem' := N.inv_mem hmem
        exact hs (by simpa using hmem')
    · rcases neg_one_pow_eq_or (Matrix (Fin n) (Fin n) ℂ)ˣ (n + 1) with hp | hp
      · exfalso
        rw [hu, hp] at hmem
        exact hs (by simpa using hmem)
      · rw [hu, hp]
  · intro hb
    exact quotient_orbit_lifts (unitData _) N hN hd hb

theorem matrix_quotient_sign_obstruction {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hx : IsNilpotent
    X) (N : Subgroup (Matrix (Fin n) (Fin n) ℂ)ˣ) [N.Normal] (hN : N ≤ Subgroup.center (Matrix
    (Fin n) (Fin n) ℂ)ˣ) (hd : IsDiscrete (N : Set (Matrix (Fin n) (Fin n) ℂ)ˣ)) (he : EvenOrbit
    (unitData (Matrix (Fin n) (Fin n) ℂ)) (adjointOrbit (unitData (Matrix (Fin n) (Fin n) ℂ)) X))
    (ha : ¬ AnalyticOrbit (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n) (adjointOrbit
    (unitData (Matrix (Fin n) (Fin n) ℂ)) X)) :
    AnalyticOrbit (quotientData (unitData (Matrix (Fin n) (Fin n) ℂ)) N hN hd) (matrixPrincipal
      n) (adjointOrbit (unitData (Matrix (Fin n) (Fin n) ℂ)) X) ↔ (-1 : (Matrix (Fin n) (Fin n)
      ℂ)ˣ) ∈ N := by
  obtain ⟨h, f, r⟩ := matrix_nilpotent_represented hx
  have hs : neutralExp (unitData (Matrix (Fin n) (Fin n) ℂ)) h = 1 ∨
      neutralExp (unitData (Matrix (Fin n) (Fin n) ℂ)) h = -1 :=
    (matrix_even_sign r.1).mp ((unit_orbit_even_spec r).mp he)
  have hne : neutralExp (unitData (Matrix (Fin n) (Fin n) ℂ)) h ≠
      neutralExp (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixPrincipal n) := by
    intro hEq
    exact ha ((unit_orbit_neutral_spec matrix_principal_generators r).mpr hEq)
  rw [matrix_principal_unit] at hne
  have hdef : neutralDefect (unitData (Matrix (Fin n) (Fin n) ℂ))
      (matrixPrincipal n) h = (-1 : (Matrix (Fin n) (Fin n) ℂ)ˣ) := by
    rcases hs with hs | hs <;>
      rcases neg_one_pow_eq_or ((Matrix (Fin n) (Fin n) ℂ)ˣ) (n + 1) with hq | hq
    · exfalso
      apply hne
      rw [hs, hq]
    · simp [neutralDefect, hs, matrix_principal_unit, hq]
    · simp [neutralDefect, hs, matrix_principal_unit, hq]
    · exfalso
      apply hne
      rw [hs, hq]
  rw [unit_quotient_neutral N hN hd matrix_principal_generators r, hdef]

theorem matrix_quotient_sign_rank {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hx : IsNilpotent X) (N :
    Subgroup (Matrix (Fin n) (Fin n) ℂ)ˣ) [N.Normal] (hN : N ≤ Subgroup.center (Matrix (Fin n)
    (Fin n) ℂ)ˣ) (hd : IsDiscrete (N : Set (Matrix (Fin n) (Fin n) ℂ)ˣ)) (k : ℕ) (hk : ∀ i, 2 *
    matrixPowerRank X (i+1) < matrixPowerRank X i + matrixPowerRank X (i+2) → (-1 : ℂ)^i = (-1 :
    ℂ)^k) :
    AnalyticOrbit (quotientData (unitData (Matrix (Fin n) (Fin n) ℂ)) N hN hd) (matrixPrincipal
      n) (adjointOrbit (unitData (Matrix (Fin n) (Fin n) ℂ)) X) ↔ (-1 : (Matrix (Fin n) (Fin n)
      ℂ)ˣ)^k * ((-1 : (Matrix (Fin n) (Fin n) ℂ)ˣ)^(n+1))⁻¹ ∈ N := by
  obtain ⟨h, f, r⟩ := matrix_nilpotent_represented hx
  have he : neutralExp (unitData (Matrix (Fin n) (Fin n) ℂ)) h =
      (-1 : (Matrix (Fin n) (Fin n) ℂ)ˣ) ^ k :=
    (matrix_sign_single_rank r.1 k).mpr hk
  rw [unit_quotient_neutral N hN hd matrix_principal_generators r]
  unfold neutralDefect
  rw [he, matrix_principal_unit]

end BMSZ.Counting.Analytic
