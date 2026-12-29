import CombUnipotent.Analytic.MatrixFixDimension
import CombUnipotent.Analytic.MatrixGradingChain

/-! # The principal orbit of a full matrix algebra in every dimension -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Counting BMSZ.Orbit BMSZ.Orbit.StringSpace
open Module LinearMap LieModule
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem matrix_minimal_dimension {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hx : IsNilpotent X) :
    MinimalCentralizer X ↔ finrank ℂ (lieFix X) = n := by
  constructor
  · intro hm
    have hupper := hm (matrixPrincipal n) (matrixRaising n) (matrixLowering n) (matrix_string_triple n)
    rw [matrix_string_minimum] at hupper
    have hlower := matrix_fix_minimum hx
    rw [Fintype.card_fin] at hlower
    exact le_antisymm hupper hlower
  · intro hdim
    apply matrix_minimal_of_kernel hx
    apply (matrix_fix_kernel hx).mp
    rw [Fintype.card_fin]
    exact hdim

theorem matrix_minimal_kernel {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hx : IsNilpotent X) :
    MinimalCentralizer X ↔ finrank ℂ (ker (Matrix.toLin' X)) ≤ 1 := by
  constructor
  · intro hm
    have hbound := hm (matrixPrincipal n) (matrixRaising n) (matrixLowering n) (matrix_string_triple n)
    rw [matrix_string_minimum] at hbound
    have hmin : n ≤ finrank ℂ (lieFix X) := by
      simpa only [Fintype.card_fin] using (matrix_fix_minimum hx)
    apply (matrix_fix_kernel hx).mp
    rw [Fintype.card_fin]
    exact le_antisymm hbound hmin
  · intro hk
    exact matrix_minimal_of_kernel hx hk

theorem matrix_minimal_longest {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hx : IsNilpotent X) (hp : 0
    < n) :
    MinimalCentralizer X ↔ X ^ (n - 1) ≠ 0 := by
  constructor
  · intro hm
    have hle := hm (matrixPrincipal n) (matrixRaising n) (matrixLowering n)
      (matrix_string_triple n)
    rw [matrix_string_minimum] at hle
    have heq : finrank ℂ (lieFix X) = Fintype.card (Fin n) := by
      apply le_antisymm
      · simpa using hle
      · exact matrix_fix_minimum hx
    have hk : finrank ℂ (ker (Matrix.toLin' X)) ≤ 1 :=
      (matrix_fix_kernel hx).mp heq
    have hpow : X ^ (Fintype.card (Fin n) - 1) ≠ 0 :=
      (matrix_chain_long_power hx (by simpa using hp)).mpr hk
    simpa using hpow
  · intro hpow
    apply matrix_minimal_of_kernel hx
    have hpow' : X ^ (Fintype.card (Fin n) - 1) ≠ 0 := by
      simpa using hpow
    exact (matrix_chain_long_power hx (by simpa using hp)).mp hpow'

theorem matrix_reference_orbit {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hx : IsNilpotent X) :
    MinimalCentralizer X ↔ X ∈ adjointOrbit (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixRaising
      n) := by
  rw [matrix_one_string_test hx]
  constructor
  · intro hm
    have hb := hm (matrixPrincipal n) (matrixRaising n) (matrixLowering n) (matrix_string_triple n)
    rw [matrix_string_minimum] at hb
    apply (matrix_fix_kernel hx).mp
    rw [Fintype.card_fin]
    have hmin : n ≤ finrank ℂ (lieFix X) := by
      simpa using (matrix_fix_minimum (X := X) hx)
    exact le_antisymm hb hmin
  · intro hk
    exact matrix_minimal_of_kernel hx hk

theorem matrix_minimal_ranks {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hx : IsNilpotent X) :
    MinimalCentralizer X ↔ ∀ k, matrixPowerRank X k = n - k := by
  constructor
  · intro hm
    have hupper : finrank ℂ (lieFix X) ≤ n := by
      have h := hm (matrixPrincipal n) (matrixRaising n) (matrixLowering n)
        (matrix_string_triple n)
      rw [matrix_string_minimum] at h
      exact h
    have hmin : n ≤ finrank ℂ (lieFix X) := by
      simpa only [Fintype.card_fin] using (matrix_fix_minimum (X := X) hx)
    have hfix : finrank ℂ (lieFix X) = Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      exact le_antisymm hupper hmin
    have hk : finrank ℂ (ker (Matrix.toLin' X)) ≤ 1 :=
      (matrix_fix_kernel (X := X) hx).mp hfix
    exact (matrix_principal_power_profile (X := X)).mp
      ((matrix_one_string_test (n := n) (X := X) hx).mpr hk)
  · intro hp
    have horbit := (matrix_principal_power_profile (X := X)).mpr hp
    have hk := (matrix_one_string_test (n := n) (X := X) hx).mp horbit
    exact matrix_minimal_of_kernel (X := X) hx hk

theorem matrix_principal_witness (n : ℕ) :
    PrincipalWitness (matrixPrincipal n) (matrixRaising n) (matrixLowering n) := by
  refine ⟨matrix_string_triple n, matrix_principal_generators, ?_⟩
  apply matrix_minimal_of_kernel (matrix_chain_nilpotent (matrix_string_triple n))
  rw [matrix_string_kernel]
  exact min_le_right _ _

theorem matrix_unique_principal (n : ℕ) :
    UniquePrincipal (unitData (Matrix (Fin n) (Fin n) ℂ)) := by
  have hprof : ∀ X : Matrix (Fin n) (Fin n) ℂ, IsNilpotent X →
      MinimalCentralizer X → ∀ k, matrixPowerRank X k = n - k := by
    intro X hx hm
    have hup := hm (matrixPrincipal n) (matrixRaising n) (matrixLowering n)
      (matrix_string_triple n)
    rw [matrix_string_minimum] at hup
    have hlow : n ≤ finrank ℂ (lieFix X) := by
      simpa only [Fintype.card_fin] using (matrix_fix_minimum hx)
    have heq : finrank ℂ (lieFix X) = Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      exact le_antisymm hup hlow
    have hk : finrank ℂ (ker (Matrix.toLin' X)) ≤ 1 :=
      (matrix_fix_kernel hx).mp heq
    have hmem : X ∈ adjointOrbit (unitData (Matrix (Fin n) (Fin n) ℂ))
        (matrixRaising n) := (matrix_one_string_test hx).mpr hk
    exact (matrix_principal_power_profile (n := n) (X := X)).mp hmem
  intro p u v q x y t s hminu hminx
  have huprof : ∀ k, matrixPowerRank u k = n - k :=
    hprof u (matrix_chain_nilpotent t) hminu
  have hxprof : ∀ k, matrixPowerRank x k = n - k :=
    hprof x (matrix_chain_nilpotent s) hminx
  refine (matrix_orbit_profile_iff (matrix_chain_nilpotent t)).mpr ?_
  intro k
  exact (hxprof k).trans (huprof k).symm

theorem matrix_minimal_joint {n : ℕ} {h e f : Matrix (Fin n) (Fin n) ℂ} (t : Triple h e f) (hm :
    MinimalCentralizer e) :
    ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ, e = unitAdj (Matrix (Fin n) (Fin n) ℂ) g (matrixRaising
      n) ∧ h = unitAdj (Matrix (Fin n) (Fin n) ℂ) g (matrixPrincipal n) := by
  have hx : IsNilpotent e := matrix_chain_nilpotent t
  have hup : finrank ℂ (lieFix e) ≤ n := by
    have h := hm (matrixPrincipal n) (matrixRaising n) (matrixLowering n)
      (matrix_string_triple n)
    rw [matrix_string_minimum] at h
    exact h
  have hlow : n ≤ finrank ℂ (lieFix e) := by
    have h := matrix_fix_minimum hx
    rw [Fintype.card_fin] at h
    exact h
  have hk : finrank ℂ (ker (Matrix.toLin' e)) ≤ 1 := by
    apply (matrix_fix_kernel hx).mp
    rw [Fintype.card_fin]
    exact le_antisymm hup hlow
  have he : e ∈ adjointOrbit (unitData (Matrix (Fin n) (Fin n) ℂ)) (matrixRaising n) :=
    (matrix_one_string_test hx).mpr hk
  have hr : ∀ k, matrixPowerRank (matrixRaising n) k = matrixPowerRank e k := by
    intro k
    exact (matrix_string_ranks n k).trans
      ((matrix_principal_power_profile.mp he) k).symm
  exact matrix_neutral_pair_conjugate (matrix_string_triple n) t hr

end BMSZ.Counting.Analytic
