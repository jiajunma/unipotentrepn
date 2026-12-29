import CombUnipotent.Symmetric.MarkedExchangeModel
import CombUnipotent.Symmetric.MarkedPlaneTangent
import CombUnipotent.Symmetric.MarkedPlaneFrames
import CombUnipotent.Symmetric.MarkedHermitianSigns

/-! # Basis calculations for a pair of opposite root spaces -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ BMSZ.Orbit BMSZ.Counting BMSZ.Counting.Standard BMSZ.Counting.Symmetric
open BMSZ.Counting.Symmetric.Marked BMSZ.Counting.Symmetric.Marked.Cartan
open scoped ComplexConjugate
attribute [local instance 100] LieRing.ofAssociativeRing

theorem exchange_first {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ} (B : Basis (Fin n) ℂ V)
    {i j : Fin n} (hij : i ≠ j) :
    (matrixUnit B i j + matrixUnit B j i) (B i) = B j := by
  simp [LinearMap.add_apply, matrixUnit_apply, hij, hij.symm]

theorem exchange_outside {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (B : Basis (Fin n) ℂ V) {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) :
    (matrixUnit B i j + matrixUnit B j i) (B k) = 0 := by
  rw [LinearMap.add_apply, matrixUnit_apply, matrixUnit_apply]
  simp [B.repr_self, Finsupp.single_apply, hki, hkj, hki.symm, hkj.symm]

theorem exchange_eigenvector {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (B : Basis (Fin n) ℂ V) {i j : Fin n} (hij : i ≠ j) (A : End ℂ V) (hi : A (B i) = B j)
    (hj : A (B j) = B i) :
    B i + B j ≠ 0 ∧ A (B i + B j) = B i + B j := by
  constructor
  · intro h
    have h' := congrArg (fun z ↦ B.repr z i) h
    simp [B.repr_self, Finsupp.single_apply, hij, hij.symm] at h'
  · rw [map_add, hi, hj, add_comm]

theorem unscale_basis {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ} (B : Basis (Fin n) ℂ V)
    (t : Fin n → ℂˣ) (k : Fin n) :
    B k = ((t k)⁻¹ : ℂˣ).val • B.unitsSMul t k := by
  rw [scaled_basis B t k, ← mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

theorem exchange_mem {G : Type*} [Group G] [TopologicalSpace G] {V : Type*} [AddCommGroup V]
    [Module ℂ V] {n : ℕ} (B : Basis (Fin n) ℂ V) {i j : Fin n} (hij : i ≠ j) (ρ : G →* V ≃ₗ[ℂ] V)
    (φ : G →* ℂ) (h : commonCompact ρ φ B (root B i j)) :
    ∃ K : Subgroup G, IsCompact (K : Set G) ∧ (matrixUnit B i j + matrixUnit B j i) ∈ complexTangent ρ φ K := by
  obtain ⟨K, hK, hij', hji'⟩ := (commonCompact_iff ρ φ B hij).mp h
  exact ⟨K, hK, (complexTangent ρ φ K).add_mem hij' hji'⟩

theorem opposite_square (a b : ℝ) (h : ¬ (0 < a ↔ 0 < b)) :
    (if 0 < b then (1 : ℂ) else -1) = -(if 0 < a then (1 : ℂ) else -1) := by
  by_cases ha : 0 < a <;> by_cases hb : 0 < b <;> simp [ha, hb] at *

theorem equal_signs_iff {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ} (B : Basis (Fin n) ℂ V)
    {x : Marked n} {Y : UnitaryData V} (h : x.UnitaryFrame Y B) (i j : Fin n) :
    h.signed.plus i = h.signed.plus j ↔ (0 < Y.form.val (B i) ↔ 0 < Y.form.val (B j)) := by
  rw [← h.signed_plus i, ← h.signed_plus j]
  cases h.signed.plus i <;> cases h.signed.plus j <;> decide

theorem skew_swap {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ} (Q : Hermitian V)
    (A : End ℂ V) (v w : V) (h : Q.B (A v) w + Q.B v (A w) = 0) :
    Q.B (A w) v + Q.B w (A v) = 0 := by
  have h' := congrArg (fun z : ℂ ↦ conj z) h
  simp only [map_add, Q.herm, map_zero] at h'
  rwa [add_comm] at h'

theorem partner_outside {n : ℕ} (x : Marked n) {i j k : Fin n} (hp : x.partner i = j)
    (hi : k ≠ i) (hj : k ≠ j) :
    x.partner k ≠ i ∧ x.partner k ≠ j := by
  constructor
  · intro e
    apply hj
    rw [← x.twice k, e, hp]
  · have hpj : x.partner j = i := by
      rw [← hp, x.twice]
    intro e
    apply hi
    rw [← x.twice k, e, hpj]

end BMSZ.Counting.Symmetric.Marked.Cartan
