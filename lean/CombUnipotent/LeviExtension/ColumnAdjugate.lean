import CombUnipotent.LeviExtension.ColumnMinor
import CombUnipotent.LeviExtension.ColumnLocal
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Clearing a full block of constant sections using a single minor -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Columns
open Polynomial Matrix

variable {ι Y : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup Y]

theorem adjugate_combination {R : Type} [CommRing R] [Module R Y]
    (B : Matrix ι ι R) (v : ι → Y) (i : ι) :
    ∑ j, B.adjugate j i • ∑ k, B k j • v k = B.det • v i := by
  simp_rw [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  have eq (k : ι) : ∑ j, B.adjugate j i * B k j = (B * B.adjugate) k i := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  simp_rw [← Finset.sum_smul,eq,Matrix.mul_adjugate]
  simp [Matrix.one_apply]

variable [Module Scalars Y]

theorem clear_columns {r d : ι → ℕ} {D P : Matrix ι ι ℂ[X]} (h : Scaled r d D P)
    (h0 : D.det.eval 0 ≠ 0) (A : Submodule Scalars Y) (v : ι → Y)
    (cols : ∀ j, (∑ k, coeffMap (P k j) • v k) ∈ A) :
    ∃ n : ℕ, ∀ i, parameter ^ n • v i ∈ A := by
  obtain ⟨n,u,hu,he⟩ := power_times_unit (minor_ne_zero h h0)
  obtain ⟨t,ht⟩ := isUnit_iff_exists_inv.mp hu
  let B := coeffMap.mapMatrix P
  refine ⟨n,fun i ↦ ?_⟩
  have hdet : B.det • v i ∈ A := by
    rw [← adjugate_combination B v i]
    exact A.sum_mem fun j _ ↦ A.smul_mem _ (cols j)
  have e : t * B.det = parameter ^ n := by
    rw [show B.det = coeffMap P.det from (coeffMap.map_det P).symm,he,
      mul_comm t,mul_assoc,ht,mul_one]
  rw [← e,mul_smul]
  exact A.smul_mem t hdet

end BMSZ.Theory.LeviExtension.Columns
