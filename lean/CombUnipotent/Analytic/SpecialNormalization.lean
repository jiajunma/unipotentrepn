import CombUnipotent.Analytic.MatrixGrading
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-! # Normalizing a conjugator by a scalar -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing
open Matrix.SpecialLinearGroup

theorem special_complex_unit_root (z : ℂˣ) {n : ℕ} (hn : 0 < n) :
    ∃ w : ℂˣ, w ^ n = z := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq z.val hn
  have hx0 : x ≠ 0 := by
    intro h
    subst x
    rw [zero_pow hn.ne'] at hx
    exact z.ne_zero hx.symm
  refine ⟨Units.mk0 x hx0, ?_⟩
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact hx

theorem special_toGL_iff_det {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Matrix.GeneralLinearGroup
    ι ℂ) :
    (∃ s : Matrix.SpecialLinearGroup ι ℂ, toGL s = g) ↔ g.val.det = 1 := by
  constructor
  · rintro ⟨s, hs⟩
    subst g
    exact s.property
  · intro h
    refine ⟨⟨g.val, h⟩, ?_⟩
    exact Units.ext rfl

theorem special_scalar_correction_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (g :
    Matrix.GeneralLinearGroup ι ℂ) (z : ℂˣ) :
    (∃ s : Matrix.SpecialLinearGroup ι ℂ, toGL s = Matrix.GeneralLinearGroup.scalar ι z * g) ↔ z
      ^ Fintype.card ι = (Matrix.GeneralLinearGroup.det g)⁻¹ := by
  change Matrix.GeneralLinearGroup.scalar ι z * g ∈ MonoidHom.range toGL ↔ _
  rw [Matrix.SpecialLinearGroup.range_toGL_eq_ker_det, MonoidHom.mem_ker, map_mul,
    Matrix.GeneralLinearGroup.det_scalar, mul_eq_one_iff_eq_inv]

theorem special_center_scalar_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ℂˣ) :
    (∃ s : Matrix.SpecialLinearGroup ι ℂ, toGL s = Matrix.GeneralLinearGroup.scalar ι z) ↔ z ^
      Fintype.card ι = 1 := by
  rw [← MonoidHom.mem_range, range_toGL_eq_ker_det, MonoidHom.mem_ker,
    Matrix.GeneralLinearGroup.det_scalar]

theorem special_normalization_ratio {ι : Type*} [Fintype ι] [DecidableEq ι] {g h :
    Matrix.SpecialLinearGroup ι ℂ} {z : ℂˣ} (he : toGL g = Matrix.GeneralLinearGroup.scalar ι z *
    toGL h) :
    z ^ Fintype.card ι = 1 ∧ g * h⁻¹ ∈ Subgroup.center (Matrix.SpecialLinearGroup ι ℂ) := by
  have h1 : z ^ Fintype.card ι = 1 := by
    have hdet := congrArg Matrix.GeneralLinearGroup.det he
    simp only [coeToGL_det, map_mul, Matrix.GeneralLinearGroup.det_scalar, mul_one] at hdet
    exact hdet.symm
  have he' : toGL (g * h⁻¹) = Matrix.GeneralLinearGroup.scalar ι z := by
    rw [map_mul, map_inv, he, mul_inv_cancel_right]
  have hinj : Function.Injective (toGL : Matrix.SpecialLinearGroup ι ℂ →* Matrix.GeneralLinearGroup ι ℂ) := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun M : Matrix.GeneralLinearGroup ι ℂ => M.val) hab
  refine ⟨h1, ?_⟩
  apply Subgroup.mem_center_iff.mpr
  intro x
  apply hinj
  rw [map_mul toGL x (g * h⁻¹), map_mul toGL (g * h⁻¹) x, he']
  exact (Matrix.GeneralLinearGroup.scalar_commute z (toGL x)).symm

theorem special_scalar_conj_invariant {ι : Type*} [Fintype ι] [DecidableEq ι] (g :
    Matrix.GeneralLinearGroup ι ℂ) (x : Matrix ι ι ℂ) (z : ℂˣ) :
    (z.val • g.val) * x * ((z⁻¹).val • (g⁻¹).val) = g.val * x * (g⁻¹).val := by
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, Units.mul_inv, one_smul]

theorem special_matrix_normalization {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (g :
    Matrix.GeneralLinearGroup ι ℂ) :
    ∃ z : ℂ, z ≠ 0 ∧ (z • g.val).det = 1 := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z ^ Fintype.card ι = g.val.det⁻¹ := by
    apply IsAlgClosed.exists_pow_nat_eq
    exact Fintype.card_pos
  have hg := Matrix.GeneralLinearGroup.det_ne_zero g
  refine ⟨z, ?_, ?_⟩
  · intro h
    rw [h, zero_pow Fintype.card_ne_zero] at hz
    exact inv_ne_zero hg hz.symm
  · rw [Matrix.det_smul, hz, inv_mul_cancel₀ hg]

theorem special_lift_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Matrix.GeneralLinearGroup
    ι ℂ) {z : ℂ} (hz : (z • g.val).det = 1) :
    ∃ s : Matrix.SpecialLinearGroup ι ℂ, s.val = z • g.val ∧ (s⁻¹).val * (z • g.val) = 1 := by
  refine ⟨⟨z • g.val, hz⟩, rfl, ?_⟩
  exact (toGL (⟨z • g.val, hz⟩ : Matrix.SpecialLinearGroup ι ℂ)).inv_val

end BMSZ.Counting.Analytic
