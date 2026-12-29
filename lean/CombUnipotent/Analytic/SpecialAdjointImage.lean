import CombUnipotent.Analytic.SpecialAdjoint
import CombUnipotent.Analytic.DerivativeMaps

/-! # The adjoint image of the determinant-one group -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] BMSZ.Counting.Analytic.restrictedComplexLie
open Matrix.SpecialLinearGroup

theorem special_adj_incl {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Matrix.SpecialLinearGroup ι
    ℂ) (x : SpecialLie ι) :
    specialIncl (specialAdj ι g x) = unitAdj (Matrix ι ι ℂ) (toGL g) (specialIncl x) := by exact special_act_incl (toGL g) x

theorem special_adj_bracket {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Matrix.SpecialLinearGroup
    ι ℂ) (x y : SpecialLie ι) :
    specialAdj ι g ⁅x, y⁆ = ⁅specialAdj ι g x, specialAdj ι g y⁆ := by exact special_act_bracket (toGL g) x y

theorem special_adj_transport {ι : Type*} [Fintype ι] [DecidableEq ι] (g :
    Matrix.SpecialLinearGroup ι ℂ) (x y : SpecialLie ι) :
    specialAdj ι g x = y ↔ g.val * specialIncl x = specialIncl y * g.val := by exact special_act_transport (toGL g) x y

theorem special_adj_pairing {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Matrix.SpecialLinearGroup
    ι ℂ) (x y : SpecialLie ι) :
    Matrix.trace (specialIncl (specialAdj ι g x) * specialIncl (specialAdj ι g y)) =
      Matrix.trace (specialIncl x * specialIncl y) := by exact special_act_pairing (toGL g) x y

theorem special_ambient_center {ι : Type*} [Fintype ι] [DecidableEq ι] {g :
    Matrix.GeneralLinearGroup ι ℂ} (hg : g ∈ Subgroup.center (Matrix.GeneralLinearGroup ι ℂ)) :
    specialAmbient ι g = 1 := by
  apply LinearEquiv.ext
  intro x
  change specialAct g x = x
  exact (special_act_fixed g x).mpr ((unit_adjoint_center_test g).mp hg (specialIncl x))

theorem special_ambient_scalar {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ℂˣ) :
    specialAmbient ι (Matrix.GeneralLinearGroup.scalar ι z) = 1 := by
  apply LinearEquiv.ext
  intro x
  change specialAct (Matrix.GeneralLinearGroup.scalar ι z) x = x
  exact (special_act_fixed _ x).mpr
    ((unit_adjoint_center_test (Matrix.GeneralLinearGroup.scalar ι z)).mp
      (Subgroup.mem_center_iff.mpr fun g ↦
        (Matrix.GeneralLinearGroup.scalar_commute z g).symm) (specialIncl x))

theorem special_intertwiner_normalize {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {g :
    Matrix.GeneralLinearGroup ι ℂ} {X Y : Matrix ι ι ℂ} (h : g.val * X = Y * g.val) :
    ∃ s : Matrix.SpecialLinearGroup ι ℂ, s.val * X = Y * s.val := by
  obtain ⟨z, hz0, hz⟩ := special_matrix_normalization g
  refine ⟨⟨z • g.val, hz⟩, ?_⟩
  change (z • g.val) * X = Y * (z • g.val)
  rw [smul_mul_assoc, mul_smul_comm, h]

theorem special_common_intertwiner {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (g :
    Matrix.GeneralLinearGroup ι ℂ) :
    ∃ s : Matrix.SpecialLinearGroup ι ℂ, ∀ X Y : Matrix ι ι ℂ, s.val * X = Y * s.val ↔ g.val * X
      = Y * g.val := by
  obtain ⟨z, hz, hd⟩ := special_matrix_normalization g
  refine ⟨⟨z • g.val, hd⟩, ?_⟩
  intro X Y
  change (z • g.val) * X = Y * (z • g.val) ↔ g.val * X = Y * g.val
  rw [smul_mul_assoc, mul_smul_comm]
  exact (smul_right_injective (Matrix ι ι ℂ) hz).eq_iff

theorem special_scalar_unit_lift {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (g :
    Matrix.GeneralLinearGroup ι ℂ) :
    ∃ s : Matrix.SpecialLinearGroup ι ℂ, ∃ z : ℂˣ, toGL s = Matrix.GeneralLinearGroup.scalar ι z
      * g := by
  obtain ⟨z, hz⟩ := special_complex_unit_root (Matrix.GeneralLinearGroup.det g)⁻¹ (Fintype.card_pos (α := ι))
  obtain ⟨s, hs⟩ := (special_scalar_correction_iff g z).mpr hz
  exact ⟨s, z, hs⟩

theorem special_adj_lift {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (g :
    Matrix.GeneralLinearGroup ι ℂ) :
    ∃ s : Matrix.SpecialLinearGroup ι ℂ, specialAdj ι s = specialAmbient ι g := by
  obtain ⟨s, z, hs⟩ := special_scalar_unit_lift g
  refine ⟨s, ?_⟩
  change specialAmbient ι (toGL s) = specialAmbient ι g
  rw [hs, map_mul, special_ambient_scalar, one_mul]

end BMSZ.Counting.Analytic
