import CombUnipotent.Theory.GoodUnitaryFairLevi
import CombUnipotent.Theory.GoodUnitaryFairSigma
import Mathlib.LinearAlgebra.Matrix.Vec

/-! # Conjugation on the dual of a block nilradical -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary.Fair
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open scoped ComplexConjugate

open Matrix
open scoped Kronecker

namespace Blocks

variable {pq : Signs} (B : Blocks pq)

/-- For a positive root between blocks i and j, the trace dual is
Hom(V_i,V_j), with column index first in the vectorisation. -/
abbrev Pairs := {ij : B.Index × B.Index // ij.1 < ij.2}

abbrev DualSlots (a : B.Pairs) := B.AxisAt a.val.1 × B.AxisAt a.val.2

def pairAction (i j : B.Index) :
    B.Levi →* Matrix (B.AxisAt i × B.AxisAt j) (B.AxisAt i × B.AxisAt j) ℂ where
  toFun x := ((B.entry i x)⁻¹).valᵀ ⊗ₖ (B.entry j x).val
  map_one' := by
    simp only [map_one,inv_one,Units.val_one,transpose_one]
    exact one_kronecker_one
  map_mul' x y := by
    simp only [map_mul,_root_.mul_inv_rev,Units.val_mul,transpose_mul]
    exact mul_kronecker_mul _ _ _ _

theorem pair_vec (i j : B.Index) (x : B.Levi) (Z : Matrix (B.AxisAt j) (B.AxisAt i) ℂ) :
    B.pairAction i j x *ᵥ vec Z =
      vec ((B.entry j x).val * Z * ((B.entry i x)⁻¹).val) := by
  change (((B.entry i x)⁻¹).valᵀ ⊗ₖ (B.entry j x).val) *ᵥ vec Z = _
  simpa only [transpose_transpose] using
    kronecker_mulVec_vec (B.entry j x).val Z ((B.entry i x)⁻¹).valᵀ

def pairWeight (i j : B.Index) (x : B.Levi) : ℂˣ :=
  (B.detAt i x)⁻¹ ^ B.d j * B.detAt j x ^ B.d i

theorem pair_det (i j : B.Index) (x : B.Levi) :
    (B.pairAction i j x).det = (B.pairWeight i j x : ℂ) := by
  change det (((B.entry i x)⁻¹).valᵀ ⊗ₖ (B.entry j x).val) = _
  rw [det_kronecker,det_transpose,B.axis_size,B.axis_size,pairWeight,
    Units.val_mul,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,
    ← map_inv,← map_inv,B.entry_det,B.entry_det]

abbrev DualAxes := Σ a : B.Pairs, B.DualSlots a

def dualAction : B.Levi →* Matrix B.DualAxes B.DualAxes ℂ where
  toFun x := blockDiagonal' (fun a : B.Pairs ↦ B.pairAction a.val.1 a.val.2 x)
  map_one' := by
    simp only [map_one]
    exact blockDiagonal'_one
  map_mul' x y := by
    simp only [map_mul]
    exact blockDiagonal'_mul _ _

theorem dualAction_det (x : B.Levi) :
    (B.dualAction x).det = (↑(∏ a : B.Pairs, B.pairWeight a.val.1 a.val.2 x) : ℂ) := by
  change det (blockDiagonal' (fun a : B.Pairs ↦ B.pairAction a.val.1 a.val.2 x)) =
    (Units.coeHom ℂ) _
  rw [sigma_det,map_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ B.pair_det _ _ _

end Blocks

end BMSZ.Theory.GoodUnitary.Fair
