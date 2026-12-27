import CombUnipotent.Theory.GoodUnitaryFairParabolic
import Mathlib.LinearAlgebra.Matrix.Dual

/-! # The trace dual of the nilpotent ideal -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary.Fair
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open scoped ComplexConjugate

open Matrix

namespace Blocks
variable {pq : Signs} (B : Blocks pq)

/-- An upper block (i,j) of an ambient endomorphism. -/
def piece (X : B.Endomorphisms) (i j : B.Index) : Matrix (B.AxisAt i) (B.AxisAt j) ℂ :=
  X.submatrix (Sigma.mk i) (Sigma.mk j)

def unpack (v : B.DualAxes → ℂ) : B.Endomorphisms :=
  Matrix.of fun i j ↦ if h : i.1 < j.1 then v ⟨⟨(i.1,j.1),h⟩,(i.2,j.2)⟩ else 0

theorem unpack_mem (v : B.DualAxes → ℂ) : B.unpack v ∈ B.band 1 := by
  rw [B.radical_iff]
  intro i j h
  exact dite_eq_right (not_lt.mpr h)

def vector : B.band 1 ≃ₗ[ℂ] (B.DualAxes → ℂ) where
  toFun X p := X.val ⟨p.1.val.1,p.2.1⟩ ⟨p.1.val.2,p.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨B.unpack v,B.unpack_mem v⟩
  left_inv X := by
    apply Subtype.ext
    ext i j
    simp only [unpack,Matrix.of_apply]
    split
    · rfl
    · exact ((B.radical_iff.mp X.property) i j (le_of_not_gt ‹_›)).symm
  right_inv v := by
    funext p
    simp only [unpack,Matrix.of_apply,p.1.property,↓reduceDIte]

theorem vector_piece (X : B.band 1) (a : B.Pairs) :
    (fun ij ↦ B.vector X ⟨a,ij⟩) = vec (B.piece X.val a.val.1 a.val.2)ᵀ := rfl

def pairing : (B.DualAxes → ℂ) ≃ₗ[ℂ] Module.Dual ℂ (B.band 1) :=
  (dotProductEquiv ℂ B.DualAxes).trans B.vector.dualMap

theorem pairing_apply (Z : B.DualAxes → ℂ) (X : B.band 1) :
    B.pairing Z X = Z ⬝ᵥ B.vector X := rfl

def lower (Z : B.DualAxes → ℂ) (a : B.Pairs) :
    Matrix (B.AxisAt a.val.2) (B.AxisAt a.val.1) ℂ := Matrix.of fun j i ↦ Z ⟨a,(i,j)⟩

theorem pairing_trace (Z : B.DualAxes → ℂ) (X : B.band 1) :
    B.pairing Z X = ∑ a : B.Pairs, trace (B.piece X.val a.val.1 a.val.2 * B.lower Z a) := by
  rw [B.pairing_apply,dotProduct_comm,dotProduct,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  change vec (B.piece X.val a.val.1 a.val.2)ᵀ ⬝ᵥ vec (B.lower Z a) = _
  rw [vec_dotProduct_vec,transpose_transpose]

end Blocks

end BMSZ.Theory.GoodUnitary.Fair
