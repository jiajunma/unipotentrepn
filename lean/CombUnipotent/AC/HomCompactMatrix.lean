import CombUnipotent.AC.HomRealBlocks

/-! # Compact matrix coefficients in the axes of a painting -/

noncomputable section

namespace BMSZ.AC.TypeA.HomCompact

open Matrix Module
open scoped Classical
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature
open Theory.Paper.JAMS.PolarPath
open scoped ComplexConjugate

variable {g : GroupLabel} {n : ℕ} (e : Fin n ≃ Axis g)

def basisMatrix : compactPart g →* Matrix (Fin n) (Fin n) ℂ :=
  (Matrix.reindexAlgEquiv ℂ ℂ e.symm).toAlgHom.toMonoidHom.comp
    ((projection g).comp (includeCompact g))

theorem basis_entry (k : compactPart g) (i j : Fin n) :
    basisMatrix e k i j = projection g (includeCompact g k) (e i) (e j) := rfl

theorem basis_blocks (k : compactPart g) :
    Respects (positive g ∘ e) (basisMatrix e k) := by
  intro i j hij
  exact compact_blocks k (e i) (e j) hij

def compactMatrix : compactPart g →* blocks (positive g ∘ e) where
  toFun k := ⟨⟨basisMatrix e k,basisMatrix e k⁻¹,by rw [← map_mul,mul_inv_cancel,map_one],
    by rw [← map_mul,inv_mul_cancel,map_one]⟩,basis_blocks e k,basis_blocks e k⁻¹⟩
  map_one' := Subtype.ext (Units.ext (map_one (basisMatrix e)))
  map_mul' k l := Subtype.ext (Units.ext (map_mul (basisMatrix e) k l))

theorem compact_opposite_matrix (k : compactPart g) :
    direct _ (compactMatrix e (compactOpposite g k)) =
      contragredient _ (compactMatrix e k) := by
  ext i j
  change projection g (involution g (includeCompact g k)) (e i) (e j) =
    projection g (includeCompact g k⁻¹) (e j) (e i)
  rw [compact_conjugate,Matrix.transpose_apply,map_inv (includeCompact g)]

end BMSZ.AC.TypeA.HomCompact
