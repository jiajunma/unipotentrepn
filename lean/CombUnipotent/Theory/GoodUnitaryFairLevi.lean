import CombUnipotent.Theory.GoodUnitaryFairWeights

/-! # The ordinary Levi determinant characters are unitary -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary.Fair
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open scoped ComplexConjugate

open Covariant.Signature
namespace Blocks

variable {pq : Signs} (B : Blocks pq)

abbrev tag (i : B.Index) : GroupLabel := (false,B.part i)
abbrev AxisAt (i : B.Index) := Axis (B.tag i)
abbrev Levi := ∀ i : B.Index, group (B.tag i)

theorem axis_size (i : B.Index) : Fintype.card (B.AxisAt i) = B.d i := by
  simp [AxisAt,Axis,tag,d,dimension]

def entry (i : B.Index) : B.Levi →* Matrix.GeneralLinearGroup (B.AxisAt i) ℂ where
  toFun x := (x i).val.1
  map_one' := rfl
  map_mul' _ _ := rfl

def detAt (i : B.Index) : B.Levi →* ℂˣ := Matrix.GeneralLinearGroup.det.comp (B.entry i)

theorem entry_det (i : B.Index) (x : B.Levi) : (B.detAt i x : ℂ) = (B.entry i x).val.det := rfl

theorem unit_det (i : B.Index) (x : B.Levi) : Complex.normSq (B.detAt i x) = 1 := by
  have h := Opposition.unitary_det (form_preserved (x i))
  rw [Complex.mul_conj,← Complex.ofReal_one,Complex.ofReal_inj] at h
  exact h

/-- The ordinary Levi character corresponding to integral block weights. -/
def character (l : B.Index → ℤ) : B.Levi →* ℂˣ where
  toFun x := ∏ i, B.detAt i x ^ l i
  map_one' := by simp
  map_mul' x y := by simp only [map_mul,mul_zpow,Finset.prod_mul_distrib]

theorem character_apply (l : B.Index → ℤ) (x : B.Levi) :
    B.character l x = ∏ i, B.detAt i x ^ l i := rfl

theorem character_unit (l : B.Index → ℤ) (x : B.Levi) :
    Complex.normSq (B.character l x) = 1 := by
  change Complex.normSq ((Units.coeHom ℂ) (B.character l x)) = _
  rw [B.character_apply,map_prod,map_prod]
  apply Finset.prod_eq_one
  intro i _
  change Complex.normSq ((B.detAt i x ^ l i : ℂˣ) : ℂ) = _
  rw [Units.val_zpow_eq_zpow_val,map_zpow₀,B.unit_det,one_zpow]

theorem character_add (l m : B.Index → ℤ) (x : B.Levi) :
    B.character (l + m) x = B.character l x * B.character m x := by
  simp only [B.character_apply,Pi.add_apply,zpow_add,Finset.prod_mul_distrib]

theorem character_power (n : ℤ) (l : B.Index → ℤ) (x : B.Levi) :
    B.character (fun i ↦ l i * n) x = B.character l x ^ n := by
  rw [B.character_apply,B.character_apply,← Finset.prod_zpow]
  exact Finset.prod_congr rfl fun i _ ↦ zpow_mul _ _ _

def determinant : B.Levi →* ℂˣ := B.character (fun _ ↦ 1)

theorem determinant_apply (x : B.Levi) : B.determinant x = ∏ i, B.detAt i x := by
  simp [determinant,character_apply]

theorem character_line (l : B.Index → ℤ) :
    UnitaryLift.Unitarizable (GLUnitary.line ((Units.coeHom ℂ).comp (B.character l))) :=
  GLUnitary.line_unitary (B.character_unit l)

end Blocks

end BMSZ.Theory.GoodUnitary.Fair
