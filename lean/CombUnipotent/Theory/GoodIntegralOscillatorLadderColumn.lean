import CombUnipotent.Theory.GoodIntegralOscillatorLadderFull

/-! # The aligned real position space inside the actual Howe space -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Orbital
open Ladder
open SiegelDistribution
open SiegelSeed ClassicalSpace CompactFrame
open scoped SchwartzMap
attribute [local instance] locally σfinite inv
variable {S A U R : ClassicalGroup} {l m n : ℕ} {d : ClassicalGroup.Diagram S A U R l m n}
  {D : SiegelSeed.Frame R.space} {k : K n} {r κ : ℕ}
  (a : SiegelDistribution.Aligned D d.D₀.howe d.D₀.basis k)
  (h : Appears S.sig A.sig U.sig r κ) (ph : d.Phases)

abbrev coord (n : ℕ) := Analysis.Coord n

def row (n : ℕ) : coord n →ₗ[ℝ] Phase n :=
  ((CompactFrame.read n).symm.toLinearEquiv.toLinearMap).comp (LinearMap.inl ℝ _ _)

theorem read_row (x : coord n) : CompactFrame.read n (row n x) = (x,0) := rfl

theorem row_dot (x y : coord n) : ⟪row n x,row n y⟫_ℝ = dot x y := by
  rw [← read_metric,read_row,read_row]
  change dot x y + dot (0 : coord n) 0 = _
  simp [dot]

def column (d : ClassicalGroup.Diagram S A U R l m n) (k : K n) :
    coord n →ₗ[ℝ] (R.V →ₗ[ℂ] S.V) :=
  (OrthogonalSum.vectors (SiegelDistribution.rotate d.D₀.basis k)).comp (row n)

theorem column_apply (x : coord n) : column d k x = decode d.D₀.basis k (x,0) := rfl

theorem column_injective : Function.Injective (column d k) := by
  intro x y he
  have hh : row n x = row n y := (SiegelDistribution.rotate d.D₀.basis k).injective he
  exact congrArg (fun z : Phase n ↦ (CompactFrame.read n z).1) hh

theorem column_form (x y : coord n) :
    ((R.space.howeSpace S.space d.D₀.howe).h (column d k x) (column d k y)).re =
      dot x y :=
  ((SiegelDistribution.rotate d.D₀.basis k).inner (row n x) (row n y)).symm.trans
    (row_dot x y)

include a

theorem move_column (g : S.G) (x : coord n) (y : R.V) :
    column d k (transport a g x) y = (rep S g).val (column d k x y) := by
  let M := SiegelDistribution.matrix d.D₀.basis k (rep R 1) (rep S g)
  have hy : Keeps D.Y (rep R 1) := by rw [map_one]; exact fun _ h ↦ h
  have he : M.act (x,0) = (transport a g x,0) :=
    Prod.ext rfl (horizontal a hy (rep S g) x)
  rw [column_apply,← he,column_apply]
  unfold M
  have hz := matrix_decode (F := d.D₀.basis) (k := k) (rep R 1) (rep S g) (x,0)
  rw [map_one] at hz ⊢
  exact LinearMap.congr_fun hz y

theorem inverse_column (g : S.G) (x : coord n) (y : R.V) :
    column d k (matrix a g x) y = (rep S g⁻¹).val (column d k x y) := by
  obtain ⟨x,rfl⟩ := (transport a g).surjective x
  rw [matrix,ContinuousLinearEquiv.symm_apply_apply,move_column a,map_inv]
  exact ((rep S g).val.symm_apply_apply _).symm

theorem identity (x : coord n) : matrix a 1 x = x := by
  apply (column_injective (d := d) (k := k))
  ext y
  rw [inverse_column,inv_one,map_one]
  rfl

end Orbital
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
