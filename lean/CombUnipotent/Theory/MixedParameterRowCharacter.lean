import CombUnipotent.Theory.MixedParameterRowExchange

/-! # Triviality on the center forces triviality on positive and signed dilations -/

noncomputable section
namespace BMSZ.Theory.MixedParameter.Segment
open MeasureTheory Matrix
open GoodUnitary (Slots)
open scoped Classical Matrix NNReal

namespace Reduction
variable {ι : Type} [DecidableEq ι] [Fintype ι] {R : Type} [DivisionRing R] [Algebra ℝ R]

variable (φ : GL ι R →* ℝ≥0)

def Central : Prop := ∀ r : ℝˣ, φ (realDiag ι R (fun _ ↦ r)) = 1

theorem dilation_one (hc : Central φ) (i : ι) (r : ℝˣ) :
    φ (dilation R i r) = 1 := by
  let f : ι → ι → ℝˣ := fun j a ↦ if a = j then r else 1
  have u : ∏ j, f j = fun _ ↦ r := by
    funext a
    rw [Finset.prod_apply]
    simp [f]
  let ψ := φ.comp (realDiag ι R)
  apply (pow_left_inj₀ zero_le zero_le_one
    (ne_of_gt (Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨i⟩)))).mp
  rw [one_pow]
  calc
    _ = ∏ _j : ι, φ (dilation R i r) := by simp
    _ = ∏ j, ψ (f j) := Finset.prod_congr rfl fun j _ ↦ (dilation_equal φ i j r).symm
    _ = 1 := by rw [← map_prod,u]; exact hc r

theorem shear_flip (i : ι) (v : ι → R) (hv : v i = 0) :
    dilation R i (-1) * shear i v hv = (shear i v hv)⁻¹ * dilation R i (-1) := by
  apply Units.ext
  change (dilation R i (-1)).val * (1 + column i v) = (1 - column i v) * (dilation R i (-1)).val
  rw [dilation_val]
  ext j l
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases hj : j = i
  · subst j
    by_cases hl : l = i
    · subst l
      simp [column_apply,hv]
    simp [column_apply,hl,Ne.symm hl]
  by_cases hl : l = i
  · subst l
    simp [column_apply,hj]
  simp [column_apply,hj,hl]

theorem shear_one (i : ι) (v : ι → R) (hv : v i = 0) : φ (shear i v hv) = 1 := by
  let g := dilation R i (-1)
  let u := shear i v hv
  have e : u * (g * u) = g := by rw [show g * u = u⁻¹ * g from shear_flip i v hv,mul_inv_cancel_left]
  have w := congrArg φ e
  rw [map_mul,map_mul,mul_left_comm] at w
  have hg : φ g ≠ 0 := left_ne_zero_of_mul_eq_one (by rw [← map_mul,mul_inv_cancel,map_one])
  apply (pow_left_inj₀ zero_le zero_le_one (show (2 : ℕ) ≠ 0 from by decide)).mp
  rw [one_pow,sq]
  exact mul_left_cancel₀ hg (w.trans (mul_one _).symm)

end Reduction
end BMSZ.Theory.MixedParameter.Segment
