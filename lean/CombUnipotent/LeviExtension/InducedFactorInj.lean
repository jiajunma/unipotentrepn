import CombUnipotent.Analysis.OpenCellCompactIwasawaFlag
import CombUnipotent.LeviExtension.InducedFactorCancel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.OpenCell.Compact.Iwasawa
open scoped Classical NNReal

variable {G Ω : Type} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
  {Q K : Subgroup G} {p : G → Ω} {δ : G → ℝ≥0}

/-- An equivariant lift of right translation is injective on the whole compact. -/
theorem flag_lift_injective (R : Flag Q p K.subtype δ) (g : G) (T : K → K) (hp : ∀ k : K, p (T k : G) = p ((k : G) * g)) (ht : ∀ h : K, (h : G) ∈ Q → ∀ k : K, T (h * k) = h * T k) : Function.Injective T := by
  intro u v e
  have hq : ((u * v⁻¹ : K) : G) ∈ Q := flag_lift_cancel R g T hp u v e
  have huv : (u * v⁻¹ : K) * v = u := by group
  have hEq : (u * v⁻¹ : K) * T v = T v := by
    calc
      (u * v⁻¹ : K) * T v = T ((u * v⁻¹) * v) := (ht (u * v⁻¹) hq v).symm
      _ = T u := by rw [huv]
      _ = T v := e
  have hcan : (u * v⁻¹ : K) * T v = 1 * T v := by
    rw [one_mul]
    exact hEq
  have hh1 : (u * v⁻¹ : K) = 1 := mul_right_cancel hcan
  calc
    u = (u * v⁻¹ : K) * v := by group
    _ = 1 * v := by rw [hh1]
    _ = v := one_mul v

end BMSZ.Theory.LeviExtension
