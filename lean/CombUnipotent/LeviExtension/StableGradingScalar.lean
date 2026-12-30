import CombUnipotent.LeviExtension.StableFunctionModule
import CombUnipotent.LeviExtension.StableFunctionCoefficient
import CombUnipotent.LeviExtension.StableFunctionTower

/-! # The coefficient relation lifts to sections -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S U : Type} [CommRing S] [Algebra ℂ S] [AddCommGroup U] [Module ℂ U]
    [Module S U] [IsScalarTower ℂ S U] {A : Subalgebra ℂ (G → ℂ)}
    (B : Subalgebra ℂ (G → S)) (F : Submodule A (G → U))
    (h : ∀ b : B, ∀ x ∈ F, b.val • x ∈ F)
variable {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- The coefficient relation lifts to sections. -/
theorem stable_grading_scalar (b : B) (a : ℂ) (r : A)
    (hr : ∀ (g : G) (n : U), b.val g • n - a • n = r.val g • n) :
    letI : Module B ↥F := stableFunctionModule B F h
    ∀ x : ↥F, b • x - algebraMap ℂ B a • x = r • x := by
  letI : Module B ↥F := stableFunctionModule B F h
  letI : IsScalarTower ℂ B ↥F := stable_function_tower B F h
  intro x
  have ha : algebraMap ℂ B a • x = a • x := by
    calc
      algebraMap ℂ B a • x = (a • (1 : B)) • x := by
        rw [Algebra.algebraMap_eq_smul_one]
      _ = a • ((1 : B) • x) := by
        rw [smul_assoc]
      _ = a • x := by
        rw [one_smul]
  rw [ha]
  apply Subtype.ext
  funext g
  change (b • x).val g - a • x.val g = r.val g • x.val g
  have hb := stable_function_coefficient (B := B) (F := F) (h := h) b x
  rw [hb]
  exact hr g (x.val g)

end BMSZ.Theory.LeviExtension.Effective
