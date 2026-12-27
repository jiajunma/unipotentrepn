import CombUnipotent.Theory.SectionSurjection
import CombUnipotent.Theory.GLPrincipal

/-! # Choose a compact linear eigenvector projecting to one -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open MeasureTheory
open SmoothInduction SmoothInduction.Outer
namespace GLPrincipal.Data
variable {M : Type} [Group M] [TopologicalSpace M] {B : Subgroup M}
    {χ : M →* ℂ} {X : Action M} (D : Data B χ X)

/-- The compact section used in the integral projection is an
eigenvector for the full compact group in the real linear Levi. -/
theorem eigen {v : X.V} (hv : ∀ k : D.model.K, D.model.sections.realize v k = χ k)
    (k : D.model.K) : X.act k v = χ k • v := by
  apply sub_eq_zero.mp
  apply D.model.sections.separates
  intro x
  have h : D.model.sections.realize v (x.val*k.val) = χ (x.val*k.val) := hv (x*k)
  rw [map_sub,sub_apply,sub_eq_zero,D.model.sections.translate,h,
    map_smul,smul_apply,hv,map_mul]
  exact mul_comm (χ x) (χ k)

theorem unit_lift (hf : D.Full) :
    ∃ v, D.integral v = 1 ∧ ∀ k : D.model.K, X.act k v = χ k • v := by
  obtain ⟨v,hv⟩ := D.has_character hf
  have he : D.integral v ≠ 0 := by
    rw [D.value hv]
    exact_mod_cast measureReal_univ_ne_zero (μ := D.model.dk)
  refine ⟨(D.integral v)⁻¹ • v,?_,fun k ↦ ?_⟩
  · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ he]
  rw [map_smul,D.eigen hv,smul_comm]

end GLPrincipal.Data

end BMSZ.Theory
