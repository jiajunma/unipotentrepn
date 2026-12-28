import CombUnipotent.Theory.GoodIntegralOscillatorCWPrincipal

/-! # Finite rank of compact averaging under arbitrary continuous unitary twists -/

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

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms

namespace CW

variable {R : ClassicalGroup} {X Y : Type}
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {π : R.G →* (X →L[ℂ] X)} {σ : R.G →* (Y →L[ℂ] Y)}

variable (χ : UnitaryCharacter R.G)

theorem char_kernel : FiniteKernel (fun k ↦ χ.val (R.native.K.subtype k)⁻¹) := by
  let u (k : R.native.K) := χ.val (R.native.K.subtype k)⁻¹
  apply Kernels.of_finite (Submodule.fg_span_singleton (R := ℂ) u)
  intro a
  have e : (fun k ↦ u (k*a)) = u a • u := by
    funext k
    simp only [u,map_mul,mul_inv_rev,Pi.smul_apply,smul_eq_mul]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)

theorem Rank.twist [ContinuousSMul ℂ X] (h : Rank R π) :
    Rank R (χ.twist π) := by
  intro κ hκ hf
  have hc : Continuous fun k ↦ χ.val (R.native.K.subtype k)⁻¹ :=
    χ.cont.comp continuous_subtypeVal.inv
  obtain ⟨S,hS,hs⟩ := h _ (hκ.mul hc) (Kernels.mul hf (char_kernel χ))
  refine ⟨S,hS,fun x ↦ ?_⟩
  obtain ⟨v,hv,he⟩ := hs x
  refine ⟨v,hv,fun L ↦ ?_⟩
  rw [he]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun k ↦ ?_
  change κ k * χ.val _ * L (π _ x) = κ k * L (χ.val _ • π _ x)
  rw [map_smul,smul_eq_mul,mul_assoc]

end CW
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
