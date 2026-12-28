import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedTrace

/-! # The left compact-finite tests detect order-zero distributions -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup
open MeasureTheory hiding average
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
open SiegelResidual

open WavefrontRow.Incidence.Germs.Column
namespace Ordinary

open WavefrontRow.Incidence.Germs.Column (average jets)
attribute [local instance] locally σfinite

theorem left_average {φ : R.G → ℂ} {κ : R.native.K → ℂ} (hφ : φ ∈ testFunctions R.G)
    (hk : Continuous κ) (hf : FiniteKernel κ) :
    average R.dk R.native.K.subtype κ φ ∈ tests R := by
  refine ⟨?_,left_finite hφ.2.continuous hk hf⟩
  obtain ⟨S,hS,h⟩ := left_support (R := R) hφ.1
  refine ⟨.intro hS ?_,fun n ↦ jets R.dk continuous_subtypeVal.isProperMap hk hφ.1 (hφ.2 n)⟩
  exact fun g hg ↦ by simp [average,h g hg]

theorem detect_zero {T : testFunctions R.G →ₗ[ℂ] ℂ}
    (hT : OrderZero T) (h : T.comp (restrict R) = 0) : T = 0 := by
  apply LinearMap.ext
  intro f
  obtain ⟨S,hS,ho⟩ := left_support (R := R) f.prop.1
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let M : C(R.native.K × S,ℂ) :=
    ⟨fun z ↦ f.val (z.1.val * z.2.val),f.prop.2.continuous.comp
      ((continuous_subtypeVal.comp continuous_fst).mul
        (continuous_subtypeVal.comp continuous_snd))⟩
  let F := M.curry
  have hf (x) (hx : x ∉ S) : f.val x = 0 := by
    simpa only [Subgroup.coe_one,one_mul] using ho x hx 1
  have e (x : S) : f.val x = F 1 x := by
    change f.val x = f.val ((1 : R.native.K).val * x.val)
    rw [Subgroup.coe_one,one_mul]
  apply hT.closure S hS f hf (F 1) e
  apply detect R.dk (zeroSpace T S) F.continuous _ 1
  intro κ hκ hr
  let g : tests R := ⟨average R.dk R.native.K.subtype κ f.val,left_average f.prop hκ hr⟩
  refine ⟨restrict R g,?_,?_,DFunLike.congr_fun h g⟩
  · intro x hx
    change average R.dk R.native.K.subtype κ f.val x = 0
    simp [average,ho x hx]
  intro x
  have hi : Integrable (fun t ↦ κ t • F t) R.dk :=
    (hκ.smul F.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [ContinuousMap.integral_apply hi]
  change (∫ k : R.native.K, f.val (k.val*x.val) * κ k ∂R.dk) =
    ∫ k : R.native.K, κ k * f.val (k.val*x.val) ∂R.dk
  simp only [mul_comm]

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
