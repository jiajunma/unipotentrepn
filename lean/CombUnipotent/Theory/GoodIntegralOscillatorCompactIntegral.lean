import CombUnipotent.Theory.GoodIntegralOscillatorDistribution

/-! # Interchanging compact reproduction with Haar integration on the full group -/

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

open Filter Topology

namespace Relation

open scoped Pointwise
attribute [local instance] locally σfinite

variable {R : ClassicalGroup}

namespace Kernel

variable {f : R.G → ℂ} (hf : f ∈ functions R)

include hf in
theorem integral_reproduce {κ : R.native.K → ℂ} (hk : Continuous κ)
    (he : ∀ g, f g = ∫ k, κ k * f ((R.native.K.subtype k)⁻¹*g) ∂R.dk)
    {c : R.G → ℂ} (hc : Continuous c) :
    (∫ g, f g * c g ∂R.dg) =
      ∫ k, κ k * (∫ g, f g * c (R.native.K.subtype k * g) ∂R.dg) ∂R.dk := by
  let i := R.native.K.subtype
  let F (k : R.native.K) (g : R.G) := κ k * f ((i k)⁻¹*g) * c g
  have hi : Continuous i := continuous_subtypeVal
  have a : Continuous (Function.uncurry F) :=
    ((hk.comp continuous_fst).mul
      (hf.1.comp ((hi.comp continuous_fst).inv.mul continuous_snd))).mul
        (hc.comp continuous_snd)
  have hs : HasCompactSupport (Function.uncurry F) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ.prod ((isCompact_range hi).mul hf.2.1.isCompact))
    intro z hz
    refine ⟨Set.mem_univ _,i z.1,Set.mem_range_self _,(i z.1)⁻¹*z.2,
      subset_tsupport f ?_,mul_inv_cancel_left _ _⟩
    exact fun h ↦ hz (by simp [Function.uncurry,F,h])
  have ht : Integrable (Function.uncurry F) (R.dk.prod R.dg) :=
    a.integrable_of_hasCompactSupport hs
  calc
    _ = ∫ g, ∫ k, F k g ∂R.dk ∂R.dg := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun g ↦ ?_
      dsimp only
      rw [he g,← integral_mul_const]
    _ = ∫ k, ∫ g, F k g ∂R.dg ∂R.dk := (integral_integral_swap ht).symm
    _ = _ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun k ↦ ?_
      dsimp only
      rw [← integral_mul_left_eq_self (F k) (i k),← integral_const_mul]
      simp only [F,inv_mul_cancel_left,mul_assoc,i]

end Kernel
end Relation
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
