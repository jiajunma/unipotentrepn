import CombUnipotent.Theory.GoodIntegralOscillatorClosed

/-! # Finite compact translations of a test on the noncompact group -/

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

def left (R : ClassicalGroup) : R.G →* ((R.G → ℂ) →L[ℂ] (R.G → ℂ)) where
  toFun g := {
    toFun f h := f (g⁻¹*h)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    cont := continuous_pi fun _ ↦ continuous_apply _ }
  map_one' := by
    ext f h
    change f (1⁻¹*h) = f h
    rw [inv_one,one_mul]
  map_mul' g k := by
    ext f h
    change f ((g*k)⁻¹*h) = f (k⁻¹*(g⁻¹*h))
    rw [mul_inv_rev,mul_assoc]

/-- All continuous compactly supported functions with finite left compact orbit. -/
def functions (R : ClassicalGroup) :=
  {f : R.G → ℂ | Continuous f ∧ HasCompactSupport f ∧
    FiniteOrbit R.native.K.subtype (left R) f}

variable {f : R.G → ℂ} (hf : f ∈ functions R)

include hf in
theorem reproduce :
    ∃ κ ∈ tests R.native.K,
      ∀ g, f g = ∫ k, κ k * f ((R.native.K.subtype k)⁻¹*g) ∂R.dk := by
  have ht : Continuous fun k ↦ left R (R.native.K.subtype k) f :=
    continuous_pi fun _ ↦ hf.1.comp (continuous_subtypeVal.inv.mul continuous_const)
  obtain ⟨κ,hκ,hκ',he⟩ := finite_reproduced R.dk R.native.K.subtype (left R) f ht hf.2.2
  exact ⟨κ,⟨hκ,hκ'⟩,fun g ↦ he (ContinuousLinearMap.proj g)⟩

end Kernel
end Relation
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
