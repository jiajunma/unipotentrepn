import CombUnipotent.Theory.WavefrontColumnKernel
import CombUnipotent.Theory.GoodIntegralOscillatorCWFiniteRule
import CombUnipotent.Theory.WavefrontColumnJets

/-! # One-sided compact smoothing on the full group -/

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
open WavefrontRow.Incidence.Germs.Column
variable {φ ψ : R.G → ℂ}

attribute [local instance] locally σfinite

open WavefrontRow.Incidence.Germs.Column (average jets)
variable {κ : R.native.K → ℂ}

theorem left_finite (hc : Continuous φ) (hk : Continuous κ) (hf : FiniteKernel κ) :
    FiniteOrbit R.native.K.subtype (Relation.Kernel.left R)
      (average R.dk R.native.K.subtype κ φ) := by
  obtain ⟨S,hS,hcS,ht⟩ := translate_profiles hk hf
  have hi (g : R.G) (b : S) :
      Integrable (fun k : R.native.K ↦ φ (k.val*g) * b.val k) R.dk :=
    ((hc.comp (continuous_subtypeVal.mul continuous_const)).mul
      (hcS _ b.prop)).integrable_of_hasCompactSupport (.of_compactSpace _)
  let T : S →ₗ[ℂ] (R.G → ℂ) := {
    toFun b := average R.dk R.native.K.subtype b.val φ
    map_add' := by
      intro b d
      funext g
      simp only [average,Subgroup.subtype_apply,Submodule.coe_add,Pi.add_apply,mul_add]
      exact integral_add (hi g b) (hi g d)
    map_smul' := by
      intro z b
      funext g
      simp only [average,RingHom.id_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
        smul_eq_mul,mul_left_comm (φ _) z,integral_const_mul] }
  apply Submodule.finiteDimensional_of_le (S₂ := T.range)
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  refine ⟨⟨_,ht k⟩,?_⟩
  funext g
  change (∫ t : R.native.K, φ (t.val*g) * κ (t*k) ∂R.dk) =
    ∫ t : R.native.K, φ (t.val*(k.val⁻¹*g)) * κ t ∂R.dk
  rw [← integral_mul_right_eq_self (fun t : R.native.K ↦ φ (t.val*(k.val⁻¹*g)) * κ t) k]
  simp only [Subgroup.coe_mul,mul_assoc,mul_inv_cancel_left]

theorem left_support (hφ : HasCompactSupport φ) :
    ∃ S, IsCompact S ∧ ∀ x ∉ S, ∀ t : R.native.K, φ (t.val*x) = 0 := by
  obtain ⟨S,hS,h⟩ := common_support (K := R.native.K) hφ
  refine ⟨S,hS,fun x hx t ↦ ?_⟩
  simpa only [move,Subgroup.coe_one,inv_one,mul_one] using h x hx (t,1)

theorem left_average (m : LiftMultiplicity R) (hφ : φ ∈ testFunctions R.G)
    (hk : Continuous κ) (hf : FiniteKernel κ) :
    average R.dk R.native.K.subtype κ φ ∈ tests R := by
  apply left_mem m _ (left_finite hφ.2.continuous hk hf)
  obtain ⟨S,hS,h⟩ := left_support (R := R) hφ.1
  refine ⟨.intro hS ?_,fun n ↦ jets R.dk continuous_subtypeVal.isProperMap hk hφ.1 (hφ.2 n)⟩
  exact fun g hg ↦ by simp [average,h g hg]

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
