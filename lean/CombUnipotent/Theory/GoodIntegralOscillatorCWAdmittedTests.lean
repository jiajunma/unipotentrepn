import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmitted

/-! # A common compact-finite test space on the admissible objects -/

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

open Relation.Kernel

def tests (R : ClassicalGroup) : Submodule ℂ (R.G → ℂ) :=
  testFunctions R.G ⊓ StarExact.Decay.finiteSpace R.native.K.subtype (Relation.Kernel.left R)

def restrict (R : ClassicalGroup) : tests R →ₗ[ℂ] testFunctions R.G :=
  Submodule.inclusion fun _ h ↦ h.1

theorem finite_test (a : Admitted R A) {φ : R.G → ℂ}
    (hφ : φ ∈ Relation.Kernel.functions R) : Nonempty (Operator A φ) := by
  obtain ⟨T,hT⟩ := a.1.scalar_test hφ.1 hφ.2.1
  obtain ⟨κ,hκ,hv⟩ := Relation.Kernel.reproduce hφ
  obtain ⟨S,hS,hs⟩ := a.2 (fun k ↦ κ k⁻¹)
    (hκ.1.comp continuous_inv) (inverse_kernel hκ.2)
  have := a.1.dual
  refine ⟨T,Submodule.finiteDimensional_of_le (S₂ := S) ?_,
    fun x L ↦ (hT x L).1,fun x L ↦ (hT x L).2⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy,he⟩ := hs (T x)
  suffices T x = y by exact this.symm ▸ hy
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  rw [(hT x L).2,he,integral_reproduce hφ hκ.1 hv
    (show Continuous (fun g ↦ L (A.act g x)) from L.continuous.comp (a.1.strong x))]
  rw [← integral_inv_eq_self (fun k ↦ κ k *
    ∫ g, φ g * L (A.act (R.native.K.subtype k * g) x) ∂R.dg) R.dk]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun k ↦ ?_
  dsimp only
  rw [map_inv]
  apply congrArg (κ k⁻¹ * ·)
  let M := L.comp (operators A (R.native.K.subtype k)⁻¹)
  refine Eq.trans ?_ (hT x M).2.symm
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun g ↦ ?_
  dsimp only
  change φ g * L (operators A (_ * g) x) = _
  rw [map_mul]
  rfl

def evaluation (a : Admitted R A) (φ : tests R) : Operator A φ.val :=
  (finite_test a ⟨φ.prop.1.2.continuous,φ.prop.1.1,φ.prop.2⟩).some

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
