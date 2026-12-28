import CombUnipotent.Theory.GoodIntegralOscillatorCWLowerWeight

/-! # Orthogonality by direct compact averaging on the lower row -/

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
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
open SiegelResidual
open SiegelFrobenius Family.SiegelFactors
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open SiegelSeed Diagonal.Forms
namespace Exact
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large
variable (P : SiegelProblem)
variable (Z : P.family.Residue (Lower P.xs)) {L : Sections P.R} (B : Dual P.factors L)
  (r : Lower P.xs)

theorem orthogonal (e : Image P.factors Z B r) (χ : P.R.native.K →* ℂ)
    (ht : Continuous χ) (hn : ∀ v, (∀ a : P.R.native.K,
      SiegelResidual.row Z r a.val v = χ a • v) → v = 0)
    (x : (SiegelResidual.factor P.factors).X) (c : ℂ)
    (hx : ∀ a, (SiegelResidual.chart P.factors).compact x a = (χ a)⁻¹ * c)
    (w : Z.space r) : SiegelResidual.integral P.factors Z B r e w x = 0 := by
  let : UniformSpace (Z.space r) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (Z.space r) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (Z.space r) := QuotientAddGroup.completeSpace_right _
    (relations (Symplectic.source (Z.d r).ambient)).toAddSubgroup
  let T := fun a : P.R.native.K ↦ (χ a)⁻¹ • SiegelResidual.row Z r a.val
  have hc (v) : Continuous fun a ↦ T a v :=
    (ht.inv₀ (SiegelFourier.nonzero _)).smul ((strong_row Z r v).comp continuous_subtypeVal)
  have hm (a b v) : T a (T b v) = T (a*b) v := by
    let ρ := residual (Z.d r).ambient
    change (χ a)⁻¹ • ρ a.val ((χ b)⁻¹ • ρ b.val v) = (χ (a*b))⁻¹ • ρ (a*b).val v
    rw [map_smul,Subgroup.coe_mul,map_mul,map_mul,mul_inv_rev,smul_smul,mul_comm]
    rfl
  obtain ⟨y,hy,hr⟩ := SiegelRankOne.fixed_mean (R := P.R) T hc hm w
  have hz : y = 0 := by
    apply hn
    intro a
    have ha := congrArg (fun z ↦ χ a • z) (hy a)
    change χ a • ((χ a)⁻¹ • SiegelResidual.row Z r a.val y) = _ at ha
    rwa [smul_inv_smul₀ (SiegelFourier.nonzero _ _)] at ha
  let φ := (ContinuousMap.evalCLM ℂ (M := ℂ) 1).comp (B.compact.comp e.map)
  have he := (hr φ).2
  rw [SiegelResidual.integral_apply]
  have he' (a) : (SiegelResidual.chart P.factors).compact x a * B.compact (e.map w) a =
      c * φ (T a w) := by
    rw [hx]
    change _ = c * B.compact (e.map ((χ a)⁻¹ • SiegelResidual.row Z r a.val w)) 1
    rw [map_smul e.map,e.equivariant,map_smul B.compact,smul_apply,smul_eq_mul,
      ← B.translate,Subgroup.subtype_apply]
    ring
  simp_rw [he']
  rw [integral_const_mul,← he,hz,map_zero,mul_zero]

end Exact
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
