import CombUnipotent.Analysis.StarCompactPresent
import CombUnipotent.Analysis.SymplecticSummand

/-! # Characters on the two blocks in Lemma 7.9 -/

noncomputable section
namespace BMSZ.Analysis.StarExact
open MeasureTheory Topology QuotientDual

open Symplectic
variable {G H D E F U V X : Type*}
  [Group H] [Group G] [Group D] [MeasurableSpace G] {dg : Measure G}
  [TopologicalSpace G]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  [AddCommGroup F] [Module ℂ F]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U] [ContinuousConstSMul ℂ U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousConstSMul ℂ V]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [ContinuousConstSMul ℂ X]
  {B : Pairing U V} {j : G →* H} {ι : D →* H}
  {π : G →* (E →L[ℂ] E)} {J : Pairing E F}
  {a : H → U →L[ℂ] U} {b : H → V →L[ℂ] V} {t : D → X →L[ℂ] X}

def weighted (χ : H →* ℂ) (a : H → U →L[ℂ] U) (h : H) := χ h • a h

def weightedDual (χ : H →* ℂ) (b : H → V →L[ℂ] V) (h : H) := χ h⁻¹ • b h

theorem weighted_paired (χ : H →* ℂ) (P : QuotientDual.Paired a b B) :
    QuotientDual.Paired (weighted χ a) (weightedDual χ b) B := by
  refine ⟨P.continuous,P.left,P.right,?_⟩
  intro h u v
  change B u (χ h⁻¹ • b h v) = B (χ h⁻¹ • a h⁻¹ u) v
  rw [map_smul,map_smul,LinearMap.smul_apply,P.adjoint]

omit [ContinuousConstSMul ℂ V] in
theorem IntegralTests.Presents.weighted (χ : H →* ℂ) (γ : UnitaryCharacter G)
    (h : ∀ g, γ.val g = χ (j g))
    (P : IntegralTests.Presents dg (coefficients (γ.twist π) J) B (fun g ↦ a (j g))
      (fun y ↦ a (ι y)) t) :
    IntegralTests.Presents dg (coefficients π J) B (fun g ↦ StarExact.weighted χ a (j g))
      (fun y ↦ StarExact.weighted χ a (ι y)) (StarExact.weighted (χ.comp ι) t) := by
  apply P.twist (fun k ↦ χ (ι k))
  intro g x u y v
  change J (π g x) y * B (χ (j g) • a (j g) u) v =
    J (γ.val g • π g x) y * B (a (j g) u) v
  rw [map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,h,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,mul_comm (J (π g x) y)]
end BMSZ.Analysis.StarExact
