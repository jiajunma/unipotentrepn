import CombUnipotent.Theory.GoodIntegralOscillatorCWChainMap

/-! # Sharp filtrations from the direct and residual Rallis comparisons -/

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
namespace Sharp
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large
variable (P : SiegelProblem)

theorem upper_chain : Chain (piAct P.family.action) ⊥ ⊤ (Fintype.card (Cases P.s P.xs)) := by
  have h (i) : ∃ v : P.family.space i, v ≠ 0 := by
    obtain ⟨e⟩ := copy P.factors i (SiegelBoundary.upper P)
    exact ⟨SiegelRankOne.vector P.family i,fun hv ↦ e.nonzero (by rw [hv,map_zero])⟩
  let z := ContinuousLinearMap.id ℂ (∀ i, P.family.space i)
  have hz : z.ker = ⊥ := LinearMap.ker_eq_bot.mpr (fun _ _ he ↦ he)
  have t := layer_chain (σ := P.family.action) (π := piAct P.family.action)
    z h (fun x ↦ ⟨x,rfl⟩) (fun _ _ ↦ rfl)
  rwa [hz] at t

theorem direct_chain (hs : P.s ≠ .Cstar) (h : P.Rallis) :
    Chain (act P.factors) ⊥ ⊤ (SiegelCriterion.length P.s P.xs.sum) := by
  cases h with
  | residual he => exact (hs he).elim
  | direct _ f hf e =>
    have hc := closed_map f hf.1 (upper_module P.family).frechet
      (series_module P.factors).frechet ((Set.range_eq_univ.mpr hf.2).symm ▸ isClosed_univ)
    have he := chain_map (u := act P.factors) f hf.1 hc e (upper_chain P)
    rwa [Submodule.map_top,LinearMap.range_eq_top.mpr hf.2,SiegelCriterion.count hs] at he

theorem residual_chain (hs : P.s = .Cstar) (h : P.Rallis) :
    Chain (SiegelResidual.factor P.factors).τ ⊥ ⊤ (P.xs.sum+1) := by
  cases h with
  | direct he => exact (he hs).elim
  | residual _ Z _ f p hi hf hp he e =>
    obtain ⟨L,⟨B⟩⟩ := Directional.reciprocal_exists (chart P.factors)
      (P.factors.natural _).continuous
    have hd (r) : ∃ v : Z.space r, v ≠ 0 := by
      obtain ⟨z⟩ := SiegelResidual.image P.factors Z B r (SiegelBoundary.lower P hs Z)
      exact ⟨SiegelResidual.gamma Z r,fun hz ↦ z.nonzero (by rw [hz,map_zero])⟩
    have hc : IsClosed (f.range : Set (SiegelResidual.factor P.factors).X) := by
      rw [← he]
      exact p.isClosed_ker
    have hcl := closed_map f hi (upper_module P.family).frechet
      (factor_module P.factors).frechet hc
    have h₁ := chain_map f hi hcl hf (upper_chain P)
    have h₂ := layer_chain (σ := SiegelResidual.row Z) p hd hp e
    rw [Submodule.map_top,← he] at h₁
    have hx := concatenate h₁ h₂
    have hb : P.xs.sum % 2 = 0 := by simpa [hs] using P.setup.parity
    rwa [both_counts hs P.setup.size hb] at hx

end Sharp
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
