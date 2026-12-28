import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedJetKernel

/-! # The left compact-finite tests are dense in every finite jet norm -/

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

attribute [local instance] locally σfinite

theorem sampled_density (f : testFunctions R.G) (I : Finset (Word R))
    {S : Set R.G} (hS : IsCompact S)
    (ho : ∀ x ∉ S, ∀ k : R.native.K, f.val (k.val*x) = 0)
    (Z : Submodule ℂ (Samples I S))
    (hZ : ∀ g : tests R, (∀ x ∉ S, g.val x = 0) → sampleJets I S (restrict R g) ∈ Z) :
    sampleJets I S f ∈ Z.topologicalClosure := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let M : ↥I → C(R.native.K × S,ℂ) := fun w ↦
    ⟨fun z ↦ readJet w.val f (z.1.val * z.2.val),(readJet_continuous f w.val).comp
      ((continuous_subtypeVal.comp continuous_fst).mul
        (continuous_subtypeVal.comp continuous_snd))⟩
  let F : R.native.K → Samples I S := fun k w ↦ (M w).curry k
  have hF : Continuous F := continuous_pi fun w ↦ (M w).curry.continuous
  have e : sampleJets I S f = F 1 := by
    ext w x
    change readJet w.val f x = readJet w.val f ((1 : R.native.K).val * x.val)
    rw [Subgroup.coe_one,one_mul]
  rw [e]
  apply detect R.dk Z hF _ 1
  intro κ hκ hr
  let g : tests R := ⟨average R.dk R.native.K.subtype κ f.val,left_average f.prop hκ hr⟩
  have hs (x) (hx : x ∉ S) : g.val x = 0 := by simp [g,average,ho x hx]
  suffices sampleJets I S (restrict R g) = ∫ k, κ k • F k ∂R.dk by
    rw [← this]
    exact hZ g hs
  ext w x
  have hi : Integrable (fun k ↦ κ k • F k) R.dk :=
    (hκ.smul hF).integrable_of_hasCompactSupport (.of_compactSpace _)
  let L : Samples I S →L[ℂ] ℂ := (ContinuousMap.evalCLM ℂ x).comp (ContinuousLinearMap.proj w)
  change readJet w.val (restrict R ⟨_,left_average f.prop hκ hr⟩) x =
    L (∫ k, κ k • F k ∂R.dk)
  rw [readJet_average f _ hκ hr,← L.integral_comp_comm hi]
  change (∫ k : R.native.K, readJet w.val f (k.val*x.val) * κ k ∂R.dk) =
    ∫ k : R.native.K, κ k * readJet w.val f (k.val*x.val) ∂R.dk
  simp only [mul_comm]

theorem FiniteOrder.detect {T : testFunctions R.G →ₗ[ℂ] ℂ}
    (hT : FiniteOrder T) (h : T.comp (restrict R) = 0) : T = 0 := by
  apply LinearMap.ext
  intro f
  obtain ⟨S,hS,ho⟩ := left_support (R := R) f.prop.1
  obtain ⟨I,M,_,hb⟩ := hT S hS
  have hf (x) (hx : x ∉ S) : f.val x = 0 := by
    simpa only [Subgroup.coe_one,one_mul] using ho x hx 1
  apply jetKernel_closure hS hb f hf
  exact sampled_density f I hS ho _ fun g hg ↦
    ⟨restrict R g,hg,rfl,DFunLike.congr_fun h g⟩

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
