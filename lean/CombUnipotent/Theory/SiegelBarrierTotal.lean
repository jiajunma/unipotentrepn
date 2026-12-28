import CombUnipotent.Theory.SiegelBarrierInput

/-! # A sharp lower bound from the images of upper oscillators -/

noncomputable section

namespace BMSZ.Theory.SiegelBarrier
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelFrobenius
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open StarExact.IntegralTests
open SiegelSeed Diagonal.Forms
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
open SiegelResidual
variable (P : SiegelProblem)
open GoodIntegral.OscillatorChoice.Rallis
open SiegelLength

theorem total_chain (h : P.s ≠ .Cstar) (c : CW.ClosedRange) (b : Bounds P) :
    Chain (act P.factors) ⊥ ⊤ (SiegelCriterion.length P.s P.xs.sum) := by
  let e := fun i ↦ Classical.choice (copy P.factors i (SiegelBoundary.upper P))
  have hv (i) : ∃ v : P.family.space i, v ≠ 0 := by
    refine ⟨SiegelRankOne.vector P.family i,fun he ↦ (e i).nonzero ?_⟩
    rw [he,map_zero]
  have hc := c.upper P.factors
  have hc' := closed_of_sum P.factors hc
  have ha := SiegelTypes.separate P hc' (SiegelPowers.upper P)
  have hi := SiegelFrobenius.injective P.factors e hc' ha
  have ho := SiegelCriterion.exhaustive P.factors h e hc ha
    (SiegelLength.product P (coordinate P c) b)
  have ht := stage_chain (joint P.factors e) hv hi (compatible P.factors e) hc
  rwa [SiegelCriterion.count h,LinearMap.range_eq_top.mpr ho] at ht

theorem total_two (h : P.s = .B ∨ P.s = .D) (c : CW.ClosedRange) (b : Bounds P) :
    Chain (act P.factors) ⊥ ⊤ (P.xs.sum+1) := by
  have h' : P.s ≠ .Cstar := by rcases h with e|e <;> rw [e] <;> decide
  have ht := total_chain P h' c b
  rcases h with e|e <;> simpa only [e,SiegelCriterion.length] using ht

theorem covers (h : P.s = .B ∨ P.s = .D) (i j : Characters P.s) (hne : i ≠ j)
    (l : Characters P.s) : l = i ∨ l = j := by
  have p := i.isLt
  have q := j.isLt
  have r := l.isLt
  simp only [ite_eq_left h] at p q r
  have e : i.val ≠ j.val := fun he ↦ hne (Fin.ext he)
  exact (show l.val = i.val ∨ l.val = j.val by omega).imp Fin.ext Fin.ext

/-- Splitting the sharp product filtration forces both individual
bounds to be attained. -/
theorem sharp_two (h : P.s = .B ∨ P.s = .D) (c : CW.ClosedRange) (b : Bounds P)
    (i j : Characters P.s) (hne : i ≠ j)
    (hsum : width P.s P.xs.sum (P.factors.ψ i) + width P.s P.xs.sum (P.factors.ψ j) =
      P.xs.sum+1) :
    Chain (P.factors.series i).τ ⊥ ⊤ (width P.s P.xs.sum (P.factors.ψ i)) ∧
    Chain (P.factors.series j).τ ⊥ ⊤ (width P.s P.xs.sum (P.factors.ψ j)) := by
  obtain ⟨r,t,hr,ht,hle⟩ := SiegelLength.split (coordinate P c h i)
    (τ := (P.factors.series i).τ) (fun _ _ ↦ rfl) (include_action P.factors j)
    (include_surject P.factors i j (covers P h i j hne)) (left_inverse P.factors j).injective (total_two P h c b)
  rw [Submodule.map_top,LinearMap.range_eq_top.mpr (left_inverse P.factors i).surjective] at hr
  rw [Submodule.comap_top] at ht
  have hi := b i r hr
  have hj := b j t ht
  exact ⟨(show r = _ from le_antisymm hi (by omega)) ▸ hr,
    (show t = _ from le_antisymm hj (by omega)) ▸ ht⟩

end BMSZ.Theory.SiegelBarrier
