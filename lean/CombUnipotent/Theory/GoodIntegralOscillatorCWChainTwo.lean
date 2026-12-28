import CombUnipotent.Theory.GoodIntegralOscillatorCWChainSplit
import CombUnipotent.Theory.GoodIntegralOscillatorCWFullChain

/-! # Both orthogonal scalar bounds are attained -/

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

open SiegelLength

theorem two (h : P.s = .B ∨ P.s = .D) (w : P.Rallis) (b : Bounds P)
    (l : Characters P.s) :
    Chain (P.factors.series l).τ ⊥ ⊤ (width P.s P.xs.sum (P.factors.ψ l)) := by
  obtain ⟨i,j,hij,hs⟩ := SiegelBarrier.sum P h
  have hc : P.s ≠ .Cstar := by rcases h with e|e <;> rw [e] <;> decide
  have full : Chain (act P.factors) ⊥ ⊤ (P.xs.sum+1) := by
    rcases h with e|e <;> simpa only [e,SiegelCriterion.length] using direct_chain P hc w
  have hi := ModuleOf.scalar (P.factors.normalized i) (P.factors.natural i) (.inl rfl)
  obtain ⟨r,t,hr,ht,hle⟩ := closure_split (series_module P.factors) hi
    (scalar_rank (P.factors.normalized i) hi)
    (SiegelLength.project P.factors i) (includeAt P.factors j)
    (fun _ _ ↦ rfl) (include_action P.factors j)
    (include_surject P.factors i j (SiegelBarrier.covers P h i j hij))
    (left_inverse P.factors j).injective full
  have hy : (⊤ : Submodule ℂ (P.factors.series i).X).topologicalClosure = ⊤ :=
    top_unique (Submodule.le_topologicalClosure _)
  rw [Submodule.map_top,LinearMap.range_eq_top.mpr (left_inverse P.factors i).surjective,hy]
    at hr
  rw [Submodule.comap_top] at ht
  have hi' := b i r hr
  have hj := b j t ht
  rcases SiegelBarrier.covers P h i j hij l with rfl|rfl
  · exact (show r = _ from le_antisymm hi' (by omega)) ▸ hr
  exact (show t = _ from le_antisymm hj (by omega)) ▸ ht

end Sharp
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
