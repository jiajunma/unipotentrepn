import CombUnipotent.Theory.GoodIntegralOscillatorCWUpperChain

/-! # The sharp bound on a product without coordinate closedness -/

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

open SiegelLength

theorem coordinates (h : P.s = .B ∨ P.s = .D) (i j : Characters P.s) (hij : i ≠ j)
    {n : ℕ} (full : Chain (act P.factors) ⊥ ⊤ n) :
    ∃ r t, Chain (P.factors.series i).τ ⊥ ⊤ r ∧
      Chain (P.factors.series j).τ ⊥ ⊤ t ∧ n ≤ r + t := by
  have hi := ModuleOf.scalar (P.factors.normalized i) (P.factors.natural i) (.inl rfl)
  obtain ⟨r,t,hr,ht,hle⟩ := Sharp.closure_split (series_module P.factors) hi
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
  exact ⟨r,t,hr,ht,hle⟩

theorem product_bound :
    AtMost (act P.factors) (SiegelCriterion.length P.s P.xs.sum) := by
  by_cases h : P.s = .B ∨ P.s = .D
  · obtain ⟨i,j,hij,hs⟩ := SiegelBarrier.sum P h
    intro n c
    obtain ⟨r,t,hr,ht,hle⟩ := coordinates P h i j hij c
    have e := hle.trans (Nat.add_le_add (bounds_all P i _ hr) (bounds_all P j _ ht))
    rw [hs] at e
    rcases h with d|d <;> simpa only [d,SiegelCriterion.length] using e
  exact SiegelLength.product P (fun h' ↦ (h h').elim) (bounds_all P)

theorem dense (hs : P.s ≠ .Cstar) (e : ∀ i, Copy P.factors i) :
    (SiegelFrobenius.joint P.factors e).range.topologicalClosure = ⊤ := by
  have h := full_upper P e
  rw [SiegelCriterion.count hs] at h
  by_contra he
  have ht : Subrepresentation (act P.factors) ⊤ :=
     ⟨by rw [Submodule.top_coe]; exact isClosed_univ,fun _ _ _ ↦ Submodule.mem_top⟩
  exact (Nat.not_succ_le_self _) (product_bound P _ (h.step (lt_top_iff_ne_top.mpr he) ht))

end Exact
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
