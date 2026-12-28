import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedOrderRows

/-! # Finite order bounds on left compact-finite inputs -/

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

open Filter Topology

variable {S : Set R.G} {T : testFunctions R.G →ₗ[ℂ] ℂ}

theorem readJet_vanish (f : testFunctions R.G)
    (hS : IsClosed S) (hs : Function.support f.val ⊆ S) (w : Word R) :
    ∀ x ∉ S, readJet w f x = 0 := by
  induction w with
  | nil =>
      intro x hx
      change f.val x = 0
      by_contra hn
      exact hx (hs hn)
  | cons d w ih =>
    intro x hx
    have hd : Direction d.val := d.prop
    have ht : Tendsto (fun t ↦ x * d.val t) (𝓝 0) (𝓝 x) := by
      simpa only [Pi.mul_apply,hd.zero,mul_one] using!
        (continuous_const.mul hd.cont : Continuous (fun t ↦ x * d.val t)).tendsto 0
    have he : (fun t ↦ readJet w f (x*d.val t)) =ᶠ[𝓝 0] fun _ ↦ 0 := by
      filter_upwards [ht (hS.isOpen_compl.mem_nhds hx)] with t h
      exact ih _ h
    exact (readJet_deriv f w d x).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq he)

theorem finiteOrder_of_domination [CompactSpace S] (I : Finset (Word R)) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ f, ‖T f‖ ≤ M * ‖sampleJets I S f‖) :
    FiniteOrder T := by
  intro U hU
  refine ⟨I,M,hM,fun f B hB hs hb ↦ (h f).trans ?_⟩
  rw [mul_comm B]
  apply mul_le_mul_of_nonneg_left _ hM
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro w
  apply (ContinuousMap.norm_le _ hB).mpr
  intro x
  change ‖readJet w.val f x.val‖ ≤ B
  by_cases hx : x.val ∈ U
  · exact hb w.val w.prop x.val hx
  rwa [readJet_vanish f hU.isClosed hs w.val x hx,norm_zero]

/-- Continuity tested only on left compact-finite inputs. -/
def FiniteBound (t : tests R →ₗ[ℂ] ℂ) : Prop :=
  ∀ S : Set R.G, IsCompact S → ∃ I : Finset (Word R), ∃ M : ℝ, 0 ≤ M ∧
    ∀ (f : tests R) (B : ℝ), 0 ≤ B → Function.support f.val ⊆ S →
      (∀ w ∈ I, ∀ x ∈ S, ‖readJet w (restrict R f) x‖ ≤ B) → ‖t f‖ ≤ B * M

theorem FiniteOrder.finiteBound (h : FiniteOrder T) :
    FiniteBound (T.comp (restrict R)) := by
  intro U hU
  obtain ⟨I,M,hM,h⟩ := h U hU
  exact ⟨I,M,hM,fun f ↦ h (restrict R f)⟩

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
