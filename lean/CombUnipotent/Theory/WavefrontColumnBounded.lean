import CombUnipotent.Theory.WavefrontColumnLocal
import CombUnipotent.Theory.WavefrontColumnWindow

/-! # The induced constant-term pullback is also of order zero -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)

variable (d : TraceTests u)

theorem constant_order {T : d.source.test →ₗ[ℂ] ℂ} (hT : OrderZero T) :
    OrderZero (T.comp (d.constant u)) := by
  intro S hS
  obtain ⟨L,M,hL,hM,h⟩ := term_window u d hS
  obtain ⟨C,hC,he⟩ := hT L hL
  refine ⟨M*C,mul_nonneg hM hC,fun f B hB hs hb ↦ ?_⟩
  obtain ⟨h₁,h₂⟩ := h f B hB hs hb
  rw [← mul_assoc]
  exact he _ _ (mul_nonneg hB hM) h₁ h₂

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
