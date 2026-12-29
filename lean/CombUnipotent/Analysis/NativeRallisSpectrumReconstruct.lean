import CombUnipotent.Analysis.NativeRallisSpectrumSeries

/-! # Reconstruction in the original smooth induced representation -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open OscillatorChoice.Rallis Family Family.SiegelFactors OpenCell OpenCell.Compact
open StarExact.IntegralTests Topology
open CW.Images SiegelFrobenius
open scoped Classical

attribute [local instance] Two.model_poly QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open Diagonal.Forms SiegelResidual
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large

open MeasureTheory QuotientDual StarExact BMSZ.Analysis.Positive
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar
open scoped ComplexConjugate

open Theory.SiegelBarrier (Simple Stable)
open Module
namespace ScalarSpectrum
variable {R : ClassicalGroup} {Y : Sections R}

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {j : Cases s xs} {u : F.Coordinates j}
  {ψ : u.frame.native.large →* ℂ} (S : ScalarSection u ψ Y)
  {V W : Submodule ℂ Y.X}

open Theory.SiegelBarrier (pair definite adjoint)


variable {b : Types Y → ℂ} (ha : Absolute S b) (hc : Continuous ψ)
include ha hc

theorem regularity (m : ℕ) (x : Y.X) :
    Extension.order {d | Direction d} (expansion S b x) m := by
  induction m generalizing x with
  | zero => exact (expansion S b x).continuous
  | succ m ih =>
    refine ⟨(expansion S b x).continuous,fun d hd ↦ ?_⟩
    obtain ⟨A,hA⟩ := generator S hc hd
    exact ⟨_,ih (A x),series_derivative S ha hd hA x⟩

theorem reconstruct (x : Y.X) : ∃ y, S.compact y = expansion S b x := by
  apply (S.full _).mpr
  refine ⟨fun m ↦ regularity S ha hc m x,fun a k ↦ ?_⟩
  rw [series_apply S ha,series_apply S ha,← tsum_mul_left]
  apply tsum_congr
  intro W
  have h := ((S.full _).mp (Set.mem_range_self (component S W.prop x))).2 a k
  simp only [term,smul_apply,smul_eq_mul,h]
  exact mul_left_comm _ _ _
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
