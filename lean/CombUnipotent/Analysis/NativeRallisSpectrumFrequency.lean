import CombUnipotent.Analysis.NativeRallisSpectrumGenerator
import CombUnipotent.Analysis.NativeRallisSpectrumMass

/-! # Repeated integration by parts in a fixed compact direction -/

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

variable (hm : CW.ModuleOf R Y.τ)


variable {d : ℝ → R.native.K} {D : Y.X →L[ℂ] Y.X}
    (hd : Direction d) (hD : Generates Y d D)
    {v : Y.X} {z : ℂ} (hz : D v = z • v)

include hd hD hz

theorem frequency (x : Y.X) (m : ℕ) :
    pair S v (((1+D)^m) x) = (1-conj z)^m * pair S v x := by
  induction m with
  | zero => rw [pow_zero,pow_zero,one_mul]; rfl
  | succ m ih =>
    rw [pow_succ',pow_succ']
    let w := ((1+D)^m) x
    change pair S v (w + D w) = _
    rw [map_add,integration_by_parts S hd hD,hz,map_smulₛₗ,
      LinearMap.smul_apply,smul_eq_mul]
    change pair S v w = _ at ih
    rw [ih]
    ring

omit hz in
include hm in
theorem frequency_bound (x : Y.X) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Y.X) (z : ℂ), D v = z • v → ∀ k : R.native.K,
      ‖1-conj z‖^m * ‖pair S (Y.τ k.val v) x‖ ≤ C * (∫ a, ‖S.compact v a‖ ∂R.dk) := by
  let f (k : R.native.K) := S.compact (((1+D)^m) (Y.τ (k⁻¹).val x))
  have hf : Continuous f := S.compact.continuous.comp
    (((1+D)^m).continuous.comp ((hm.compact x).comp continuous_inv))
  obtain ⟨C,hC⟩ := (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous hf
  refine ⟨max C 0,le_max_right _ _,fun w c hw k ↦ ?_⟩
  rw [SiegelBarrier.adjoint,← norm_pow,← norm_mul,← frequency S hd hD hw]
  refine le_trans (coefficient_bound S w _) ?_
  rw [mul_comm (mass S w)]
  exact mul_le_mul_of_nonneg_right ((hC k).trans (le_max_left C 0)) (mass_nonneg S w)
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
