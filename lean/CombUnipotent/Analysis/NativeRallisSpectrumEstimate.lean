import CombUnipotent.Analysis.NativeRallisSpectrumFrequency
import CombUnipotent.Analysis.NativeRallisSpectrumKernel

/-! # Decay of compact projections in finite families of directions -/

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


variable (ha : CountableTypes Y)
include hm ha

theorem component_bound {d : ℝ → R.native.K} {D : Y.X →L[ℂ] Y.X}
    (hd : Direction d) (hD : Generates Y d D) (x : Y.X) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V (hV : Simple Y V) v, v ∈ V → v ≠ 0 →
      ∀ z : ℂ, D v = z • v →
        ‖1-conj z‖^m * ‖S.compact (component S hV x)‖ ≤ finrank ℂ V * C := by
  obtain ⟨C,hC,h⟩ := frequency_bound S hm hd hD x m
  refine ⟨C,hC,fun V hV v hv hn z hz ↦ ?_⟩
  have hc : ∀ k, ‖coefficient S v ((1-conj z)^m • x) k‖ ≤ C * mass S v := by
    intro k
    rw [coefficient,map_smul,norm_smul,norm_pow]
    exact h v z hz k
  have he := uniform_estimate S hm ha hV hv hn _ hC hc
  rwa [map_smul,map_smul,norm_smul,norm_pow] at he

theorem simultaneous {n : ℕ} (x : Y.X) (m : ℕ)
    (d : Fin n → ℝ → R.native.K) (D : Fin n → Y.X →L[ℂ] Y.X)
    (hd : ∀ i, Direction (d i)) (hD : ∀ i, Generates Y (d i) (D i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i V (hV : Simple Y V) v, v ∈ V → v ≠ 0 →
      ∀ z : ℂ, D i v = z • v →
        ‖1-conj z‖^m * ‖S.compact (component S hV x)‖ ≤ finrank ℂ V * C := by
  choose c hc he using fun i ↦ component_bound S hm ha (hd i) (hD i) x m
  refine ⟨∑ i, c i,Finset.sum_nonneg fun i _ ↦ hc i,fun i V hV v hv hn z hz ↦ ?_⟩
  exact le_trans (he i V hV v hv hn z hz) (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun i _ ↦ hc i) (Finset.mem_univ i)) (Nat.cast_nonneg _))
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
