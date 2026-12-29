import CombUnipotent.Analysis.NativeRallisSpectrumCircle

/-! # Continuity and composition of the two graded rotations -/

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

open Tube Fischer Fischer.Skew Fischer.Skew.Compact
open scoped Matrix
open Complex (I)
variable {n : ℕ}

namespace Circles
variable (r : Point (Fin n))

open SiegelSeed ClassicalSpace
variable {E : SiegelGraph.Frame u (Point (Fin n))} (h : Tube.Standard E)

theorem block_zero (x : R.V) : h.diagonal (turn r 0) x = x := by
  apply h.separate
  · rw [h.first,turn_zero,Matrix.transpose_one,Matrix.one_mulVec]
  rw [h.second,turn_zero,Matrix.conjTranspose_one,Matrix.one_mulVec]

theorem block_mul (s t : ℝ) (x : R.V) :
    h.diagonal (turn r (s+t)) x = h.diagonal (turn r s) (h.diagonal (turn r t) x) := by
  rw [add_comm,turn_mul]
  apply h.separate
  · rw [h.first,h.first,h.first,Matrix.transpose_mul,Matrix.mulVec_mulVec]
  rw [h.second,h.second,h.second,Matrix.conjTranspose_mul,Matrix.mulVec_mulVec]

theorem block_cont (x : R.V) (f : R.V →ₗ[ℂ] ℂ) :
    Continuous (fun t ↦ f (h.diagonal (turn r t) x)) := by
  let g := f.comp h.split.symm.toLinearMap
  change Continuous (fun t ↦ g ((turn r t)ᵀ *ᵥ E.top x,(turn r t)ᴴ *ᵥ E.bottom x))
  apply g.continuous_of_finiteDimensional.comp
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply]
    exact continuous_finsetSum _ (fun k _ ↦ (turn_cont r k i).mul continuous_const)
  apply continuous_pi
  intro i
  simp only [turn_star,Matrix.mulVec,dotProduct]
  exact continuous_finsetSum _ (fun k _ ↦
    ((turn_cont r i k).comp continuous_neg).mul continuous_const)

end Circles
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
