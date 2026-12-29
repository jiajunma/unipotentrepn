import CombUnipotent.Analysis.NativeRallisSpectrumLift

/-! # The prescribed circle in the native compact action -/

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

variable (e : GradeBasis R n) (u : F.Coordinates j)

theorem rotated_line (hp : R.CoverData) :
    ∃ d : ℝ → R.native.K, Direction d ∧ ∀ t, e.rotation u (d t) = turn r t := by
  obtain ⟨d,hd,h⟩ := line r (e.standard u) hp
  refine ⟨d,hd,fun t ↦ ?_⟩
  have hb : e.bottom u (d t) = (turn r t)ᴴ := by
    apply Matrix.mulVec_injective
    funext v
    have he := e.rotates_lower u (d t) ((e.frame u).basis v).val
    rw [h,e.basis_lower] at he
    refine he.symm.trans ?_
    have hy := (e.standard u).second (turn r t) ((e.frame u).basis v).val
    change _ = (turn r t)ᴴ *ᵥ e.lower ((e.frame u).basis v).val at hy
    rw [e.basis_lower] at hy
    exact hy
  rw [GradeBasis.rotation,hb,Matrix.conjTranspose_conjTranspose]

variable {ψ : u.frame.native.large →* ℂ} (B : ScalarSection u ψ Y) (hc : s = .Cstar) (hψ : u.frame.native.Natural ψ)

theorem pull (k : R.native.K) (t : ℝ) (hk : e.rotation u k = turn r t)
    (a : ℤ) (p : Polynomials n) :
    Y.τ k.val ((e.picture B hc hψ).embed false a p) =
      (turn r t).det ^ (-a - (n:ℤ)) • (e.picture B hc hψ).embed false a
        (Motion.apply (Motion.tensor (turn r t)) p) := by
  have ht (x) : (e.picture B hc hψ).coords (x*k) =
      (turn r t)ᵀ * (e.picture B hc hψ).coords x * turn r t := by
    rw [e.polynomial_coordinates,e.polynomial_coordinates,e.rotated,hk]
  rw [(e.picture B hc hψ).pullback_matrix false a p k (turn r t) ht,
    ← e.det_rotation u k,hk]
  rfl

end Circles
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
