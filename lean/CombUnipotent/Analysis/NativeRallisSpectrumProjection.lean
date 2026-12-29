import CombUnipotent.Analysis.NativeRallisSpectrumForm

/-! # Continuous Haar projections onto finite-dimensional compact submodules -/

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


variable [FiniteDimensional ℂ V]

def pivotEquiv (V : Submodule ℂ Y.X) [FiniteDimensional ℂ V] :
    V ≃ₗ[ℂ] (Fin (finrank ℂ V) → ℂ) :=
  LinearEquiv.ofBijective _ (pivots_bijective S (V := V))

def project (V : Submodule ℂ Y.X) [FiniteDimensional ℂ V] : Y.X →L[ℂ] Y.X :=
  V.subtypeL.comp ((pivotEquiv S V).symm.toLinearMap.toContinuousLinearMap.comp (pivots S V))

theorem project_mem (x : Y.X) : project S V x ∈ V :=
  ((pivotEquiv S V).symm (pivots S V x)).prop

theorem project_pair (x v : Y.X) (hv : v ∈ V) :
    pair S v (project S V x) = pair S v x :=
  matched S (V := V) ((pivotEquiv S V).apply_symm_apply (pivots S V x)) v hv

theorem project_unique (x w : Y.X) (hw : w ∈ V)
    (h : ∀ v ∈ V, pair S v w = pair S v x) : project S V x = w := by
  apply sub_eq_zero.mp
  apply definite S
  have he : project S V x - w ∈ V := V.sub_mem (project_mem _ _) hw
  rw [map_sub,sub_eq_zero,project_pair S x _ he,h _ he]

theorem project_id {x : Y.X} (hx : x ∈ V) : project S V x = x :=
  project_unique S x x hx fun _ _ ↦ rfl

theorem project_commutes (hs : SiegelBarrier.Stable Y V) :
    Commutes Y (project S V).toLinearMap := by
  intro k x
  apply project_unique S _ _ (hs _ _ (project_mem _ _))
  intro v hv
  have h (y) : pair S v (Y.τ k.val y) = pair S (Y.τ (k⁻¹).val v) y := by
    rw [adjoint,inv_inv]
  rw [h,h,project_pair S x _ (hs _ _ hv)]

theorem ker_stable (hs : SiegelBarrier.Stable Y V) :
    SiegelBarrier.Stable Y (project S V).ker := by
  intro k x hx
  change project S V (Y.τ k.val x) = 0
  exact (project_commutes S hs k x).trans ((congrArg (Y.τ k.val)
    (show project S V x = 0 from hx)).trans (map_zero _))
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
