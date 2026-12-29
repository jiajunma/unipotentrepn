import CombUnipotent.Theory.GoodIntegralOscillatorCWHeckeWeak
import CombUnipotent.Analysis.NativeRallisSpectrumAverage

/-! # Trace of a rank-one compact average without a choice of Hilbert norm -/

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


open CW.Images.MatrixFamily

theorem invariant_pair (k : R.native.K) (v x : Y.X) :
    pair S (Y.τ k.val v) (Y.τ k.val x) = pair S v x := by
  rw [SiegelBarrier.adjoint]
  change pair S v ((Y.τ k.val⁻¹ * Y.τ k.val) x) = _
  rw [← map_mul,inv_mul_cancel,map_one]
  rfl

variable (ha : CountableTypes Y) (hV : Simple Y V)
include ha hm hV

theorem scalar_average (v : Y.X) :
    ∃ z : ℂ, ∀ x ∈ V, ∀ L : Y.X →L[ℂ] ℂ,
      z * L x = ∫ k : R.native.K, coefficient S v x k * L (Y.τ k.val v) ∂R.dk := by
  obtain ⟨J,hJ,he⟩ := averaged S hm v
  obtain ⟨z,hz⟩ := eigen hV hJ ha
  refine ⟨z,fun x hx L ↦ ?_⟩
  rw [← he,hz x hx,map_smul,smul_eq_mul]


theorem trace_average {v : Y.X} (hv : v ∈ V) :
    ∃ z : ℂ, z * (finrank ℂ V : ℂ) = (R.dk.real Set.univ:ℂ) * pair S v v ∧
      ∀ x ∈ V, ∀ L : Y.X →L[ℂ] ℂ,
        z * L x = ∫ k : R.native.K, coefficient S v x k * L (Y.τ k.val v) ∂R.dk := by
  have := hV.finite
  obtain ⟨z,hz⟩ := scalar_average S hm ha hV v
  let u (k : R.native.K) : V := ⟨_,hV.stable k v hv⟩
  let J (k : R.native.K) : Module.End ℂ V :=
    ((pair S (u k).val).domRestrict V).smulRight (u k)
  let prV := (component S hV).codRestrict V (component_mem S hV)
  have hprV (x : Y.X) (hx : x ∈ V) : prV x = ⟨x,hx⟩ := Subtype.ext (component_id S hV hx)
  have hw : WeakSum R.dk J (z • (LinearMap.id : Module.End ℂ V)) := by
    apply WeakSum.endomorphism
    intro x L
    let A := L.toContinuousLinearMap.comp prV
    have he (k : R.native.K) : L (J k x) = coefficient S v x.val k * A (Y.τ k.val v) := by
      change L (coefficient S v x.val k • u k) = _ * L (prV _)
      rw [map_smul,smul_eq_mul,hprV _ (hV.stable _ _ hv)]
    simp only [he]
    refine ⟨coefficient_integrable S hm v x.val A,?_⟩
    change _ = L (z • x)
    rw [← hz x.val x.prop A,map_smul,smul_eq_mul]
    change z * L (prV x.val) = _
    rw [hprV x.val x.prop]
  have htr (k) : LinearMap.trace ℂ V (J k) = pair S v v :=
    (LinearMap.trace_smulRight _ _).trans (invariant_pair S k v v)
  have ht := (hw (LinearMap.trace ℂ V)).2
  simp only [htr,integral_const,map_smul,LinearMap.trace_id,smul_eq_mul] at ht
  refine ⟨z,?_,hz⟩
  rw [← ht]
  exact Complex.real_smul
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
