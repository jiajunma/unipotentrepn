import CombUnipotent.Analysis.NativeRallisSpectrumStrict

/-! # Averaging the rank-one operator of a compact vector -/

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


def coefficient (v x : Y.X) (k : R.native.K) : ℂ := pair S (Y.τ k.val v) x

include hm

theorem coefficient_cont (v x : Y.X) : Continuous (coefficient S v x) := by
  have h := ((testAt S x).continuous.comp (hm.compact v)).star
  exact h.congr (fun k ↦ (pair_symm S _ _).symm)

theorem coefficient_integrable (v x : Y.X) (L : Y.X →L[ℂ] ℂ) :
    Integrable (fun k : R.native.K ↦ coefficient S v x k * L (Y.τ k.val v)) R.dk :=
  ((coefficient_cont S hm v x).mul (L.continuous.comp (hm.compact v))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem averaged (v : Y.X) :
    ∃ J : Y.X →ₗ[ℂ] Y.X, Commutes Y J ∧ ∀ x (L : Y.X →L[ℂ] ℂ),
      L (J x) = ∫ k : R.native.K, coefficient S v x k * L (Y.τ k.val v) ∂R.dk := by
  have h := accepts_compact (dk := R.dk) (σ := fun g ↦ Y.τ g) (i := fun k : R.native.K ↦ k.val)
    hm.compact
  choose J he₀ using fun x ↦ h (coefficient S v x) (coefficient_cont S hm v x) v
  have he (x) (L : Y.X →L[ℂ] ℂ) : L (J x) =
      ∫ k : R.native.K, coefficient S v x k * L (Y.τ k.val v) ∂R.dk := he₀ x L
  have hadd (x y : Y.X) : J (x+y) = J x + J y := by
    apply S.inj
    ext1 a
    let L := (ContinuousMap.evalCLM ℂ a).comp S.compact
    change L (J (x+y)) = L (J x + J y)
    rw [map_add,he,he,he,← integral_add (coefficient_integrable S hm v x L)
      (coefficient_integrable S hm v y L)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    simp only [coefficient,map_add,add_mul]
  have hmul (c : ℂ) (x : Y.X) : J (c • x) = c • J x := by
    apply S.inj
    ext1 a
    let L := (ContinuousMap.evalCLM ℂ a).comp S.compact
    change L (J (c • x)) = L (c • J x)
    rw [map_smul,smul_eq_mul,he,he,← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    simp only [coefficient,map_smul,smul_eq_mul,mul_assoc]
  refine ⟨⟨⟨J,hadd⟩,hmul⟩,?_,he⟩
  intro k x
  apply S.inj
  ext1 a
  let L := (ContinuousMap.evalCLM ℂ a).comp S.compact
  change L (J (Y.τ k.val x)) = L.comp (Y.τ k.val) (J x)
  rw [he,he,← integral_mul_left_eq_self
    (fun b : R.native.K ↦ coefficient S v (Y.τ k.val x) b * L (Y.τ b.val v)) k]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b ↦ ?_)
  change pair S (Y.τ (k.val * b.val) v) (Y.τ k.val x) * L (Y.τ (k.val * b.val) v) =
    pair S (Y.τ b.val v) x * L (Y.τ k.val (Y.τ b.val v))
  rw [map_mul]
  change pair S (Y.τ k.val (Y.τ b.val v)) (Y.τ k.val x) * _ = _
  rw [SiegelBarrier.adjoint]
  change pair S _ ((Y.τ k.val⁻¹ * Y.τ k.val) x) * _ = _
  rw [← map_mul,inv_mul_cancel,map_one]
  rfl
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
