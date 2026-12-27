import CombUnipotent.Analysis.IntegralTenAmbient
import CombUnipotent.Analysis.StarCompactRange

/-! # A finite block for comparing invariant Hermitian forms -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {G : Type*} [Group G] {X : Type u} [AddCommGroup X] [Module ℂ X]
  [TopologicalSpace X] {t : G →* (X →L[ℂ] X)} {B : Form X}

variable {C : Form X}
namespace Metric

variable (b : UnitaryForm (fun g ↦ t g) B) (c : UnitaryForm (fun g ↦ t g) C)

def functional (y : X) : X →L[ℂ] ℂ :=
  ⟨B y,b.continuous.comp (continuous_const.prodMk continuous_id)⟩

include b in
theorem injective : Function.Injective B := by
  intro x y e
  by_contra hn
  have h := b.positive (x-y) (sub_ne_zero.mpr hn)
  rw [map_sub B,e,sub_self,LinearMap.zero_apply] at h
  exact (lt_irrefl _ h)

variable {K : Type*} [Group K] {i : K →* G}
variable [TopologicalSpace K] [MeasurableSpace K] [IsTopologicalGroup K] [BorelSpace K]
  [CompactSpace K] {dk : Measure K} [IsFiniteMeasure dk]
  [dk.IsMulRightInvariant] [dk.IsOpenPosMeasure]
 [dk.IsInvInvariant]

def Average (dk : Measure K) (i : K →* G) (t : G →* (X →L[ℂ] X)) (κ : K → ℂ)
    (v : X → X) : Prop :=
  ∀ x (L : X →L[ℂ] ℂ), L (v x) = ∫ k, κ k * L (t (i k)⁻¹ x) ∂dk

omit [CompactSpace K] [IsFiniteMeasure dk] [dk.IsMulRightInvariant] [dk.IsOpenPosMeasure] in
include b in
theorem adjoint {κ : K → ℂ} {v w : X → X}
    (hv : Average dk i t κ v) (hw : Average dk i t (fun k ↦ conj (κ k⁻¹)) w)
    (x y : X) : B (v x) y = B x (w y) := by
  have h₁ : B y (v x) = _ := hv x (functional b y)
  have h₂ : B x (w y) = _ := hw y (functional b x)
  rw [← b.hermitian (v x) y,h₁,h₂,← integral_conj,← integral_inv_eq_self
    (fun k ↦ conj (κ k⁻¹) * functional b x (t (i k)⁻¹ y)) dk]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  change conj (κ k * B y (t (i k)⁻¹ x)) = conj (κ (k⁻¹)⁻¹) * B x (t (i k⁻¹)⁻¹ y)
  rw [map_mul,b.hermitian,inv_inv,map_inv i,inv_inv,← b.invariant (i k) _ y]
  change conj (κ k) * B ((t (i k) * t (i k)⁻¹) x) _ = _
  rw [← map_mul,mul_inv_cancel,map_one]
  rfl

omit [IsTopologicalGroup K] [dk.IsMulRightInvariant] [dk.IsInvInvariant] in
include b in
theorem nonzero (hn : Nontrivial X)
    (hs : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x)
    (hsep : (OpenCell.Kernels.algebra (K := K)).SeparatesPoints) :
    ∃ κ : K → ℂ, Continuous κ ∧ FiniteKernel κ ∧
      ∀ v, Average dk i t κ v → ∃ x, v x ≠ 0 := by
  obtain ⟨x,hx⟩ := exists_ne (0:X)
  let L := functional b x
  by_contra! e
  have he (κ) (hc : Continuous κ) (hf : FiniteKernel κ) :
      (∫ k, κ k * L (t (i k)⁻¹ x) ∂dk) = 0 := by
    obtain ⟨v,hv,h₀⟩ := e κ hc hf
    rw [← hv,h₀,map_zero]
  have h := OpenCell.Kernels.detect hsep (L.continuous.comp (hs x)) he 1
  simp only [Function.comp_apply,map_one,inv_one] at h
  have h' : B x x = 0 := h
  have hp := b.positive x hx
  rw [h'] at hp
  exact lt_irrefl _ hp

end Metric

end InductionStep

end BMSZ.Analysis.SectionTen
