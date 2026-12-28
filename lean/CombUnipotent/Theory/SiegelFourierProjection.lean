import CombUnipotent.Theory.SiegelFourierWeierstrass

/-! # Haar projections on finite compact orbits -/

noncomputable section

namespace BMSZ.Theory.SiegelFourier
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open ClassicalSpace Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open OrthogonalSum
open Analysis.SectionTen.Moment.Fock.Schrodinger
open Complex (I)

open MeasureTheory Topology Filter
variable {K : Type} [Group K] [TopologicalSpace K] (χ : K →* ℂ) (hχ : Continuous χ)
variable [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
  (μ : Measure K) [IsFiniteMeasure μ]
open Moment.Fock
variable {X : Type} [AddCommGroup X] [Module ℂ X]
  (τ : K → Module.End ℂ X) (hm : ∀ a b x, τ a (τ b x) = τ (a*b) x)
  (hf : ∀ x, FiniteMap (fun k ↦ τ k x))

include hχ hf in
omit [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K] in
theorem twisted (x : X) (n : ℤ) : FiniteMap (fun k ↦ χ k ^ n • τ k x) := by
  obtain ⟨ι,_,v,a,ha,he⟩ := hf x
  refine ⟨ι,inferInstance,v,fun i k ↦ χ k ^ n * a i k,fun i ↦ ?_,fun k ↦ ?_⟩
  · exact (cont χ hχ n).mul (ha i)
  · simp only [he,Finset.smul_sum,smul_smul]

variable [MeasurableMul K] [μ.IsMulLeftInvariant]

include hχ hm hf in
theorem projection (x : X) (n : ℤ) :
    ∃ y, (∀ a, τ a y = χ a ^ (-n) • y) ∧
      ∀ L : Dual ℂ X, L y = ∫ k, χ k ^ n * L (τ k x) ∂μ := by
  obtain ⟨y,hy⟩ := FiniteMap.exists_integral μ (twisted χ hχ τ hf x n)
  simp only [map_smul,smul_eq_mul] at hy
  refine ⟨y,fun a ↦ ?_,hy⟩
  apply dual_ext
  intro L
  change (L.comp (τ a)) y = _
  rw [map_smul,smul_eq_mul,hy,hy,zpow_neg]
  apply mul_left_cancel₀ (zpow_ne_zero n (nonzero χ a))
  rw [mul_inv_cancel_left₀ (zpow_ne_zero n (nonzero χ a))]
  rw [← integral_const_mul,← integral_mul_left_eq_self (μ := μ)
    (fun k ↦ χ k ^ n * L (τ k x)) a]
  simp only [LinearMap.comp_apply,hm,map_mul,mul_zpow,mul_assoc]



include hχ hm hf μ in
theorem exhaustive [μ.IsOpenPosMeasure] (hu : ∀ a, ‖χ a‖ = 1)
    (ho : ∀ x, τ 1 x = x) (he : ∀ a b, χ a = χ b → ∀ x, τ a x = τ b x)
    (S : Submodule ℂ X) (hw : ∀ n : ℤ, ∀ y, (∀ a, τ a y = χ a ^ n • y) → y ∈ S) : S = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  apply (Submodule.Quotient.mk_eq_zero S).mp
  apply dual_ext
  intro L
  let f : C(K,ℂ) := ⟨_,(hf x).scalar (L.comp S.mkQ)⟩
  have hz : f = 0 := by
    apply unique χ hχ μ hu f
    · intro a b h
      exact congrArg (L.comp S.mkQ) (he a b h x)
    intro n
    obtain ⟨y,hy,hi⟩ := projection χ hχ μ τ hm hf x n
    refine (hi (L.comp S.mkQ)).symm.trans ?_
    rw [LinearMap.comp_apply,show S.mkQ y = 0 from
      (Submodule.Quotient.mk_eq_zero S).mpr (hw _ _ hy),map_zero]
  have h := DFunLike.congr_fun hz 1
  change L (S.mkQ (τ 1 x)) = 0 at h
  rw [ho] at h
  exact h.trans (map_zero L).symm

end BMSZ.Theory.SiegelFourier
