import CombUnipotent.Analysis.SphericalMean
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# The product formula from a unitary spherical vector

Averaging over K projects onto the fixed line. In particular the spherical
identity required for the regular estimate does not need a separate axiom.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

variable {G Q : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {K : Subgroup G} {τ : Action G Q} {v : Q} {Ξ : G → ℝ}

/-- The spherical representation data, including identification of a
real positive coefficient. No spherical averaging identity is assumed. -/
structure SphericalVector (K : Subgroup G) (τ : Action G Q) (v : Q) (Ξ : G → ℝ) : Prop where
  strong : ∀ y, Continuous fun g ↦ τ g y
  unit : ‖v‖ = 1
  fixed : ∀ k : K, τ k v = v
  line : ∀ y, (∀ k : K, τ k y = y) → ∃ c : ℂ, y = c • v
  value : ∀ g, ⟪v, τ g v⟫_ℂ = (Ξ g : ℂ)
  pos : ∀ g, 0 < Ξ g

namespace SphericalVector
variable (S : SphericalVector K τ v Ξ)
include S

theorem cont : Continuous Ξ := by
  have hc : Continuous (fun g ↦ ⟪v, τ g v⟫_ℂ) := continuous_const.inner (S.strong v)
  simpa only [Function.comp_def, S.value, Complex.ofReal_re] using Complex.continuous_re.comp hc

theorem left (k : K) (x : G) : Ξ ((k : G)*x) = Ξ x := by
  apply Complex.ofReal_injective
  rw [← S.value, ← S.value, map_mul]
  change ⟪v, τ (k : G) (τ x v)⟫_ℂ = _
  exact (congrArg (fun y ↦ ⟪y, τ (k : G) (τ x v)⟫_ℂ) (S.fixed k).symm).trans
    ((τ (k : G)).inner_map_map _ _)

theorem right (x : G) (k : K) : Ξ (x*(k : G)) = Ξ x := by
  apply Complex.ofReal_injective
  rw [← S.value, ← S.value, map_mul]
  change ⟪v, τ x (τ (k : G) v)⟫_ℂ = _
  rw [S.fixed]

theorem inv (g : G) : Ξ g⁻¹ = Ξ g := by
  apply Complex.ofReal_injective
  rw [← S.value, ← (τ g).inner_map_map]
  have h : τ g (τ g⁻¹ v) = v := by
    change (τ g * τ g⁻¹) v = _
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [h, ← inner_conj_symm, S.value, Complex.conj_ofReal]

variable [CompleteSpace Q] [IsTopologicalGroup G] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] (dk : Measure K)
  [IsProbabilityMeasure dk] [dk.IsMulLeftInvariant]

omit [CompleteSpace Q] [IsTopologicalGroup G] [dk.IsMulLeftInvariant] in
theorem integrable (y : Q) : Integrable (fun k : K ↦ τ (k : G) y) dk :=
  ((S.strong y).comp continuous_subtypeVal).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem projection (y : Q) :
    (∫ k : K, τ (k : G) y ∂dk) = ⟪v, y⟫_ℂ • v := by
  have hf (k : K) : τ (k : G) (∫ t : K, τ (t : G) y ∂dk) =
      ∫ t : K, τ (t : G) y ∂dk := by
    let L := (τ (k : G)).toContinuousLinearEquiv.toContinuousLinearMap
    change L _ = _
    rw [← L.integral_comp_comm (S.integrable dk y)]
    refine Eq.trans ?_ (integral_mul_left_eq_self (fun t : K ↦ τ (t : G) y) k)
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun t ↦ ?_
    change L (τ (t : G) y) = τ ((k * t : K) : G) y
    rw [Subgroup.coe_mul, map_mul]
    rfl
  obtain ⟨c, hc⟩ := S.line _ hf
  rw [hc]
  suffices c = ⟪v,y⟫_ℂ by rw [this]
  have h := congrArg (innerSL ℂ v) hc
  rw [← (innerSL ℂ v).integral_comp_comm (S.integrable dk y)] at h
  have ht (k : K) : innerSL ℂ v (τ (k : G) y) = ⟪v,y⟫_ℂ := by
    simpa only [innerSL_apply_apply, S.fixed] using (τ (k : G)).inner_map_map v y
  simp only [ht, integral_const, probReal_univ, one_smul, innerSL_apply_apply,
    inner_smul_right, inner_self_eq_norm_sq_to_K, S.unit, one_pow, RCLike.ofReal_one,
    mul_one] at h
  exact h.symm

theorem product (g x : G) : (∫ k : K, Ξ (g * k * x) ∂dk) = Ξ g * Ξ x := by
  let L := (innerSL ℂ v).comp (τ g).toContinuousLinearEquiv.toContinuousLinearMap
  have h (k : K) : (Ξ (g * k * x) : ℂ) = L (τ (k : G) (τ x v)) := by
    rw [← S.value, map_mul, map_mul]
    rfl
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [h]
  rw [L.integral_comp_comm (S.integrable dk _), S.projection, map_smul, smul_eq_mul]
  change ⟪v, τ x v⟫_ℂ * ⟪v, τ g v⟫_ℂ = _
  rw [S.value, S.value, Complex.ofReal_mul, mul_comm]

theorem formula : XiFormula dk Ξ :=
  ⟨S.pos, S.cont, S.left, S.inv, S.product dk⟩

end SphericalVector
end BMSZ.Analysis.Positive
