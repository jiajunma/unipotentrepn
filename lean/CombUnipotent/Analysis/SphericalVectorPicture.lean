import CombUnipotent.Analysis.SphericalVector
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The normalized compact picture

The coordinate functions of x = b k (b in AN) are the compact projection
κ(x) = k and the positive square root j(x) of the parabolic modulus of b.
The Jacobian identity is used only on continuous real test functions.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G]
  {K : Subgroup G} [MeasurableSpace K] {dk : Measure K}

structure Iwasawa {G : Type*} [Group G] [TopologicalSpace G]
    {K : Subgroup G} [MeasurableSpace K] (dk : Measure K) where
  κ : G → K
  j : G → ℝ
  cont_κ : Continuous κ
  cont_j : Continuous j
  pos : ∀ x, 0 < j x
  κK : ∀ k : K, κ (k : G) = k
  jK : ∀ k : K, j (k : G) = 1
  κ_mul : ∀ x y, κ (x*y) = κ ((κ x : G)*y)
  j_mul : ∀ x y, j (x*y) = j x * j ((κ x : G)*y)
  jac : ∀ (g : G) (f : K → ℝ), Continuous f →
    (∫ k : K, j (k*g)^2 * f (κ (k*g)) ∂dk) = ∫ k, f k ∂dk

namespace Iwasawa
variable (A : Iwasawa dk) [IsTopologicalGroup G]

def xi (g : G) : ℝ := ∫ k : K, A.j (k*g) ∂dk

def act (g : G) (u : C(K, ℂ)) : C(K, ℂ) :=
  ⟨fun k ↦ (A.j (k*g) : ℂ) * u (A.κ (k*g)),
    ((A.cont_j.comp (continuous_subtypeVal.mul continuous_const)).ofReal).mul
      (u.continuous.comp (A.cont_κ.comp (continuous_subtypeVal.mul continuous_const)))⟩

theorem act_apply (g : G) (u : C(K, ℂ)) (k : K) :
    A.act g u k = (A.j (k*g) : ℂ) * u (A.κ (k*g)) := rfl

theorem act_K (t : K) (u : C(K, ℂ)) (k : K) : A.act t u k = u (k*t) := by
  rw [act_apply, ← Subgroup.coe_mul, A.jK, A.κK, Complex.ofReal_one, one_mul]

theorem act_one (u : C(K, ℂ)) : A.act 1 u = u := by
  ext k
  simpa only [Subgroup.coe_one, mul_one] using A.act_K 1 u k

theorem act_mul (g h : G) (u : C(K, ℂ)) : A.act (g*h) u = A.act g (A.act h u) := by
  ext k
  rw [act_apply, act_apply, act_apply, ← mul_assoc, A.j_mul _ h, A.κ_mul _ h,
    Complex.ofReal_mul, mul_assoc]

theorem act_cont (u : C(K, ℂ)) : Continuous (fun g ↦ A.act g u) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h : Continuous (fun p : G × K ↦ (p.2 : G) * p.1) :=
    (continuous_subtypeVal.comp continuous_snd).mul continuous_fst
  exact (A.cont_j.comp h).ofReal.mul (u.continuous.comp (A.cont_κ.comp h))

def action (g : G) : C(K, ℂ) ≃ₗ[ℂ] C(K, ℂ) where
  toFun := A.act g
  invFun := A.act g⁻¹
  left_inv u := by rw [← A.act_mul, inv_mul_cancel, A.act_one]
  right_inv u := by rw [← A.act_mul, mul_inv_cancel, A.act_one]
  map_add' u v := by ext k; simp only [act_apply, add_apply, mul_add]
  map_smul' c u := by ext k; simp only [act_apply, smul_apply, smul_eq_mul,
    RingHom.id_apply, mul_left_comm]

variable [CompactSpace K] [BorelSpace K] [IsProbabilityMeasure dk]

theorem xi_pos [dk.IsOpenPosMeasure] (g : G) : 0 < A.xi g :=
  (A.cont_j.comp (continuous_subtypeVal.mul continuous_const))
    |>.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) (fun _ ↦ (A.pos _).le) (x := 1) (A.pos _).ne'

omit [CompactSpace K] [BorelSpace K] [IsProbabilityMeasure dk] in
theorem energy (g : G) (u : C(K, ℂ)) :
    (∫ k : K, ‖A.act g u k‖^2 ∂dk) = ∫ k, ‖u k‖^2 ∂dk := by
  refine Eq.trans ?_ (A.jac g (fun k ↦ ‖u k‖^2) (u.continuous.norm.pow 2))
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun k ↦ ?_
  simp only [act_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (A.pos _).le, mul_pow]

theorem average [dk.IsMulLeftInvariant] (u : C(K, ℂ)) :
    (∫ t : K, A.act t u ∂dk) = (∫ k, u k ∂dk) • (1 : C(K, ℂ)) := by
  have hi : Integrable (fun t : K ↦ A.act t u) dk :=
    ((A.act_cont u).comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  ext k
  let L : C(K, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ k
  change L _ = _
  rw [← L.integral_comp_comm hi]
  change (∫ t : K, A.act t u k ∂dk) = _
  simp only [act_K, smul_apply, smul_eq_mul, one_apply, mul_one,
    integral_mul_left_eq_self]

end Iwasawa
end BMSZ.Analysis.Positive
