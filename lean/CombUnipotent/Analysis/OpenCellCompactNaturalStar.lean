import CombUnipotent.Analysis.OpenCellCompactNaturalDet

/-! # The square root in the quaternionic principal series -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
namespace Siegel
open ContinuousLinearMap
variable {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
namespace Datum
variable (D : Datum I U)
namespace Parabolic
variable {D} {P : Type*} [Group P] [TopologicalSpace P] (S : D.Parabolic P)
  {M : Type*} [CommMonoid M] (ψ : P →* M)
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (E : D.Paper V)


include S in
theorem quaternionic_det (hJ : E.s = -1) (x : D.levi) (hx : IsUnit x.val) :
    (‖LinearMap.det (E.complexBlock x)‖ : ℂ) = LinearMap.det (E.complexBlock x) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_injective E.e.toLinearMap E.e.injective
  have : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  obtain ⟨p,rfl⟩ := S.A_onto x hx
  obtain ⟨q,c,hc,hq,he⟩ := Quaternionic.all E hJ S (S.complexDet E) p
  change (‖S.complexDet E p‖ : ℂ) = S.complexDet E p
  rw [S.complexDet_smul E he,hq,mul_one,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hc,Complex.ofReal_pow]

def root : P →* ℂ where
  toFun p := Real.sqrt ‖S.complexDet E p‖
  map_one' := by rw [map_one,norm_one,Real.sqrt_one,Complex.ofReal_one]
  map_mul' p q := by rw [map_mul,norm_mul,Real.sqrt_mul (norm_nonneg _),Complex.ofReal_mul]

theorem root_cont : Continuous (S.root E) :=
  ((S.complexDet_cont E).norm.sqrt).ofReal

theorem root_square (hJ : E.s = -1) (p : P) :
    S.root E p ^ 2 = LinearMap.det (E.complexBlock (S.A p)) := by
  change (Real.sqrt ‖S.complexDet E p‖ : ℂ) ^ 2 = _
  rw [← Complex.ofReal_pow,Real.sq_sqrt (norm_nonneg _)]
  exact S.quaternionic_det E hJ (S.A p) (S.topUnit p).isUnit

theorem square_trivial (p : P) (h : S.scalar ψ (S.A p))
    (hker : ∀ x, S.T x = 1 → ψ x = 1) (hψ : ∀ x, ψ x ^ 2 = 1) : ψ p = 1 := by
  obtain ⟨x,c,hc,hx,he⟩ := h
  have hu : IsUnit ((Real.sqrt c • D.eye).val) := by
    have h₀ := (isUnit_iff_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne').map
      (algebraMap ℝ (U →L[ℝ] U))
    rw [Algebra.algebraMap_eq_smul_one] at h₀
    exact h₀
  obtain ⟨y,hy⟩ := S.A_onto _ hu
  have hA : S.A p = S.A (y * y * x) := by
    rw [he,S.A_mul,S.A_mul,hy]
    apply Subtype.ext
    change c • (S.top x) = ((Real.sqrt c • (1 : U →L[ℝ] U)) * (Real.sqrt c • 1)) * S.top x
    rw [smul_mul_assoc,one_mul,smul_smul,Real.mul_self_sqrt hc.le,smul_mul_assoc,one_mul]
  have h₀ := S.shear_trivial ψ hker _ (S.A_same hA.symm)
  calc
    ψ p = ψ (p*(y*y*x)⁻¹ * (y*y*x)) := by rw [inv_mul_cancel_right]
    _ = 1 := by rw [map_mul,h₀,map_mul,map_mul,← pow_two,hψ,hx,one_mul,mul_one]


include E in
theorem equal_squares (hJ : E.s = -1) {φ χ : P →* ℂ}
    (h₀ : ∀ x, S.T x = 1 → φ x = χ x) (h : ∀ x, φ x ^ 2 = χ x ^ 2) :
    φ = χ := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_injective E.e.toLinearMap E.e.injective
  have : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  let invχ : P →* ℂ :=
    { toFun x := (χ x)⁻¹
      map_one' := by rw [map_one,inv_one]
      map_mul' := fun x y ↦ by rw [map_mul,mul_inv] }
  let z : P →* ℂ := φ * invχ
  have e (x) : z x = φ x * (χ x)⁻¹ := rfl
  have hn (x) : χ x ≠ 0 := ((Group.isUnit x).map χ).ne_zero
  apply MonoidHom.ext
  intro p
  apply (mul_inv_eq_one₀ (hn _)).mp
  rw [← e]
  apply S.square_trivial z p (Quaternionic.all E hJ S z p)
  · intro x hx
    rw [e,h₀ _ hx,mul_inv_cancel₀ (hn _)]
  · intro x
    rw [e,mul_pow,h,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ (hn _))]

end Parabolic
end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
