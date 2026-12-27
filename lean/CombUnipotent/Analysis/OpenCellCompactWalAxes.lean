import CombUnipotent.Analysis.OpenCellCompactWalProject

/-! # The real and quaternionic endomorphism constraints -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory Filter Topology
open scoped Classical InnerProductSpace Matrix

namespace Compact.Siegel
namespace Radical
open ContinuousLinearMap
variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
local notation "Mat" => (D →L[ℝ] D)

structure Axes (A B : Mat) (s d : ℝ) : Prop where
  sign : s = 1 ∨ s = -1
  sign' : d = 1 ∨ d = -1
  i : A*A = -1
  j : B*B = s • (1 : Mat)
  anti : A*B = -(B*A)
  a : adjoint A*A = 1
  a' : A*adjoint A = 1
  b : adjoint B*B = 1
  b' : B*adjoint B = 1

namespace Axes
variable {A B : D →L[ℝ] D} {s d : ℝ} (p : Axes A B s d)
include p

theorem ij : A*B*(A*B) = s • (1 : Mat) := by
  rw [← mul_assoc,mul_assoc A B A,← neg_eq_iff_eq_neg.mpr p.anti,mul_neg,
    ← mul_assoc,p.i,neg_one_mul,neg_neg,p.j]

theorem tr_i : tr A = 0 := tr_anti _ _ p.anti p.b' p.b

theorem tr_j : tr B = 0 :=
  tr_anti _ _ (neg_eq_iff_eq_neg.mp p.anti.symm) p.a' p.a

theorem tr_ij : tr (A*B) = 0 := by
  apply tr_anti _ A _ p.a' p.a
  rw [mul_assoc,← neg_eq_iff_eq_neg.mpr p.anti,mul_neg]

theorem eig (X : Mat) :
    ((-d) • flip D) X = X ↔ ∀ x y, ⟪X y,x⟫_ℝ + d * ⟪y,X x⟫_ℝ = 0 := by
  rw [← flip_fixed,LinearMap.smul_apply]
  have he (Y : Mat) : -d • -d • Y = Y := by
    rw [smul_smul]
    rcases p.sign' with h|h <;> simp [h]
  exact ⟨fun h ↦ (he _).symm.trans (congrArg ((-d) • ·) h),
    fun h ↦ (congrArg ((-d) • ·) h).trans (he _)⟩

theorem project (S : Submodule ℝ Mat)
    (hS : ∀ X, X ∈ S ↔ X*A=A*X ∧ X*B=B*X ∧
      ∀ x y, ⟪X y,x⟫_ℝ + d * ⟪y,X x⟫_ℝ = 0) :
    LinearMap.IsProj S (average (twist A) (twist B) ((-d) • flip D)) := by
  apply proj
  · rw [twist_mul,p.i,twist_neg,twist_one]
  · rw [twist_mul,p.j]
    rcases p.sign with h | h <;> simp [h,twist_neg,twist_one]
  · rw [smul_mul_assoc,mul_smul_comm,flip_squared,smul_smul]
    rcases p.sign' with h|h <;> simp [h]
  · rw [twist_mul,twist_mul,p.anti,twist_neg]
  · rw [mul_smul_comm,smul_mul_assoc,twist_flip]
  · rw [mul_smul_comm,smul_mul_assoc,twist_flip]
  · intro X
    rw [hS,twist_fixed A p.a' p.a,twist_fixed B p.b' p.b,p.eig]
end Axes

end Radical
end Compact.Siegel
end BMSZ.Analysis.OpenCell
