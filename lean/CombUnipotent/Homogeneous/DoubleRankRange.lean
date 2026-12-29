import CombUnipotent.Analysis.IntegralCycleFamilyFlag
import CombUnipotent.Analysis.NativeRallisRange
import CombUnipotent.Homogeneous.DoubleRankApplied

/-! # The actual row, flag dimensions and integral coefficients -/

namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS
open Analysis.SectionTen Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct
open Stabilizer SYD AC.Bundles OrbitFibre
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open RallisRange Isotropic

theorem induction_signature {A U : ClassicalGroup} {b : Analysis.Kind} {xs : DualPart} {q : Signs}
    (h : Setup b xs q) (a : A.sig = start h)
    (u : U.sig = finish h)
    {P : Submodule ℂ U.V} (hp : Isotropic U.space P)
    (f : finrank ℂ P = kappa b xs.sum (q.1+q.2)) :
    A.space.gradingSignature = hp.adapted.space.gradingSignature := by
  have e := hp.signature
  rw [U.native.matched.signature, u, f] at e
  rw [A.native.matched.signature, a]
  exact add_right_cancel e

theorem induction_ranges {U : ClassicalGroup} {b : Analysis.Kind} {xs : DualPart} {q : Signs}
    (h : Setup b xs q)
    (u : U.sig = finish h)
    {P : Submodule ℂ U.V} (hp : Isotropic U.space P)
    (e : hp.adapted.space.gradingSignature = q) :
    0 < finrank ℂ P ∧
      Orbit.second (DualPart.momentDescent xs (q.1+q.2)) ≤ finrank ℂ P := by
  have hd : U.space.gradingSignature = MYD.finalSig b xs q := by
    rw [U.native.matched.signature, u]
    rfl
  rw [WavefrontInduction.rank hp e hd]
  exact ⟨h.good.kappa_pos h.part.sorted h.size, h.good.kappa_ge h.part.sorted⟩

theorem induction_dimensions {U : ClassicalGroup} {b : Analysis.Kind} {xs : DualPart} {q : Signs}
    (h : Setup b xs q)
    (u : U.sig = finish h)
    {P : Submodule ℂ U.V} (hp : Isotropic U.space P)
    (e : hp.adapted.space.gradingSignature = q) :
    finrank ℂ U.V = (DualPart.momentDescent xs (q.1+q.2)).sum + 2 * finrank ℂ P := by
  have hd : U.space.gradingSignature = MYD.finalSig b xs q := by
    rw [U.native.matched.signature, u]
    rfl
  rw [WavefrontInduction.rank hp e hd, U.rank, u, h.good.descent_size]
  change q.1 + kappa b xs.sum (q.1 + q.2) + (q.2 + kappa b xs.sum (q.1 + q.2)) =
    q.1 + q.2 + 2 * kappa b xs.sum (q.1 + q.2)
  omega

theorem integral_test_coefficient (b : Analysis.Kind) (x : SYD.Cycle) (i : SYD.Point) :
    (TensorProduct.rid ℤ ℂ)
      (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℤ] ℂ) (FunLike.evalLinearMap ℤ SYD.Cycle i : SYD.Cycle →ₗ[ℤ] ℤ)
        (doubleFactor b • ((1 : ℂ) ⊗ₜ[ℤ] x))) =
      ((doubleFactor b * x i : ℤ) : ℂ) := by
  simp only [map_zsmul, TensorProduct.map_tmul, TensorProduct.rid_tmul]
  change doubleFactor b • (x i • (1 : ℂ)) = _
  rw [zsmul_eq_mul, zsmul_eq_mul, mul_one, Int.cast_mul]

theorem integral_test_cancel (b : Analysis.Kind) {x y : SYD.Cycle}
    (h : ∀ i, ((doubleFactor b * x i : ℤ) : ℂ) = ((doubleFactor b * y i : ℤ) : ℂ)) :
    x = y := by
  ext i
  have hne : doubleFactor b ≠ 0 := by
    unfold doubleFactor
    split <;> decide
  apply mul_left_cancel₀ hne
  exact_mod_cast (h i)

end BMSZ.Homogeneous
