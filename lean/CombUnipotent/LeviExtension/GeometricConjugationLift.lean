import CombUnipotent.LeviExtension.GeometricConjugationPure
import CombUnipotent.LeviExtension.GeometricConjugationProduct
import CombUnipotent.LeviExtension.GeometricConjugationRegular
import CombUnipotent.LeviExtension.GeometricConjugation
import CombUnipotent.LeviExtension.RegularPost

/-! # Geometric conjugation is multiplicative on the tensor algebra -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} (s : Cover G Q)
    [Field Ω] [Algebra ℂ Ω]

/-- Geometric conjugation is multiplicative on the tensor algebra. -/
theorem geometric_conjugation_lift (χ : CoverRing.ring s →ₐ[ℂ] Ω) (x y : Ω ⊗[ℂ] End ℂ V) :
    geometricConjugation s χ (x * y) = geometricConjugation s χ x * geometricConjugation s χ y := by
  have hmul (u v : End ℂ V) :
      (fun g : G ↦ (s.rep g).conj.toLinearMap (u * v)) =
        (fun g : G ↦ (s.rep g).conj.toLinearMap u) *
          (fun g : G ↦ (s.rep g).conj.toLinearMap v) := by
    funext g
    exact map_mul ((s.rep g).conjAlgEquiv ℂ) u v
  have hprod (u v : End ℂ V) :
      regularPointMap χ (End ℂ V)
          (fun g : G ↦ (s.rep g).conj.toLinearMap (u * v)) =
        regularPointMap χ (End ℂ V)
            (fun g : G ↦ (s.rep g).conj.toLinearMap u) *
          regularPointMap χ (End ℂ V)
            (fun g : G ↦ (s.rep g).conj.toLinearMap v) := by
    rw [hmul u v]
    exact geometric_conjugation_product (s := s) χ
      (geometric_conjugation_regular s u)
      (geometric_conjugation_regular s v)
  have hpure (z w : Ω) (u v : End ℂ V) :
      geometricConjugation s χ ((z ⊗ₜ[ℂ] u) * (w ⊗ₜ[ℂ] v)) =
        geometricConjugation s χ (z ⊗ₜ[ℂ] u) *
          geometricConjugation s χ (w ⊗ₜ[ℂ] v) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, geometric_conjugation_pure]
    rw [hprod u v]
    let A : Ω ⊗[ℂ] End ℂ V :=
      regularPointMap χ (End ℂ V)
        (fun g : G ↦ (s.rep g).conj.toLinearMap u)
    let B : Ω ⊗[ℂ] End ℂ V :=
      regularPointMap χ (End ℂ V)
        (fun g : G ↦ (s.rep g).conj.toLinearMap v)
    change (z * w) • (A * B) = (z • A) * (w • B)
    calc
      (z * w) • (A * B) = z • (w • (A * B)) := by rw [mul_smul]
      _ = z • (A * (w • B)) := by rw [← mul_smul_comm]
      _ = (z • A) * (w • B) := by rw [← smul_mul_assoc]
  induction x using TensorProduct.induction_on generalizing y with
  | zero =>
      simp only [zero_mul, mul_zero, map_zero]
  | add a b ha hb =>
      simp only [add_mul, map_add, ha, hb]
  | tmul z u =>
      induction y using TensorProduct.induction_on with
      | zero =>
          simp only [zero_mul, mul_zero, map_zero]
      | add b c hb hc =>
          simp only [mul_add, map_add, hb, hc]
      | tmul w v =>
          exact hpure z w u v

end BMSZ.Theory.LeviExtension.CompactBase
