import CombUnipotent.LeviExtension.RegularPathBase
import CombUnipotent.LeviExtension.RegularPathProduct
import CombUnipotent.LeviExtension.RegularOmegaProductEval
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # The evaluated polynomial stays regular and its evaluation is given by the point values -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {G Ω ι : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    (χ : A →ₐ[ℂ] Ω) (u : ι → G → Ω)

/-- The evaluated polynomial stays regular and its evaluation is given by the point values. -/
theorem regular_path_polynomial (hu : ∀ i, u i ∈ regular A Ω) :
    ∀ F : MvPolynomial ι ℂ,
      (fun g : G ↦ MvPolynomial.aeval (fun i ↦ u i g) F) ∈ regular A Ω ∧
        regularOmegaPoint χ Ω (fun g : G ↦ MvPolynomial.aeval (fun i ↦ u i g) F) =
          MvPolynomial.aeval (fun i ↦ regularOmegaPoint χ Ω (u i)) F := by
  intro F
  induction F using MvPolynomial.induction_on with
  | C a =>
      have hQ :
          (fun g : G ↦ MvPolynomial.aeval (fun i ↦ u i g) (MvPolynomial.C a)) =
            (fun _ : G ↦ algebraMap ℂ Ω a) := by
        funext g
        simp only [MvPolynomial.aeval_C]
      rw [hQ]
      constructor
      · exact regular_path_base (A := A) (algebraMap ℂ Ω a)
      · simpa only [MvPolynomial.aeval_C] using
          (regular_omega_const χ (algebraMap ℂ Ω a))
  | add p q hp hq =>
      have hQ :
          (fun g : G ↦ MvPolynomial.aeval (fun i ↦ u i g) (p + q)) =
            (fun g : G ↦ MvPolynomial.aeval (fun i ↦ u i g) p) +
              (fun g : G ↦ MvPolynomial.aeval (fun i ↦ u i g) q) := by
        funext g
        simp only [Pi.add_apply, map_add]
      rw [hQ]
      constructor
      · exact Submodule.add_mem _ hp.1 hq.1
      · simp only [map_add, hp.2, hq.2]
  | mul_X p i hp =>
      have hQ :
          (fun g : G ↦ MvPolynomial.aeval (fun j ↦ u j g) (p * MvPolynomial.X i)) =
            (fun g : G ↦ MvPolynomial.aeval (fun j ↦ u j g) p * u i g) := by
        funext g
        simp only [map_mul, MvPolynomial.aeval_X]
      have hprod := regular_path_product χ hp.1 (hu i)
      rw [hQ]
      constructor
      · exact hprod.1
      · simp only [hprod.2, hp.2, map_mul, MvPolynomial.aeval_X]

end BMSZ.Theory.LeviExtension.CompactBase
