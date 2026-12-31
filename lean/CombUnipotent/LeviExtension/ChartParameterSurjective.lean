import CombUnipotent.LeviExtension.WittBase
import CombUnipotent.LeviExtension.CenteredChartInverse
import CombUnipotent.LeviExtension.CenteredChartSectionTime
import CombUnipotent.Orbit.Eigenflag.CartanEquations
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Translate representatives by the opposite shift to prove surjectivity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.Analysis.SectionTen.Moment
open BMSZ.AC
open scoped Classical
open scoped TensorProduct
variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {T : End ℂ V} {xs : DualPart} {k : ℕ}
    [Fintype ι] [DecidableEq ι] {b : (Q.g × ℂ) ≃ₗ[ℂ] (ι → ℂ)}
    {M : Type} [AddCommGroup M] [Module (MvPolynomial ι ℂ) M]
    {u : ↥Q.g}

/-- Translate representatives by the opposite shift to prove surjectivity. -/
theorem chart_parameter_surjective : Function.Surjective ((Ideal.Quotient.mk (image_equations T xs k b)).comp (centeredChartShift b (u, 0)).toRingHom) := by
  intro y
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (I := image_equations T xs k b) y
  refine ⟨centeredChartShift b (-(u, 0)) f, ?_⟩
  change Ideal.Quotient.mk (image_equations T xs k b)
    (centeredChartShift b (u, 0) (centeredChartShift b (-(u, 0)) f)) = y
  rw [(centered_chart_inverse b (u, 0)).2 f, hf]

end BMSZ.Theory.LeviExtension.Effective
