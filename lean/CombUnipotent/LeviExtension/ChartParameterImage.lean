import CombUnipotent.LeviExtension.WittBase
import CombUnipotent.LeviExtension.CenteredChartInverse
import CombUnipotent.LeviExtension.CenteredChartSectionTime
import CombUnipotent.Orbit.Eigenflag.CartanEquations
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Kernel elements map into the image ideal after the chart shift -/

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

/-- Kernel elements map into the image ideal after the chart shift. -/
theorem chart_parameter_image (hK : ∀ f : MvPolynomial ι ℂ, centeredChartShift b (u, 0) f ∈ image_equations T xs k b → f ∈ Module.annihilator (MvPolynomial ι ℂ) M) : RingHom.ker ((Ideal.Quotient.mk (image_equations T xs k b)).comp (centeredChartShift b (u, 0)).toRingHom) ≤ Module.annihilator (MvPolynomial ι ℂ) M := by
  intro f hf
  apply hK f
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Ideal.Quotient.mk (image_equations T xs k b)
    (centeredChartShift b (u, 0) f) = 0 at hf
  exact hf

end BMSZ.Theory.LeviExtension.Effective
