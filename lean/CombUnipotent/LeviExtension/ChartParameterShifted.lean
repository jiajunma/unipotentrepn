import CombUnipotent.LeviExtension.WittBase
import CombUnipotent.LeviExtension.CenteredChartInverse
import CombUnipotent.LeviExtension.CenteredChartSectionTime
import CombUnipotent.Orbit.Eigenflag.CartanEquations
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Opposite chart shifts cancel before applying the image class -/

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

/-- Opposite chart shifts cancel before applying the image class. -/
theorem chart_parameter_shifted (f : MvPolynomial ι ℂ) :
    ((image_class T xs k b).comp (centeredChartShift b (u, 0))).toRingHom
      (centeredChartShift b (-(u, (0 : ℂ))) f) = image_class T xs k b f := by
  change image_class T xs k b
      (centeredChartShift b (u, 0)
        (centeredChartShift b (-(u, 0)) f)) =
    image_class T xs k b f
  rw [(centered_chart_inverse b (u, 0)).2 f]

end BMSZ.Theory.LeviExtension.Effective
