import CombUnipotent.LeviExtension.WittBase
import CombUnipotent.LeviExtension.ChartParameterShifted
import CombUnipotent.LeviExtension.CenteredChartInverse
import CombUnipotent.LeviExtension.CenteredChartSectionTime
import CombUnipotent.Orbit.Eigenflag.CartanEquations
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Each Cartan generator has an annihilator preimage under the composed map -/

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

/-- Each Cartan generator has an annihilator preimage under the composed map. -/
theorem chart_parameter_equations
    (hJ : ∀ i : ι, centeredChartShift b (-(u, (0 : ℂ))) (MvPolynomial.X i - cartan_polynomial b (MvPolynomial.X i)) ∈ Module.annihilator (MvPolynomial ι ℂ) M) :
    cartan_equations T xs k b ≤
      Ideal.map ((image_class T xs k b).comp (centeredChartShift b (u, 0))).toRingHom
        (Module.annihilator (MvPolynomial ι ℂ) M) := by
  rw [cartan_equations, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  have h := Ideal.mem_map_of_mem
    ((image_class T xs k b).comp (centeredChartShift b (u, 0))).toRingHom (hJ i)
  rw [chart_parameter_shifted] at h
  exact h

end BMSZ.Theory.LeviExtension.Effective
