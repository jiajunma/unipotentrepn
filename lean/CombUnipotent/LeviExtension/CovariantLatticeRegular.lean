import CombUnipotent.LeviExtension.CovariantLatticeImage
import CombUnipotent.LeviExtension.CovariantLatticeFixed
import CombUnipotent.LeviExtension.LatticeParameterRegular
import CombUnipotent.LeviExtension.ChartParameterFormula
import CombUnipotent.LeviExtension.LaurentDegreeRepresentation
import CombUnipotent.LeviExtension.EffectivePunctured
import CombUnipotent.LeviExtension.AmbientLaurentAction
import CombUnipotent.LeviExtension.StableFunctionModule
import CombUnipotent.LeviExtension.LaurentCartanParameter
import CombUnipotent.LeviExtension.LaurentCartanImage
import CombUnipotent.LeviExtension.TotalCoordinateFraction
import CombUnipotent.LeviExtension.MatrixChartParameterMap
import CombUnipotent.LeviExtension.CenteredChartInverse
import CombUnipotent.LeviExtension.CenteredChartSectionTime
import CombUnipotent.Orbit.Eigenflag.CartanEquations
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Lattice regularity lifts to the completed quotient by the chart formula -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.Analysis.SectionTen.Moment
open BMSZ.AC LaurentPolynomial
open scoped Classical TensorProduct
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Group G]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    (N : Type) [AddCommGroup N] [Module (Poly (middle Q E)) N]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : (Q.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (hx : Mixed.OnSlice hE.adapted.space N)
    {xs : DualPart} {T : End ℂ V}
    {M : Type} [AddCommGroup M] [Module (laurentRing hE s N) M]
    [Module (MvPolynomial ι ℂ) M] (P : Submodule (MvPolynomial ι ℂ) M)
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized

/-- Lattice regularity lifts to the completed quotient by the chart formula. -/
theorem covariant_lattice_regular
    (h : ∀ (f : MvPolynomial ι ℂ) (x : M), f • x = (laurentCartanAction hE s N Q.g b hx (fun _ h ↦ h.1)) f • x)
    (ht : T ∈ Q.p)
    (hk : output hE.adapted.space xs ≤ Module.annihilator (Poly (middle Q E)) N) :
    let B := image_completion T xs (finrank ℂ E) b
    let I := cartan_equations T xs (finrank ℂ E) b
    let δ := (image_class T xs (finrank ℂ E) b).comp (centeredChartShift b (⟨T, ht.1⟩, 0))
    letI : Algebra (MvPolynomial ι ℂ) (B ⧸ I) :=
      ((Ideal.Quotient.mk I).comp δ.toRingHom).toAlgebra
    letI : Module (MvPolynomial ι ℂ) (B ⧸ I) := Algebra.toModule
    ∀ x : (B ⧸ I) ⊗[MvPolynomial ι ℂ] ↥P,
      (Ideal.Quotient.mk I (image_class T xs (finrank ℂ E) b (matrixChartPolynomial b (matrixChartEntry Q.g none)))) • x = 0 → x = 0 := by
  let γ := laurentCartanAction hE s N Q.g b hx (fun _ h ↦ h.1)
  have hu : IsUnit (γ (matrixChartPolynomial b (matrixChartEntry Q.g none))) :=
    laurent_cartan_parameter hE s N Q.g b hx (fun _ h ↦ h.1)
  have hP : ∀ x : ↥P,
      (matrixChartPolynomial b (matrixChartEntry Q.g none)) • x = 0 → x = 0 := by
    intro x hx0
    exact lattice_parameter_regular (γ := γ.toRingHom) h hu P x hx0
  have hK := covariant_lattice_image (M := M) hE s N b hx P h ht hk
  have hJ := covariant_lattice_fixed (M := M) hE s N b hx P h ht hk
  exact chart_parameter_formula (u := ⟨T, ht.1⟩) hK hJ hP

end BMSZ.Theory.LeviExtension.Effective
