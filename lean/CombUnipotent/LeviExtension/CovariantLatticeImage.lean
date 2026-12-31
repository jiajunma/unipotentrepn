import CombUnipotent.LeviExtension.LatticeParameterKernel
import CombUnipotent.LeviExtension.PuncturedEquationShift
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

/-! # Shifted chart equations lie in the lattice parameter kernel -/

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

/-- Shifted chart equations lie in the lattice parameter kernel. -/
theorem covariant_lattice_image
    (h : ∀ (f : MvPolynomial ι ℂ) (x : M), f • x = (laurentCartanAction hE s N Q.g b hx (fun _ h ↦ h.1)) f • x)
    (ht : T ∈ Q.p)
    (hk : output hE.adapted.space xs ≤ Module.annihilator (Poly (middle Q E)) N) :
    ∀ f : MvPolynomial ι ℂ, centeredChartShift b (⟨T, ht.1⟩, 0) f ∈ image_equations T xs (finrank ℂ E) b → f ∈ Module.annihilator (MvPolynomial ι ℂ) ↥P := by
  intro f hf
  have hker := lattice_parameter_kernel
    (γ := (laurentCartanAction hE s N Q.g b hx (fun _ h ↦ h.1)).toRingHom) h P
  apply hker
  change (laurentCartanAction hE s N Q.g b hx (fun _ h ↦ h.1)) f = 0
  exact punctured_equation_shift (hE := hE) (s := s) (N := N) (b := b) (hx := hx) ht hk hf

end BMSZ.Theory.LeviExtension.Effective
