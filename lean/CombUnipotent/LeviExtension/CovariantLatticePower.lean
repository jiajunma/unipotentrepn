import CombUnipotent.LeviExtension.CovariantLatticeParameter
import CombUnipotent.LeviExtension.LaurentDegreeRepresentation
import CombUnipotent.LeviExtension.EffectivePunctured
import CombUnipotent.LeviExtension.AmbientLaurentAction
import CombUnipotent.LeviExtension.StableFunctionModule
import CombUnipotent.LeviExtension.LaurentCartanParameter
import CombUnipotent.LeviExtension.LaurentCartanImage
import CombUnipotent.LeviExtension.TotalCoordinateFraction
import CombUnipotent.LeviExtension.MatrixChartParameterMap
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-! # Clear the denominator and present its numerator in the matrix chart -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.Analysis.SectionTen.Moment
open BMSZ.AC LaurentPolynomial
open scoped Classical
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Group G]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    (N : Type) [AddCommGroup N] [Module (Poly (middle Q E)) N]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : (Q.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (hx : Mixed.OnSlice hE.adapted.space N)

/-- Clear the denominator and present its numerator in the matrix chart. -/
theorem covariant_lattice_power : ∀ z : laurentRing hE s N, ∃ n : ℕ, ∃ f : MvPolynomial ι ℂ, z * ((laurentCartanAction hE s N Q.g b hx (fun _ h ↦ h.1)) (matrixChartPolynomial b (matrixChartEntry Q.g none))) ^ n = (laurentCartanAction hE s N Q.g b hx (fun _ h ↦ h.1)) f := by
  classical
  intro z
  let c : punctured (Poly (middle Q E)) N := LaurentPolynomial.T 1
  let d : punctured (Poly (middle Q E)) N := LaurentPolynomial.T (-1)
  have hcd : c * d = 1 := by
    rw [mul_comm]
    exact parameter_unit (Poly (middle Q E)) N
  obtain ⟨n, p, hp⟩ :=
    total_coordinate_fraction
      (u := laurentSymbol hE s N) (c := c) (d := d) hcd z
  have hparam :=
    laurent_cartan_parameter hE s N Q.g b hx (fun _ h ↦ h.1)
  refine ⟨n, matrixChartPresentation Q.g b p, ?_⟩
  rw [covariant_lattice_parameter hE s N b hx]
  rw [laurent_cartan_image hE s N Q.g b hx (fun _ h ↦ h.1) p]
  first
  | simpa [c, d] using hp
  | simpa [c, d, Algebra.smul_def, smul_eq_mul] using hp
  | simpa [c, d, Algebra.smul_def, smul_eq_mul, map_mul, map_pow, hcd,
      parameter_unit (Poly (middle Q E)) N] using hp
  | simpa [c, d, Algebra.smul_def, smul_eq_mul, map_mul, map_pow, hcd, hparam,
      parameter_unit (Poly (middle Q E)) N] using hp
  | (apply Subtype.ext
     simpa [c, d] using hp)
  | (apply Subtype.ext
     simpa [c, d, Algebra.smul_def, smul_eq_mul] using hp)
  | (apply Subtype.ext
     simpa [c, d, Algebra.smul_def, smul_eq_mul, map_mul, map_pow, hcd,
       parameter_unit (Poly (middle Q E)) N] using hp)
  | (apply Subtype.ext
     simpa [c, d, Algebra.smul_def, smul_eq_mul, map_mul, map_pow, hcd, hparam,
       parameter_unit (Poly (middle Q E)) N] using hp)
  | (apply Subtype.ext
     simpa [c, d, Algebra.smul_def, smul_eq_mul, Module.compHom, map_mul,
       map_pow, hcd, hparam, parameter_unit (Poly (middle Q E)) N] using hp)

end BMSZ.Theory.LeviExtension.Effective
