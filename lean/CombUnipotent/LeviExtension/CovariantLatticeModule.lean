import CombUnipotent.LeviExtension.CovariantLatticePower
import CombUnipotent.LeviExtension.LatticeParameterFormula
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

/-! # Construct the parameter lattice by the abstract localization theorem -/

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

/-- Construct the parameter lattice by the abstract localization theorem. -/
theorem covariant_lattice_module (M : Type) [AddCommGroup M]
    [Module (laurentRing hE s N) M]
    [Module.Finite (laurentRing hE s N) M] :
    letI : Module (MvPolynomial ι ℂ) M :=
      Module.compHom M
        (laurentCartanAction hE s N Q.g b hx (fun _ h ↦ h.1)).toRingHom
    ∃ P : Submodule (MvPolynomial ι ℂ) M,
      Module.Finite (MvPolynomial ι ℂ) ↥P ∧
        IsLocalizedModule
          (Submonoid.powers (matrixChartPolynomial b (matrixChartEntry Q.g none)))
          P.subtype := by
  classical
  let L := laurentCartanAction hE s N Q.g b hx (fun _ h ↦ h.1)
  let γ := L.toRingHom
  let F := matrixChartPolynomial b (matrixChartEntry Q.g none)
  letI : Module (MvPolynomial ι ℂ) M := Module.compHom M γ
  have hu : IsUnit (γ F) :=
    laurent_cartan_parameter hE s N Q.g b hx (fun _ h ↦ h.1)
  refine lattice_parameter_formula (A := MvPolynomial ι ℂ)
    (B := laurentRing hE s N) (M := M) (γ := γ) (t := F)
    (by intro a x; rfl) hu ?_
  intro z
  obtain ⟨n, a, ha⟩ := covariant_lattice_power
    (hE := hE) (s := s) (N := N) (b := b) (hx := hx) z
  refine ⟨n, a, ?_⟩
  simpa [γ, L, F] using ha

end BMSZ.Theory.LeviExtension.Effective
