import CombUnipotent.LeviExtension.PuncturedEquationZero
import CombUnipotent.LeviExtension.PencilSpecialFixed
import CombUnipotent.LeviExtension.PuncturedEquationPoint
import CombUnipotent.LeviExtension.PuncturedEquationEffective
import CombUnipotent.LeviExtension.CenteredChartInverse
import CombUnipotent.LeviExtension.PencilSpecialEquation

/-! # Apply the punctured criterion to the fixed-parameter equation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.Analysis.SectionTen.Moment
open BMSZ.AC LaurentPolynomial BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
open scoped Classical
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Group G]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {xs : DualPart} {Z T : End ℂ V} {a : ℂ} {y : End ℂ (middle Q E)} {g : G}
    (N : Type) [AddCommGroup N] [Module (Poly (middle Q E)) N]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : (Q.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (hx : Mixed.OnSlice hE.adapted.space N)
    (g₀ : G) (l : Coordinate V)

/-- Apply the punctured criterion to the fixed-parameter equation. -/
theorem punctured_equation_fixed (ht : T ∈ Q.p)
    (hk : output hE.adapted.space xs ≤ Module.annihilator (Poly (middle Q E)) N)
    (f : MvPolynomial ι ℂ) :
    (laurentCartanAction hE s N Q.g b hx (fun _ h ↦ h.1))
      (centeredChartShift b (-(⟨T, ht.1⟩, (0 : ℂ))) (f - cartan_polynomial b f)) = 0 := by
  refine punctured_equation_zero hE s N b hx hk ?_
  intro g' u _ c
  exact pencil_special_fixed (g := g') (a := c) (y := u.val) hE s b ht u.prop f

end BMSZ.Theory.LeviExtension.Effective
