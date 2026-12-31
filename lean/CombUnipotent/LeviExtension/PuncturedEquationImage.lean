import CombUnipotent.LeviExtension.PuncturedEquationZero
import CombUnipotent.LeviExtension.PencilSpecialEquation
import CombUnipotent.LeviExtension.PuncturedEquationPoint
import CombUnipotent.LeviExtension.PuncturedEquationEffective
import CombUnipotent.LeviExtension.CenteredChartInverse
import CombUnipotent.LeviExtension.PencilSpecialFixed

/-! # Apply the punctured equation to the shifted polynomial -/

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

/-- Apply the punctured equation to the shifted polynomial. -/
theorem punctured_equation_image (ht : T ∈ Q.p) (hk : output hE.adapted.space xs ≤ Module.annihilator (Poly (middle Q E)) N) {f : MvPolynomial ι ℂ} (hf : f ∈ image_equations T xs (finrank ℂ E) b) :
    (laurentCartanAction hE s N Q.g b hx (fun _ h ↦ h.1)) (centeredChartShift b (-(⟨T, ht.1⟩, (0 : ℂ))) f) = 0 := by
  apply punctured_equation_zero hE s N b hx hk
  intro g' u hb c
  exact pencil_special_equation hE s b (g := g') (a := c) (y := u.val) ht u.prop hb hf

end BMSZ.Theory.LeviExtension.Effective
