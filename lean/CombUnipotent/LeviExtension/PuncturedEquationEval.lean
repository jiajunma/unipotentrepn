import CombUnipotent.LeviExtension.PuncturedEquationKernel
import CombUnipotent.LeviExtension.PuncturedEquationLift
import CombUnipotent.LeviExtension.PuncturedPolynomialFormula
import CombUnipotent.LeviExtension.PuncturedEquationPoint
import CombUnipotent.LeviExtension.PuncturedEquationEffective
import CombUnipotent.LeviExtension.PuncturedPolynomialLift

/-! # The punctured polynomial formula gives the required symbol evaluation -/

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

/-- The punctured polynomial formula gives the required symbol evaluation. -/
theorem punctured_equation_eval
    (hk : output hE.adapted.space xs ≤ Module.annihilator (Poly (middle Q E)) N)
    {f : MvPolynomial (Option (Coordinate V)) ℂ}
    (hz : ∀ u : ↥hE.adapted.space.p, Below u.val xs → ∀ c : ℂ,
      (pencilChartAt hE s b g₀) u c f = 0) :
    (symbolChartAt hE s N b hx g₀) f = 0 := by
  apply punctured_polynomial_formula (Q := hE.adapted.space)
    (φ := extension (Poly (middle Q E)) N)
    (z := LaurentPolynomial.T 1)
    (α := symbolChartAt hE s N b hx g₀)
    (β := pencilChartAt hE s b g₀) (f := f)
  · intro q hq
    exact extension_zero (Poly (middle Q E)) N q (hk hq)
  · exact punctured_equation_lift hE s N b hx g₀
  · exact hz

end BMSZ.Theory.LeviExtension.Effective
