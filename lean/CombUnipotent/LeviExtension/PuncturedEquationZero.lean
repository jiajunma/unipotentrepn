import CombUnipotent.LeviExtension.PuncturedEquationEval
import CombUnipotent.LeviExtension.PuncturedEquationPoint
import CombUnipotent.LeviExtension.PuncturedEquationEffective
import CombUnipotent.LeviExtension.PuncturedPolynomialLift

/-! # The punctured Laurent action vanishes on F -/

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

/-- The punctured Laurent action vanishes on F. -/
theorem punctured_equation_zero
    (hk : output hE.adapted.space xs ≤ Module.annihilator (Poly (middle Q E)) N)
    {F : MvPolynomial ι ℂ}
    (hz : ∀ g : G, ∀ u : ↥hE.adapted.space.p, Below u.val xs → ∀ c : ℂ,
      MvPolynomial.aeval
        (b (⟨total hE s g c u.val, (total_cartan hE s g c u.prop).1⟩, c)) F = 0) :
    (laurentCartanAction hE s N Q.g b hx (fun _ h ↦ h.1)) F = 0 := by
  obtain ⟨f, hf⟩ := matrix_chart_surjective Q.g b F
  apply Subtype.ext
  funext g₀
  have hval : (symbolChartAt hE s N b hx g₀) f = 0 := by
    refine punctured_equation_eval (hE := hE) (s := s) (N := N) (b := b)
      (hx := hx) (g₀ := g₀) hk ?_
    intro u hu c
    change MvPolynomial.aeval
        (b (⟨total hE s g₀ c u.val, (total_cartan hE s g₀ c u.prop).1⟩, c))
        (matrixChartPresentation Q.g b f) = 0
    rw [hf]
    exact hz g₀ u hu c
  change ((laurentCartanAction hE s N Q.g b hx (fun _ h ↦ h.1))
      (matrixChartPresentation Q.g b f)).val g₀ = 0 at hval
  rw [hf] at hval
  simpa using hval

end BMSZ.Theory.LeviExtension.Effective
