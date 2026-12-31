import CombUnipotent.LeviExtension.PuncturedEquationPoint
import CombUnipotent.LeviExtension.PuncturedEquationEffective

/-! # The pencil chart gives the parameter and total-coordinate formulas -/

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
    {xs : DualPart} {Z T : End ℂ V} {a : ℂ} {y : End ℂ (middle Q E)} {g : G}
    (N : Type) [AddCommGroup N] [Module (Poly (middle Q E)) N]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : (Q.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (hx : Mixed.OnSlice hE.adapted.space N)
    (g₀ : G) (l : Coordinate V)

/-- The pencil chart gives the parameter and total-coordinate formulas. -/
theorem punctured_equation_coordinates
    (u : ↥hE.adapted.space.p) (c : ℂ) :
    (pencilChartAt hE s b g₀) u c (MvPolynomial.X none) = c ∧
      (pencilChartAt hE s b g₀) u c (MvPolynomial.X (some l)) =
        c * (l ((s.rep g₀).conj (grading hE))) +
          ((l.comp (s.rep g₀).conj.toLinearMap).comp (middleLift hE)) u.val := by
  let point : Q.g × ℂ :=
    (⟨total hE s g₀ c u.val, (total_cartan hE s g₀ c u.prop).1⟩, c)
  constructor
  · simp only [pencilChartAt, AlgHom.comp_apply]
    rw [matrix_chart_parameter Q.g b point] <;> rfl
  · simp only [pencilChartAt, AlgHom.comp_apply]
    rw [matrix_chart_entry_map Q.g b l point]
    change l (total hE s g₀ c u.val) = _
    rw [total_eq hE s g₀ c u.val, map_add, map_smul, smul_eq_mul] <;>
      simp [LinearMap.comp_apply]

end BMSZ.Theory.LeviExtension.Effective
