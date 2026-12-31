import CombUnipotent.LeviExtension.PuncturedEquationImage
import CombUnipotent.LeviExtension.PuncturedEquationPoint
import CombUnipotent.LeviExtension.PuncturedEquationEffective
import CombUnipotent.LeviExtension.CenteredChartInverse
import CombUnipotent.LeviExtension.PencilSpecialEquation
import CombUnipotent.LeviExtension.PencilSpecialFixed

/-! # Positive shifts convert image membership into the punctured vanishing condition -/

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

/-- Positive shifts convert image membership into the punctured vanishing condition. -/
theorem punctured_equation_shift
    (ht : T ∈ Q.p)
    (hk : output hE.adapted.space xs ≤ Module.annihilator (Poly (middle Q E)) N)
    {f : MvPolynomial ι ℂ}
    (hf : centeredChartShift b (⟨T, ht.1⟩, (0 : ℂ)) f ∈ image_equations T xs (finrank ℂ E) b) :
    (laurentCartanAction hE s N Q.g b hx (fun _ h ↦ h.1)) f = 0 := by
  refine punctured_equation_zero (F := f) hE s N b hx hk ?_
  intro g' u hu c
  have h := pencil_special_equation (g := g') (a := c) (y := u.val)
    (f := centeredChartShift b (⟨T, ht.1⟩, (0 : ℂ)) f)
    hE s b ht u.prop hu hf
  have hinv := (centered_chart_inverse b (⟨T, ht.1⟩, (0 : ℂ))).1 f
  rw [hinv] at h
  exact h

end BMSZ.Theory.LeviExtension.Effective
