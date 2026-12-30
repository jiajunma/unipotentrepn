import CombUnipotent.LeviExtension.EffectiveLaurentAction
import CombUnipotent.LeviExtension.EffectiveUnit
import CombUnipotent.LeviExtension.LaurentInverseSingle
import CombUnipotent.LeviExtension.LaurentCoefficientSingle

/-! # The Laurent symbol shifts one coefficient and adds the polynomial term -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Field Ω] [Algebra ℂ Ω]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
    [IsScalarTower ℂ (Poly (middle Q E)) N]
    {H : Subgroup G}

attribute [local instance] coeffModule
open LaurentPolynomial

/-- The Laurent symbol shifts one coefficient and adds the polynomial term. -/
theorem laurent_coefficient_symbol (hx : Mixed.OnSlice hE.adapted.space N)
    (l : Coordinate V) (g : G) (i : ℤ) (x : N) :
    laurentCoefficientsComplex (Poly (middle Q E)) N
        (read l (laurentSymbol hE s N g) •
          (laurentCoefficientsComplex (Poly (middle Q E)) N).symm (Finsupp.single i x)) =
      Finsupp.single (i + 1) (l ((s.rep g).conj (grading hE)) • x) +
        Finsupp.single i
          ((MvPolynomial.X ((l.comp (s.rep g).conj.toLinearMap).comp (middleLift hE)) :
            Poly (middle Q E)) • x) := by
  rw [laurent_inverse_single (Poly (middle Q E)) N i x]
  have hT :
      (T 1 : punctured (Poly (middle Q E)) N) * T i = T (i + 1) := by
    rw [← LaurentPolynomial.T_add, add_comm (1 : ℤ) i]
  have hact := laurent_action hE s hx l g
    (T i : punctured (Poly (middle Q E)) N) x
  have hY := congrArg (laurentCoefficientsComplex (Poly (middle Q E)) N) hact
  rw [hY, hT]
  simp only [map_add, map_smul, laurent_coefficient_single]
  have hsmul (a : ℂ) (b : ℤ) (y : N) :
      a • (Finsupp.single b y : ℤ →₀ N) =
        Finsupp.single b (a • y) := by
    ext j
    by_cases h : j = b
    · subst j
      simp [Finsupp.single_apply]
    · simp [Finsupp.single_apply, h, Ne.symm h]
  rw [hsmul]

end BMSZ.Theory.LeviExtension.Effective
