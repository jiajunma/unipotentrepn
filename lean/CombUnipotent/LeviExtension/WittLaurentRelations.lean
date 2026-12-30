import CombUnipotent.LeviExtension.WittSpecializeGrading
import CombUnipotent.LeviExtension.EffectivePunctured

/-! # At every nonzero parameter the Laurent symbol imposes the split grading -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

open LaurentPolynomial
open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Field Ω] [Algebra ℂ Ω]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
    [IsScalarTower ℂ (Poly (middle Q E)) N]

/-- At every nonzero parameter the Laurent symbol imposes the split grading. -/
theorem witt_laurent_relations
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    {c₀ : Ω} (hc₀ : c₀ ≠ 0)
    (y : Ω ⊗[ℂ] End ℂ (middle Q E)) (hy : IsNilpotent y)
    (M : Type) [AddCommGroup M] [Module Ω M]
    [Module (laurentRing hE s N) M] [Module ℂ M]
    [IsScalarTower ℂ Ω M] [IsScalarTower ℂ (laurentRing hE s N) M]
    (l : Coordinate V) (m : M) :
    ((gradingCoefficient hE s hs hn (extension _ N) (extension_zero _ N)
        (parameter_unit _ N) l) • m -
      (read l ((1 : Ω) ⊗ₜ[ℂ] grading hE)) • m) ∈
      totalFibreRelations (laurentSymbol hE s N) (T 1) (T (-1))
        (c₀ • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y)
        c₀ M := by
  exact witt_specialize_grading hE s hs hn (extension _ N) (extension_zero _ N)
    (parameter_unit _ N) (inv_mul_cancel₀ hc₀) y hy M l m

end BMSZ.Theory.LeviExtension.Effective
