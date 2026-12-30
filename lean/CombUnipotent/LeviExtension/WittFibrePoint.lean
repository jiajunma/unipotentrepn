import CombUnipotent.LeviExtension.RelationNonzero
import CombUnipotent.LeviExtension.WittFibreShape
import CombUnipotent.LeviExtension.EffectivePunctured
import CombUnipotent.LeviExtension.WittLaurentRelations

/-! # Construct the compatible-pair data and combine the two geometric normalizations -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

variable {G V S Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
    [IsScalarTower ℂ (Poly (middle Q E)) N]
    {c₀ : Ω} {x : Ω ⊗[ℂ] End ℂ V}
attribute [local instance] coeffModule
open LaurentPolynomial

/-- Construct the compatible-pair data and combine the two geometric normalizations. -/
theorem witt_fibre_point
    [IsAlgClosed Ω]
    (hcover : ClassicalCover s)
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (hc₀ : c₀ ≠ 0)
    (M : Type) [AddCommGroup M] [Module Ω M]
    [Module (laurentRing hE s N) M] [Module ℂ M]
    [IsScalarTower ℂ Ω M]
    [IsScalarTower ℂ (laurentRing hE s N) M]
    (hP : totalFibreRelations (laurentSymbol hE s N) (T 1) (T (-1)) x c₀ M ≠ ⊤) :
    ∃ (χ : CoverRing.ring s →ₐ[ℂ] Ω) (y : Ω ⊗[ℂ] End ℂ (middle Q E)),
      IsNilpotent y ∧
        geometricConjugation s χ
            (c₀ • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y) = x := by
  obtain ⟨hp, hd, h0, hX⟩ :=
    relation_nonzero (laurentSymbol hE s N) (T 1) (T (-1)) x c₀ M c₀⁻¹
      (parameter_unit _ N) (inv_mul_cancel₀ hc₀) hP
  exact witt_fibre_shape hE s hcover hs hn (extension _ N) (extension_zero _ N)
    (parameter_unit _ N) hp hd h0 hX

end BMSZ.Theory.LeviExtension.Effective
