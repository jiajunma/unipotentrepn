import CombUnipotent.LeviExtension.LaurentSymbolDegree
import CombUnipotent.LeviExtension.LaurentCoefficientsComplex
import CombUnipotent.LeviExtension.StableUnitTranslate
import CombUnipotent.LeviExtension.LaurentCoefficientConstant

/-! # Evaluate the symbol identity through the given inverse-single formulas -/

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

/-- Evaluate the symbol identity through the given inverse-single formulas. -/
theorem laurent_geometric_symbol
    (F : Submodule (orbitAlgebra s (grading hE)) (G → N))
    (M : Submodule (orbitAlgebra s (grading hE)) (G → laurentValues (Poly (middle Q E)) N))
    (J : ↥M ≃ₗ[ℂ] (ℤ →₀ ↥F))
    (hJ : ∀ (j : ℤ) (u : ↥F) (g : G),
      (J.symm (Finsupp.single j u)).val g =
        (laurentCoefficientsComplex (Poly (middle Q E)) N).symm (Finsupp.single j (u.val g)))
    (hx : Mixed.OnSlice hE.adapted.space N)
    (l : Coordinate V)
    (f fA fB : ↥F)
    (hfA : ∀ g : G, fA.val g = l ((s.rep g).conj (grading hE)) • f.val g)
    (hfB : ∀ g : G, fB.val g = read l (unitSymbol hE s N g) • f.val g - l ((s.rep g).conj (grading hE)) • f.val g) :
    ∀ i : ℤ, (fun g ↦ read l (laurentSymbol hE s N g)) • (J.symm (Finsupp.single i f)).val =
      (J.symm (Finsupp.single (i + 1) fA)).val + (J.symm (Finsupp.single i fB)).val := by
  intro i
  funext g
  change (read l (laurentSymbol hE s N g)) • (J.symm (Finsupp.single i f)).val g =
    (J.symm (Finsupp.single (i + 1) fA)).val g + (J.symm (Finsupp.single i fB)).val g
  rw [hJ i f g, hJ (i + 1) fA g, hJ i fB g, hfA g, hfB g]
  exact laurent_symbol_degree hE s hx l g i (f.val g)

end BMSZ.Theory.LeviExtension.Effective
