import CombUnipotent.LeviExtension.LaurentExtendedSymbolValue
import CombUnipotent.LeviExtension.LaurentActionEntry
import CombUnipotent.LeviExtension.LaurentSectionEvaluation
import CombUnipotent.LeviExtension.SectionCoefficientAction
import CombUnipotent.LeviExtension.LaurentMiddleOperator
import CombUnipotent.LeviExtension.LaurentCoefficientsComplex

/-! # The Laurent section evaluation satisfies the extended symbol entry formula -/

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

/-- The Laurent section evaluation satisfies the extended symbol entry formula. -/
theorem laurent_evaluation_entry
    (F : Submodule (orbitAlgebra s (grading hE)) (G → N))
    (M : Submodule (orbitAlgebra s (grading hE)) (G → laurentValues (Poly (middle Q E)) N))
    (J : ↥M ≃ₗ[ℂ] (ℤ →₀ ↥F))
    (hJ : ∀ (i : ℤ) (f : ↥F) (g : G), (J.symm (Finsupp.single i f)).val g = (laurentCoefficientsComplex (Poly (middle Q E)) N).symm (Finsupp.single i (f.val g)))
    (hm : ∀ b : laurentRing hE s N, ∀ x ∈ M, b.val • x ∈ M)
    (hx : Mixed.OnSlice hE.adapted.space N)
    (hs : ClassicalCover s)
    (hu : ∀ b : unitRing hE s N, ∀ x ∈ F, b.val • x ∈ F)
    (l : Coordinate V)
    (c : Ω)
    (hc : c ≠ 0) :
    let v := laurentSectionEvaluation (M := ↥M) (F := ↥F) Ω J c;
    ∀ x : Ω ⊗[ℂ] ↥M,
      v ((sectionCoefficientAction (laurentSymbol hE s N) (T 1) (T (-1)) M hm (some l)).baseChange Ω x) =
      c • (laurentOrbitOperator hE s hs F l).baseChange Ω (v x) +
        (laurentMiddleOperator hE s hs F hu l).baseChange Ω (v x) := by
  dsimp only
  have h := laurent_action_entry (hE := hE) (s := s) (F := F) (M := M)
    (J := J) (hJ := hJ) (hm := hm) (hx := hx) (hs := hs) (hu := hu) (l := l)
  have hv := laurent_extended_symbol_value (M := ↥M) (F := ↥F) (Ω := Ω)
    (e := J)
    (T := sectionCoefficientAction (laurentSymbol hE s N) (T 1) (T (-1)) M hm (some l))
    (A := laurentOrbitOperator hE s hs F l)
    (B := laurentMiddleOperator hE s hs F hu l)
    (c := c) (h := h) (hc := hc)
  simpa [laurentSectionEvaluation] using hv

end BMSZ.Theory.LeviExtension.Effective
