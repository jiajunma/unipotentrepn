import CombUnipotent.LeviExtension.LaurentGeometricSymbol
import CombUnipotent.LeviExtension.SectionCoefficientApply
import CombUnipotent.LeviExtension.LaurentOrbitOperatorValue
import CombUnipotent.LeviExtension.LaurentMiddleOperatorValue
import CombUnipotent.LeviExtension.SectionCoefficientAction
import CombUnipotent.LeviExtension.LaurentMiddleOperator
import CombUnipotent.LeviExtension.LaurentCoefficientsComplex

/-! # The Laurent action entry equals the sum of the two geometric symbol terms -/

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

/-- The Laurent action entry equals the sum of the two geometric symbol terms. -/
theorem laurent_action_entry
    (F : Submodule (orbitAlgebra s (grading hE)) (G → N))
    (M : Submodule (orbitAlgebra s (grading hE)) (G → laurentValues (Poly (middle Q E)) N))
    (J : ↥M ≃ₗ[ℂ] (ℤ →₀ ↥F))
    (hJ : ∀ (j : ℤ) (u : ↥F) (g : G),
      (J.symm (Finsupp.single j u)).val g =
        (laurentCoefficientsComplex (Poly (middle Q E)) N).symm (Finsupp.single j (u.val g)))
    (hm : ∀ b : laurentRing hE s N, ∀ x ∈ M, b.val • x ∈ M)
    (hx : Mixed.OnSlice hE.adapted.space N)
    (hs : ClassicalCover s)
    (hu : ∀ b : unitRing hE s N, ∀ x ∈ F, b.val • x ∈ F)
    (l : Coordinate V) :
    ∀ (i : ℤ) (f : ↥F),
      (sectionCoefficientAction (laurentSymbol hE s N) (T 1) (T (-1)) M hm (some l))
          (J.symm (Finsupp.single i f)) =
        J.symm (Finsupp.single (i + 1) (laurentOrbitOperator hE s hs F l f)) +
          J.symm (Finsupp.single i (laurentMiddleOperator hE s hs F hu l f)) := by
  intro i f
  have hfA : ∀ g : G,
      ((laurentOrbitOperator hE s hs F l) f).val g =
        l ((s.rep g).conj (grading hE)) • f.val g := by
    intro g
    exact laurent_orbit_operator_value
      (hE := hE) (s := s) (F := F) (hs := hs) (l := l) (f := f) (g := g)
  have hfB : ∀ g : G,
      ((laurentMiddleOperator hE s hs F hu l) f).val g =
        read l (unitSymbol hE s N g) • f.val g -
          l ((s.rep g).conj (grading hE)) • f.val g := by
    intro g
    exact laurent_middle_operator_value
      (hE := hE) (s := s) (F := F) (hs := hs) (hu := hu) (l := l) (f := f) (g := g)
  have hgeo := laurent_geometric_symbol
    (hE := hE) (s := s) (F := F) (M := M) (J := J) (hJ := hJ)
    (hx := hx) (l := l) (f := f)
    (fA := (laurentOrbitOperator hE s hs F l) f)
    (fB := (laurentMiddleOperator hE s hs F hu l) f)
    (hfA := hfA) (hfB := hfB) (i := i)
  have htotal :
      (totalCoefficient (laurentSymbol hE s N) (T 1) (T (-1)) (some l)).val =
        (fun g ↦ read l (laurentSymbol hE s N g)) := by
    simp [totalCoefficient]
  apply Subtype.ext
  rw [section_coefficient_apply (laurentSymbol hE s N) (T 1) (T (-1)) M hm
    (some l) (J.symm (Finsupp.single i f))]
  rw [htotal]
  simpa using hgeo

end BMSZ.Theory.LeviExtension.Effective
