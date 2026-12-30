import CombUnipotent.LeviExtension.LaurentGeometricSymbol
import CombUnipotent.LeviExtension.LaurentScalarEntry
import CombUnipotent.LeviExtension.LaurentCovariantSingle
import CombUnipotent.LeviExtension.TotalCoefficient
import CombUnipotent.LeviExtension.LaurentCoefficientsComplex

/-! # Each Laurent symbol entry preserves the covariant submodule -/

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

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Each Laurent symbol entry preserves the covariant submodule. -/
theorem laurent_covariant_entry
    (F : Submodule (orbitAlgebra s (grading hE)) (G → N))
    (M : Submodule (orbitAlgebra s (grading hE)) (G → laurentValues (Poly (middle Q E)) N))
    (J : ↥M ≃ₗ[ℂ] (ℤ →₀ ↥F))
    (hJ : ∀ (j : ℤ) (u : ↥F) (g : G),
      (J.symm (Finsupp.single j u)).val g =
        (laurentCoefficientsComplex (Poly (middle Q E)) N).symm (Finsupp.single j (u.val g)))
    (hx : Mixed.OnSlice hE.adapted.space N)
    (hs : ClassicalCover s)
    (hu : ∀ b : unitRing hE s N, ∀ x ∈ F, b.val • x ∈ F) :
    ∀ (l : Coordinate V), ∀ (x : G → laurentValues (Poly (middle Q E)) N), x ∈ M →
      (fun g ↦ read l (laurentSymbol hE s N g)) • x ∈ M := by
  intro l x hxM
  let b : G → punctured (Poly (middle Q E)) N :=
    fun g ↦ read l (laurentSymbol hE s N g)
  have hb : ∀ (i : ℤ) (f : ↥F), b • (J.symm (Finsupp.single i f)).val ∈ M := by
    intro i f
    have hA : (fun g ↦ l ((s.rep g).conj (grading hE))) ∈ orbitAlgebra s (grading hE) :=
      laurent_scalar_entry (hE := hE) (s := s) hs l
    let a : orbitAlgebra s (grading hE) :=
      ⟨fun g ↦ l ((s.rep g).conj (grading hE)), hA⟩
    let fA : ↥F := a • f
    have hfA : ∀ g : G, fA.val g = l ((s.rep g).conj (grading hE)) • f.val g := by
      intro g
      rfl
    let u : unitRing hE s N :=
      totalCoefficient (unitSymbol hE s N) 1 1 (some l)
    have hU : u.val • f.val ∈ F := hu u f.val f.property
    let fU : ↥F := ⟨u.val • f.val, hU⟩
    have hfU : ∀ g : G, fU.val g = read l (unitSymbol hE s N g) • f.val g := by
      intro g
      change u.val g • f.val g = _
      have huval : u.val g = read l (unitSymbol hE s N g) := by
        simp [u, totalCoefficient]
      rw [huval]
    let fB : ↥F := fU - fA
    have hfB : ∀ g : G, fB.val g =
        read l (unitSymbol hE s N g) • f.val g -
          l ((s.rep g).conj (grading hE)) • f.val g := by
      intro g
      change fU.val g - fA.val g = _
      rw [hfU g, hfA g]
    have hgeom := laurent_geometric_symbol (hE := hE) (s := s)
      F M J hJ hx l f fA fB hfA hfB i
    change (fun g ↦ read l (laurentSymbol hE s N g)) •
      (J.symm (Finsupp.single i f)).val ∈ M
    rw [hgeom]
    exact M.add_mem (J.symm (Finsupp.single (i + 1) fA)).property
      (J.symm (Finsupp.single i fB)).property
  exact laurent_covariant_single (hE := hE) (s := s) F M J b hb x hxM

end BMSZ.Theory.LeviExtension.Effective
