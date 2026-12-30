import CombUnipotent.LeviExtension.GeometricGradingCharacter
import CombUnipotent.LeviExtension.GeometricConjugationRead
import CombUnipotent.LeviExtension.GeometricGradingEntry
import CombUnipotent.LeviExtension.BaseInvariant
import CombUnipotent.LeviExtension.RegularCoordinate

/-! # Coordinate pairings force geometric conjugation to equal x -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} (s : Cover G Q)
    [Field Ω] [Algebra ℂ Ω]
    {S : Type} [CommRing S] [Algebra ℂ S]

/-- Coordinate pairings force geometric conjugation to equal x. -/
theorem geometric_grading_evaluation (hs : ClassicalCover s) (a : End ℂ V)
    (ha : ∀ x, Q.J (a x) = a (Q.J x))
    (D : Subalgebra ℂ ((G → S) × Ω)) (x : Ω ⊗[ℂ] End ℂ V)
    (h : pairedCoordinates D (fun g : G ↦ (1 : S) ⊗ₜ[ℂ] (s.rep g).conj.toLinearMap a) x)
    (χ : CoverRing.ring s →ₐ[ℂ] Ω)
    (hχ : ∀ (f : G → ℂ) (ha' : f ∈ orbitAlgebra s a) (hc : f ∈ CoverRing.ring s) (z : Ω),
      (promote G S f, z) ∈ D → χ ⟨f, hc⟩ = z) :
    geometricConjugation s χ ((1 : Ω) ⊗ₜ[ℂ] a) = x := by
  apply read_ext
  intro l
  change read l (geometricConjugation s χ ((1 : Ω) ⊗ₜ[ℂ] a)) = read l x
  have hc : (fun g : G ↦ l ((s.rep g).conj a)) ∈ CoverRing.ring s :=
    regular_coordinate (geometric_conjugation_regular s a) l
  have ha' : (fun g : G ↦ l ((s.rep g).conj a)) ∈ orbitAlgebra s a :=
    geometric_grading_entry s hs a ha l
  have hD : (promote G S (fun g : G ↦ l ((s.rep g).conj a)), read l x) ∈ D :=
    geometric_grading_character s a D x h l
  rw [geometric_conjugation_read s χ a l hc]
  exact hχ (fun g : G ↦ l ((s.rep g).conj a)) ha' hc (read l x) hD

end BMSZ.Theory.LeviExtension.CompactBase
