import CombUnipotent.AC.SliceBasis

/-! # Redundant trace coordinates in a noncommutative target
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open BMSZ.AC.Affine MvPolynomial
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {Q : ClassicalSpace V}

theorem expand_coordinates {R δ : Type} [Ring R] [Algebra ℂ R] [Fintype δ]
    (D : Q.g →ₗ[ℂ] R) (d : Frame Q δ)
    (F : MvPolynomial δ ℂ →ₐ[ℂ] R)
    (h : ∀ i, F (X i) = D (HC.direction Q (d.linear i))) :
  ∀ l, F ((basisEquiv d).symm (coordinate Q l)) = D (HC.direction Q l) := by
  intro l
  rw [coordinate_sum d l, Affine.direction_sum d l]
  change F ((basisEquiv d).symm
    (basisEquiv d (∑ i, C (l (d.basis i).val) * X i))) = _
  rw [AlgEquiv.symm_apply_apply]
  simp only [map_sum, map_mul, map_smul, h, ← MvPolynomial.algebraMap_eq,
    F.commutes, Algebra.smul_def]

end BMSZ.AC.Rees
