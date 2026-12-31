import CombUnipotent.LeviExtension.OrbitChartImage
import CombUnipotent.LeviExtension.GeometricConjugationRead

/-! # Conjugation respects the composite of representation automorphisms -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.Orbit.Eigenflag
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment
open scoped TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] {Q : ClassicalSpace V} {E : Submodule ℂ V}
    {s : Cover G Q} {H : Subgroup G}
    {Y σ : Type} [AddCommGroup Y] [Module ℂ Y] [Finite σ]
    (e : Y ≃ₗ[ℂ] (σ → ℂ)) (d : Y →ₗ[ℂ] End ℂ V)

/-- Conjugation respects the composite of representation automorphisms. -/
theorem compact_motion_product (k g : G) (L : End ℂ V) : (s.rep k).conj ((s.rep g).conj L) = (s.rep (k * g)).conj L := by
  rw [map_mul]
  ext v
  have hinv : (s.rep k * s.rep g).symm v =
      (s.rep g).symm ((s.rep k).symm v) := by
    apply (s.rep k * s.rep g).injective
    change (s.rep k * s.rep g) ((s.rep k * s.rep g).symm v) =
      (s.rep k) ((s.rep g) ((s.rep g).symm ((s.rep k).symm v)))
    rw [(s.rep k * s.rep g).apply_symm_apply,
      (s.rep g).apply_symm_apply, (s.rep k).apply_symm_apply]
  simp [LinearEquiv.conj, hinv]

end BMSZ.Theory.LeviExtension.CompactBase
