import CombUnipotent.LeviExtension.WittPunctured

/-! # Conjugation by i times the inverse of l cancels the inner l-conjugation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {X J Y : End ℂ V} {G : Type} [Group G] (s : Cover G Q)

/-- Conjugation by i times the inverse of l cancels the inner l-conjugation. -/
theorem pencil_orbit_sum (i l : V ≃ₗ[ℂ] V) (A : End ℂ V) :
    (i * l⁻¹).conj (l.conj A) = i.conj A := by
  apply LinearMap.ext
  intro v
  change (i * l⁻¹)
      (l (A (l.symm ((i * l⁻¹).symm v)))) =
    i (A (i.symm v))
  have hmul : ∀ w : V, (i * l⁻¹) (l w) = i w := by
    intro w
    change i (l.symm (l w)) = i w
    rw [l.symm_apply_apply]
  have hm : (i * l⁻¹) (l (i.symm v)) = v := by
    exact (hmul (i.symm v)).trans (i.apply_symm_apply v)
  have h : (i * l⁻¹).symm v = l (i.symm v) := by
    apply (i * l⁻¹).injective
    exact ((i * l⁻¹).apply_symm_apply v).trans hm.symm
  rw [h, l.symm_apply_apply]
  exact hmul (A (i.symm v))

end BMSZ.Theory.LeviExtension.Effective
