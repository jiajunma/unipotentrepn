import CombUnipotent.LeviExtension.EffectiveOrbit
import CombUnipotent.LeviExtension.BaseOrbit

/-! # Conjugation and grading translate compatibly under a Levi factor -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

open Analysis.SectionTen.Moment
open scoped TensorProduct
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}

/-- Conjugation and grading translate compatibly under a Levi factor. -/
theorem stable_unit_translate (hl : H ≤ levi s E) (g : G) (h : H) (l : Coordinate V) :
    l ((s.rep (g * h.val)).conj (grading hE)) = l ((s.rep g).conj (grading hE)) ∧
      l.comp (s.rep (g * h.val)).conj.toLinearMap =
        (l.comp (s.rep g).conj.toLinearMap).comp (s.rep h.val).conj.toLinearMap := by
  constructor
  · have hfix : fixes s (grading hE) h.val :=
      (fixes_iff_levi hE s h.val).2 (hl h.property)
    have hmul : g⁻¹ * (g * h.val) = h.val := by simp
    have hgh : fixes s (grading hE) (g⁻¹ * (g * h.val)) := by
      rw [hmul]
      exact hfix
    have hconj :=
      ((orbit_fibre s (grading hE) g (g * h.val)).2 hgh).symm
    exact congrArg l hconj
  · have hrep : s.rep (g * h.val) = s.rep g * s.rep h.val :=
      map_mul s.rep g h.val
    have hA : (s.rep (g * h.val)).conj.toLinearMap =
        (s.rep g).conj.toLinearMap.comp (s.rep h.val).conj.toLinearMap := by
      ext y z
      change (s.rep (g * h.val)) (y ((s.rep (g * h.val)).symm z)) =
        (s.rep g) ((s.rep h.val)
          (y ((s.rep h.val).symm ((s.rep g).symm z))))
      rw [hrep]
      simp
      rfl
    calc
      l.comp (s.rep (g * h.val)).conj.toLinearMap =
          l.comp ((s.rep g).conj.toLinearMap.comp
            (s.rep h.val).conj.toLinearMap) := by rw [hA]
      _ = (l.comp (s.rep g).conj.toLinearMap).comp
          (s.rep h.val).conj.toLinearMap := by
        apply LinearMap.ext
        intro y
        rfl

end BMSZ.Theory.LeviExtension.CompactBase
