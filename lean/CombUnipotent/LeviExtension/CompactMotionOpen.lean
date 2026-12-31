import CombUnipotent.LeviExtension.CompactMotionLift
import CombUnipotent.LeviExtension.CompactMotionProduct
import CombUnipotent.LeviExtension.OrbitChartImage
import CombUnipotent.LeviExtension.GeometricConjugationRead

/-! # Compact motions are absorbed by one group witness near zero -/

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

/-- Compact motions are absorbed by one group witness near zero. -/
theorem compact_motion_open
    (hd : ∀ y, d y ∈ Q.k)
    (N : Y → End ℂ V)
    (D : Y → H → End ℂ V)
    (t : σ)
    (hl : near_zero e (fun y ↦ e y t ≠ 0 → ∃ (g : G) (h : H), N y = (s.rep g).conj (D y h))) :
    near_zero e (fun y ↦ e y t ≠ 0 → ∃ (g : G) (h : H), conjugated (BMSZ.Orbit.Eigenflag.motion d y) (N y) = (s.rep g).conj (D y h)) := by
  refine near_zero.mono (near_zero.and (compact_motion_lift (s := s) e d hd) hl) ?_
  intro y hy hyt
  obtain ⟨k, hk⟩ := hy.1
  obtain ⟨g, h, hg⟩ := hy.2 hyt
  refine ⟨k * g, h, ?_⟩
  calc
    conjugated (BMSZ.Orbit.Eigenflag.motion d y) (N y) =
        (s.rep k).conj (N y) := hk (N y)
    _ = (s.rep k).conj ((s.rep g).conj (D y h)) := by rw [hg]
    _ = (s.rep (k * g)).conj (D y h) :=
      compact_motion_product (s := s) k g (D y h)

end BMSZ.Theory.LeviExtension.CompactBase
