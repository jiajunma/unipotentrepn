import CombUnipotent.LeviExtension.CompactMotionPoint
import CombUnipotent.LeviExtension.OrbitChartImage
import CombUnipotent.LeviExtension.GeometricConjugationRead

/-! # Near-zero isometric motions are realized on conjugations by group elements -/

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

/-- Near-zero isometric motions are realized on conjugations by group elements. -/
theorem compact_motion_lift {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] {Q : ClassicalSpace V} {s : Cover G Q} {Y σ : Type} [AddCommGroup Y]
    [Module ℂ Y] [Finite σ] (e : Y ≃ₗ[ℂ] (σ → ℂ)) (d : Y →ₗ[ℂ] End ℂ V)
    (hd : ∀ y, d y ∈ Q.k) :
    near_zero e (fun y ↦ ∃ g : G, ∀ L : End ℂ V,
      conjugated (BMSZ.Orbit.Eigenflag.motion d y) L = (s.rep g).conj L) := by
  refine near_zero.mono (motion_isometric (C := Q) e (d := d) (fun y ↦ (hd y).1)) ?_
  intro y hy
  rcases hy with ⟨hu, hf⟩
  have hk : unit_equiv hu ∈ Q.complexK :=
    compact_motion_point (G := G) (s := s) (E := ⊥) (H := ⊥) e d hd y hu hf
  obtain ⟨g, hg⟩ := s.onto (unit_equiv hu) hk
  refine ⟨g, ?_⟩
  intro L
  calc
    conjugated (BMSZ.Orbit.Eigenflag.motion d y) L = (unit_equiv hu).conj L :=
      conjugated_equiv hu L
    _ = (s.rep g).conj L := by rw [← hg]

end BMSZ.Theory.LeviExtension.CompactBase
