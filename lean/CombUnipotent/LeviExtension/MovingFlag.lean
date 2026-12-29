import CombUnipotent.LeviExtension.Saturation

/-! # Joint saturation and the moving isotropic flag -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.SectionTen.HarishChandra Analysis.StarExact.Decay
open GoodIntegral.Generation GoodOscillator
open scoped Classical

open Module Orbit ClassicalSpace Isotropic Cycle.Stabilizer.FamilyBounds
attribute [local instance] jointModule joint_tower

open ClassicalSpace.PolarOrbit OrbitFibre OrbitFibre.Polarized
open Cycle Cycle.Stabilizer Cayley.KS

variable {S U : ClassicalGroup} {d : S.CoverData} {d' : U.CoverData}
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {π : S.G →* (X →L[ℂ] X)} {ρ : U.G →* (Y →L[ℂ] Y)}
  {F : Layers S.V X} {M : Layers U.V Y}
  {P : Submodule ℂ U.V} (hp : Isotropic U.space P)
  (e : S.V ≃ₗ[ℂ] middle U.space P)
  {R : Type} [AddCommGroup R] [Module ℂ R] (b : R ≃ₗ[ℂ] P)
  {xs : DualPart} {v : SYD.Cycle}

variable (he : ∀ T ∈ S.space.g, e.conj T ∈ hp.adapted.space.g)
  (w : (Weak.actual d xs).has π v)
  (f : Layers.Good (S.native.paths d.finite) S.native.K.subtype π F)

include he w f

theorem source_bounds (T) (hT : T ∈ Weak.matrices (A := S) F) :
    e.conj T ∈ hp.adapted.space.g ∧ Below T xs := by
  obtain ⟨a,ha,rfl⟩ := WavefrontRow.marked d xs w
  exact ⟨he _ (Weak.supported_in_p (d := d) f hT).1,Weak.bounded_source d ha f T hT⟩

/-- Passing to the rank description does not lose the lower strata
of the associated variety. -/
theorem moving_flag :
    jointSaturation hp e b (jointMatrices R F) =
      Weak.scalar_locus U.space (finrank ℂ P) (Weak.matrices (A := S) F) := by
  rw [saturation_eq]
  apply Weak.saturation_eq
  intro T hT
  obtain ⟨hg,hr⟩ := source_bounds hp e he w f T hT
  have h := hr xs.length
  rw [List.drop_length,List.sum_nil,Nat.le_zero] at h
  exact ⟨hg,xs.length,LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h)⟩

end BMSZ.Theory.LeviExtension
