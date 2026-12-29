import CombUnipotent.LeviExtension.Actual
import CombUnipotent.Analysis.IntegralCycleFamilyParabolicSaturation

/-! # Both Levi blocks before saturation by the full complex group -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.SectionTen.HarishChandra Analysis.StarExact.Decay
open GoodIntegral.Generation GoodOscillator
open scoped Classical

open Module Orbit ClassicalSpace Isotropic Cycle.Stabilizer.FamilyBounds
attribute [local instance] jointModule joint_tower

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {P : Submodule ℂ V} (hp : Isotropic C P)
  (e : W ≃ₗ[ℂ] middle C P)

variable {R : Type} [AddCommGroup R] [Module ℂ R] (b : R ≃ₗ[ℂ] P)

/-- Translate both Levi blocks by the nilradical of the chosen flag
and saturate. The second projection of the set need not be a point. -/
def jointSaturation (D : Set (End ℂ W × End ℂ R)) : Set (End ℂ V) :=
  {T | ∃ Y Z, (Y,Z) ∈ D ∧ ∃ N ∈ hp.fullSet (b.conj Z) (e.conj Y), FullOrbit C N T}

variable {X : Type} [AddCommGroup X] [Module ℂ X] (F : Layers W X)

/-- Matrix points of the support of the joint symbol module. -/
def jointMatrices (R : Type) [AddCommGroup R] [Module ℂ R] (F : Layers W X) :
    Set (End ℂ W × End ℂ R) :=
  {z | pairPoint W R z.1 z.2 ∈ support (JointRing W R) F.Gr}

theorem jointMatrices_iff {Y : End ℂ W} {Z : End ℂ R} :
    (Y,Z) ∈ jointMatrices R F ↔ Z = 0 ∧ point Y ∈ support (Poly W) F.Gr :=
  joint_point_iff W R F.Gr Y Z

theorem saturation_eq :
    jointSaturation hp e b (jointMatrices R F) =
      Weak.saturation hp e {x | point x ∈ support (Poly W) F.Gr} := by
  ext T
  constructor
  · rintro ⟨Y,Z,h,N,hN,hT⟩
    obtain ⟨rfl,hY⟩ := (jointMatrices_iff F).mp h
    rw [map_zero] at hN
    exact ⟨Y,hY,N,hN,hT⟩
  rintro ⟨Y,hY,N,hN,hT⟩
  exact ⟨Y,0,(jointMatrices_iff F).mpr ⟨rfl,hY⟩,N,by rwa [map_zero],hT⟩

end BMSZ.Theory.LeviExtension
