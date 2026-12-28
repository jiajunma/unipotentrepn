import CombUnipotent.Theory.WavefrontGermRank
import CombUnipotent.Theory.WavefrontGermActual

/-! # The actual compact evaluation family separates the chosen sections -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)

section
variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (π : A.G →* (E →L[ℂ] E)) (ψ : u.frame.native.large →* ℂ)
    {Y : Sections U} (V : VectorSection u ψ π Y)


theorem ev_joint (hy : ∀ y, Continuous (fun g ↦ Y.τ g y)) : Continuous (fun z : Y.X × U.native.K ↦ V.ev z.2.val z.1) := by
  have h := Compact.jointly (σ := Y.τ.comp U.native.K.subtype)
    (fun v ↦ (hy v).comp continuous_subtypeVal)
  have e : (fun z : Y.X × U.native.K ↦ V.ev z.2.val z.1) =
      (V.ev 1) ∘ (fun z : Y.X × U.native.K ↦ (Y.τ.comp U.native.K.subtype) z.2 z.1) := by
    funext z
    change V.ev z.2.val z.1 = V.ev 1 (Y.τ z.2.val z.1)
    rw [V.right,one_mul]
  rw [e]
  exact (V.ev 1).continuous.comp h

end

variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
    (π : A.G →* (E →L[ℂ] E)) (ψ : u.frame.native.large →* ℂ)
    (hπ : InductionStep.Genuine A.native.defining π)
    (hψ : u.frame.native.Natural ψ)
    {Y : Sections U} (V : VectorSection u ψ π Y)
    (hy : ∀ y, Continuous (fun g ↦ Y.τ g y))

include hπ hψ in
theorem ev_detect (v : Y.X) (hv : ∀ t : U.native.K, V.ev t.val v = 0) : v = 0 := by
  apply V.separate
  intro g
  obtain ⟨p,hp,t,rfl⟩ := u.frame.native.par.compact g
  obtain ⟨l,n,rfl⟩ := factor_parabolic u p hp
  have h := covariant u π ψ hπ hψ (V.normalized v) l n t.val
  erw [hv t,map_zero,smul_zero] at h
  rw [map_zero]
  exact h

def compactEval (hπ : InductionStep.Genuine A.native.defining π)
    (hψ : u.frame.native.Natural ψ)
    (hy : ∀ y, Continuous (fun g ↦ Y.τ g y)) : Evaluations U.native.K E Y.X where
  ev t := V.ev t.val
  joint := ev_joint u π ψ V hy
  separate := ev_detect u π ψ hπ hψ V

end BMSZ.Theory.WavefrontRow.Incidence.Germs
