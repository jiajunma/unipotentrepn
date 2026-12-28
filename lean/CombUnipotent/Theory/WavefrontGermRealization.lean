import CombUnipotent.Theory.WavefrontGermBlocks

/-! # The entire normalized smooth induction, including the determinant twists -/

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

variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
    (π : A.G →* (E →L[ℂ] E)) (ψ : u.frame.native.large →* ℂ)
    (hπ : InductionStep.Genuine A.native.defining π)
    (hψ : u.frame.native.Natural ψ)

open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing

theorem normalized_iff (f : U.G → E) :
    Normalized u ψ π f ↔
      (∀ (l : E →L[ℂ] ℂ) n, Extension.order {d | Direction d} (fun y ↦ l (f y)) n) ∧
      Covariant u π ψ hπ hψ f := by
  refine ⟨fun hf ↦ ⟨hf.smooth,covariant u π ψ hπ hψ hf⟩,?_⟩
  rintro ⟨hs,h⟩
  exact ⟨hs,Covariant.small u π ψ hπ hψ h,Covariant.middle u π ψ hπ hψ h⟩

theorem realization {Y : Sections U} (V : VectorSection u ψ π Y) (f : U.G → E) :
    (∃! v : Y.X, ∀ y, V.ev y v = f y) ↔
      (∀ (l : E →L[ℂ] ℂ) n, Extension.order {d | Direction d} (fun y ↦ l (f y)) n) ∧
      Covariant u π ψ hπ hψ f := by
  rw [← normalized_iff]
  constructor
  · rintro ⟨v,hv,_⟩
    rw [← funext hv]
    exact V.normalized v
  intro hf
  obtain ⟨v,hv⟩ := V.full f hf
  exact ⟨v,hv,fun w hw ↦ V.separate w v fun y ↦ (hw y).trans (hv y).symm⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
