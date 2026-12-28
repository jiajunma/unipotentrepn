import CombUnipotent.Theory.WavefrontColumnWeight

/-! # Continuity of the normalized inducing action before vector integration -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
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

theorem on_cover (l : LeviCover u) (x : E) :
    onLevi u π ψ hπ hψ ((embed u).rangeRestrict l) x =
      smallCharacter u ψ (includeBlock u l.2) • π l.1 x := by
  change weightedAction u π ψ hπ hψ ((embed u).rangeRestrict l) x = _
  rw [weighted_apply,delta_apply,inducing_apply]
  change (Real.sqrt (modulus u l) : ℂ) • (linearCharacter u ψ l.2 • π l.1 x) = _
  rw [smul_smul]
  rfl

theorem onP_strong (d : TraceTests u) (hp : ∀ x, Continuous (fun g ↦ π g x)) (x : E) :
    Continuous (fun p ↦ onP u π ψ hπ hψ p x) := by
  have h : Continuous (fun l ↦ onLevi u π ψ hπ hψ l x) := by
    apply (embedding_quotient u d (canonicalMeasure u d)).continuous_iff.mpr
    have hc : Continuous (fun z : LeviCover u ↦ includeBlock u z.2) :=
      (continuous_subtypeVal.comp continuous_snd).subtype_mk _
    simp only [Function.comp_def,on_cover]
    exact ((block_continuous u ψ hψ).comp hc).smul ((hp x).comp continuous_fst)
  exact h.comp (project_continuous u)

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
