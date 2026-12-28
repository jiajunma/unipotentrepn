import CombUnipotent.Theory.WavefrontGermBlockCharacter

/-! # The weighted matrix coefficient on the quotient Levi -/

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

variable (d : TraceTests u) (μ : ProductMeasure u d)

variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
    (π : A.G →* (E →L[ℂ] E)) (ψ : u.frame.native.large →* ℂ)
    (hπ : InductionStep.Genuine A.native.defining π)
    (hψ : u.frame.native.Natural ψ)

include μ in
theorem embedding_quotient : IsQuotientMap (embed u).rangeRestrict := by
  let : LocallyCompactSpace (Levi u) := (levi_closed u d μ).locallyCompactSpace
  let : LocallyCompactSpace u.frame.native.W.levi := (block_closed u).locallyCompactSpace
  let : SecondCountableTopology u.frame.native.W.levi :=
    inferInstanceAs (SecondCountableTopology (u.frame.native.W.levi : Set U.G))
  have hc : Continuous (embed u).rangeRestrict := by
    apply Continuous.subtype_mk
    exact (u.frame.continuous.comp continuous_fst).mul (continuous_subtypeVal.comp continuous_snd)
  exact ((embed u).rangeRestrict.isOpenMap_of_sigmaCompact
    (embed u).rangeRestrict_surjective hc).isQuotientMap hc (embed u).rangeRestrict_surjective

theorem weighted_pull (x : E) (L : E →L[ℂ] ℂ) (l : LeviCover u) :
    weighted u π ψ hπ hψ x L ((embed u).rangeRestrict l) =
      smallCharacter u ψ (includeBlock u l.2) * L (π l.1 x) := by
  rw [weighted,delta_apply,inducing_apply,map_smul,smul_eq_mul,← mul_assoc]
  rfl

include μ in
theorem weighted_continuous (hp : ∀ x, Continuous (fun g ↦ π g x))
    (x : E) (L : E →L[ℂ] ℂ) :
    Continuous (weighted u π ψ hπ hψ x L) := by
  apply (embedding_quotient u d μ).continuous_iff.mpr
  have hc : Continuous (fun z : LeviCover u ↦ includeBlock u z.2) :=
    (continuous_subtypeVal.comp continuous_snd).subtype_mk _
  simp only [Function.comp_def,weighted_pull]
  exact ((block_continuous u ψ hψ).comp hc).mul
    (L.continuous.comp ((hp x).comp continuous_fst))

end BMSZ.Theory.WavefrontRow.Incidence.Germs
