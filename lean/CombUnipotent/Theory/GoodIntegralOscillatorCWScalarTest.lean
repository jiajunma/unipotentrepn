import CombUnipotent.Theory.GoodIntegralOscillatorCWGroup
import CombUnipotent.Theory.GoodIntegralOscillatorCompactIntegral
import CombUnipotent.Analysis.OpenCellInduction

/-! # Full Haar integration on an ambient subquotient -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
open WavefrontRow.Incidence.Germs.Column
variable {φ ψ : R.G → ℂ}

attribute [local instance] locally σfinite

theorem Object.scalar_test (a : Object R A) (hc : Continuous φ) (hs : HasCompactSupport φ) :
    ∃ T : A.V →L[ℂ] A.V, ∀ x (L : A.V →L[ℂ] ℂ),
      Integrable (fun g ↦ φ g * L (A.act g x)) R.dg ∧
      L (T x) = ∫ g, φ g * L (A.act g x) ∂R.dg := by
  let : UniformSpace A.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup A.V := isUniformAddGroup_of_addCommGroup
  obtain ⟨_,_,_,_⟩ := a.frechet
  have : BaireSpace A.V := frechet_baire _
  let : (uniformity A.V).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : PseudoMetricSpace A.V := UniformSpace.pseudoMetricSpace A.V
  have : CompactSpace (tsupport φ) := isCompact_iff_compactSpace.mp hs.isCompact
  let T (g : R.G) := φ g • operators A g
  have h : OpenCell.Induction.Control R.dg T := by
    constructor
    · intro x
      exact (hc.smul (a.strong x)).stronglyMeasurable
    intro r hr
    let P (g : tsupport φ) := r.comp (operators A g.val).toLinearMap
    have hb : BddAbove (Set.range P) := by
      rw [Seminorm.bddAbove_range_iff]
      intro x
      exact (isCompact_range ((hr.comp (a.strong x)).comp continuous_subtypeVal)).bddAbove
    refine ⟨fun g ↦ ‖φ g‖,⨆ g, P g,(hc.integrable_of_hasCompactSupport hs).norm,?_,
      fun _ ↦ norm_nonneg _,?_⟩
    · rw [Seminorm.coe_iSup_eq hb]
      exact Seminorm.continuous_iSup P (fun g ↦ hr.comp (operators A g.val).continuous) hb
    intro g x
    change r (φ g • operators A g x) ≤ _
    rw [map_smul_eq_mul]
    by_cases hg : g ∈ tsupport φ
    · exact mul_le_mul_of_nonneg_left (le_ciSup hb ⟨g,hg⟩ x) (norm_nonneg _)
    simp [image_eq_zero_of_notMem_tsupport hg]
  refine ⟨h.average,fun x L ↦ ?_⟩
  have he (g) : L (T g x) = φ g * L (A.act g x) := map_smul L (φ g) _
  simpa only [he] using h.represents x L

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
