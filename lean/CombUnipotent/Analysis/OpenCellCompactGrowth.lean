import CombUnipotent.Analysis.OpenCellCompactComparisonFull
import CombUnipotent.Analysis.QuotientDualBound
import CombUnipotent.Analysis.ActualExtensionCutoff

/-! # The signed restriction margin from the original Definition 6.5 -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open RootDensity ActualExtension
variable {G K E U F V F' V' α : Type*} [MeasurableSpace G] [TopologicalSpace K]
  [MeasurableSpace K] [OpensMeasurableSpace K] {μ : Measure G} {dk : Measure K} [SFinite dk]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V]
  [AddCommGroup F'] [Module ℂ F'] [UniformSpace F']
  [AddCommGroup V'] [Module ℂ V'] [TopologicalSpace V']
  {ρ : G → E →L[ℂ] E} {B : Pairing E U} {A : G → Pairing E U} {S' : G → Pairing F' V'}
  {a : F →L[ℂ] F'} {b : V →L[ℂ] V'} {W : View dk S'}
  {s₁ s₂ o : Signature} {κ : ℕ} {ν₀ β : ℝ}

/-- Geometric radial input. The first representation's bound and the
strict inequality are arguments of the comparison below. -/
structure GrowthInput (μ : Measure G) (dk : Measure K) (W : View dk S')
    (s₁ s₂ o : Signature) (κ : ℕ) (ν₀ : ℝ) where
  ambient : Ambient s₁ s₂ o
  dimension : s₂.dim = s₁.dim + 2*κ
  J : Coord s₁.rank → ℝ
  Ξ : Coord s₁.rank → ℝ
  Ξ' : Coord o.rank → ℝ
  T : Cartan μ J
  coord : Measurable T.coord
  density : Density s₁.kind.alpha s₁.kind.beta (s₁.kind.nu s₁.dim) J
  source : HC s₁.kind.alpha s₁.kind.beta (s₁.kind.nu s₁.dim) Ξ
  large : HC o.kind.alpha o.kind.beta (o.kind.nu o.dim) Ξ'
  sectionAt : Coord o.rank → K → ℂ
  embedding : ∀ g, spherical dk (W.ρ g) =
    spherical dk (sectionAt (embed ambient.rank (T.coord g)))
  wal : ExpBound (growth o.kind.alpha o.kind.beta (o.kind.nu o.dim)
    (exponent o.kind o.dim ν₀)) (fun t ↦ spherical dk (sectionAt t))
  measurable : Measurable (Function.uncurry W.ρ)
  move : Measurable (fun z : G × K ↦ (W.action z.1).move z.2)

theorem GrowthInput.data (R : GrowthInput μ dk W s₁ s₂ o κ ν₀)
    (d : RadialPolynomial.Geometry R.T.coord α)
    (h : QuotientDual.Bounded d s₁.kind.mult β R.Ξ ρ B)
    (hβ : 2*|ν₀| - κ - s₁.kind.mult < β)
    (ha : ∀ g x y, A g x y = B (ρ g x) y)
    (hm : ∀ x y, Measurable fun g ↦ A g x y) :
    ∃ p q u, Data μ W A (pull a b S') a b p q u := by
  obtain ⟨U,p,q,_,hu,hp,hq,hb⟩ := h.control R.source.pos
  have hn : 0 ≤ s₁.kind.mult := by cases s₁.kind <;> norm_num [Kind.mult]
  obtain ⟨M,hM,hpos,hU,hb'⟩ := regularize hn R.source hu
  obtain ⟨l,⟨D⟩⟩ := radial_of_ambient (U := M ∘ R.T.coord) R.ambient
    R.dimension R.T R.density R.source R.large hb' (fun _ ↦ le_rfl)
    R.sectionAt R.embedding R.wal
  refine ⟨p,q,_,Data.of_radial D (by linarith) ?_ hp hq
    (hM.measurable.comp R.coord) (fun g ↦ (hpos _).le) hm R.measurable R.move
    (fun _ _ _ ↦ rfl)⟩
  intro g x y
  rw [ha]
  exact (hb _ _ _).trans (mul_le_mul_of_nonneg_left (hU _) (by positivity))
end Compact
end BMSZ.Analysis.OpenCell
