import CombUnipotent.Analysis.NativeRallisSource
import CombUnipotent.Analysis.NativeRallisTarget
import CombUnipotent.Theory.GoodIntegralFullIntegral

/-!
# The star product for the normalized open orbit on arbitrary paired spaces

The scalar sections and their reciprocal determine the two large models.
Both small models are constructed on the same quotient chart. No cycle
or irreducibility hypotheses enter the argument.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms Analysis.RootDensity
open Analysis.OpenCell.Kernel Analysis.Positive MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {AG UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {Z : Family AG UG RG s xs q} {k : Cases s xs}
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [T2Space E] [CompleteSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ H] [FirstCountableTopology H] [T2Space H] [CompleteSpace H]
open Analysis.QuotientDual Analysis.Symplectic Orbit Orbit.MYD
open Analysis.SectionTen.Moment
variable {π : AG.G →* (E →L[ℂ] E)} {σ : AG.G →* (H →L[ℂ] H)} {B : Pairing E H}
  {μ : ℝ} (r : SmoothPair AG π σ B) (h : Setup s xs q)
  (hb : Bounded AG.native.geometry AG.sig.kind.mult μ AG.native.profile π B)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
variable {u : Z.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L : Sections RG} {Y : Sections UG}

include h r hb hμ

set_option maxHeartbeats 5200000 in
theorem InducedCharts.integral (hψ : u.frame.native.Natural ψ)
    (S : ScalarSection u ψ L) (w : InducedCharts π σ u ψ Y) :
    Z.IntegralData π B L Y := by
  obtain ⟨L',⟨S'⟩⟩ := reciprocal_exists S hψ.continuous
  obtain ⟨hτ,hτ'⟩ := (automatic_scalar u ψ hψ.continuous).regular hψ S S'
  obtain ⟨a,b⟩ := scalar_bounds u hψ
  cases w with
  | charts P P' hpr hσ hπ =>
    obtain ⟨V₁,_,hT₁,h₁⟩ := P.standard a hσ
    obtain ⟨V₂,_,hT₂,h₂⟩ := P'.standard b hπ
    let R := TargetSections.mk V₁ (NativeCoordinates.in_matrix u.first r.moderate)
    let R' := TargetSections.mk V₂ (NativeCoordinates.in_matrix u.first r.dualModerate)
    have wk := InfinitesimalAction.weak
      (averaged V₁.source _ (fun g y z ↦ by rw [Induction.Model.rightF,V₁.right]) h₁)
    have wk' := InfinitesimalAction.weak
      (averaged V₂.source _ (fun g y z ↦ by rw [Induction.Model.rightF,V₂.right]) h₂)
    obtain ⟨hcont,hpow,hdeck⟩ := hψ
    obtain ⟨⟨_,hc⟩,⟨_,hc'⟩⟩ :=
      Chart.controlled u h (Submodule.zero_mem _) r.genuine r.paired Measure.haar ψ hcont hpow hdeck
    have hd := Chart.elementary u R hpr hc r.strong wk
    have hd' := Chart.elementary u R' hpr hc' r.dualStrong wk'
    exact Z.native_7_5_integral (j := r.j) (v := r.v)
      (P₁ := {d | Direction d}) (π₀ := L.τ) (σ₀ := L'.τ)
      k h (Submodule.zero_mem _) u ψ hcont R R' hpr (scalarValues S) (scalarValues S')
      hpow r.genuine hdeck (scalarValues_right S) (scalarValues_right S')
      (scalarValues_injective S) (scalarValues_injective S') characterValue_on characterValue_on
      S.full S'.full (Chart.compact u hτ) (Chart.compact u hτ') hd hd' r.invariant r.admissible
      r.form r.injective r.dualInjective r.dense r.dualDense r.isometry
      r.smooth r.dualSmooth r.weak r.dualWeak hT₁ hT₂ (fun _ hd ↦ hd)
      (Chart.regular u wk) (Chart.regular u wk') (Chart.restrict u hτ)
      (Chart.restrict u hτ').smooth r.strong hb hμ

/-- Both models are computed before using any decomposition of the
principal series. -/
theorem theorem_7_5 (hψ : u.frame.native.Natural ψ) (S : ScalarSection u ψ L) :
    ∃ Y, InducedCharts π σ u ψ Y ∧ Z.IntegralData π B L Y := by
  obtain ⟨Y,hY⟩ := target_exists π σ hψ
  exact ⟨Y,hY,hY.integral r h hb hμ hψ S⟩

end BMSZ.Theory.GoodIntegral.Directional
