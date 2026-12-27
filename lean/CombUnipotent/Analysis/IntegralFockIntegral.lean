import CombUnipotent.Analysis.IntegralFockMatch
import CombUnipotent.Analysis.IntegralThetaEquivariant

/-! # The second graded projection to the Haar integral quotient -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Analytic
open Symplectic Heisenberg MeasureTheory QuotientDual Module
open scoped Classical

variable {l : ℕ} {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {W X Y L D : Type*} [AddCommGroup W] [Module ℂ W] [Fintype D] [Group L]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {A : Heisenberg.Oscillator (G × H) l} {r : H →* (X →L[ℂ] X)}
  {j : L →* G} {P : Paths W G D}
  [TopologicalSpace L] [IsTopologicalGroup L] [CompactSpace L]
  [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
  {dl : Measure L} [IsFiniteMeasure dl]
  [dl.IsMulRightInvariant] [dl.IsOpenPosMeasure] [dl.IsInvInvariant]
  [PolynormableSpace ℂ X] [FirstCountableTopology X]
  [MeasurableSpace H] {dh : Measure H} [MeasurableMul H] [dh.IsMulRightInvariant]
  {p : Seminorm ℂ (CompletedTensor X (Model l))}
  {q : Seminorm ℂ (CompletedTensor Y (Model l))} {c : ℝ}
  {J : Pairing X Y} (I : MatrixIntegral dh (coefficients r J) (fun h ↦ A.coeff (1,h)) p q c)

attribute [local instance] Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

include dl in
theorem integral_graded (hj : Continuous j) {R : Layers W (Lift A r)}
    (hR : Layers.Good P j (full A r) R) :
    ∃ (T : Layers W (CompletedTensor X (Model l) ⧸ I.form.ker))
      (hT : Layers.Good P j ((Symplectic.target A).onQuotient I) T) (f : R.Gr →ₗ[Poly W] T.Gr),
      Function.Surjective f ∧ ∀ k x, f (hR.compact k x) = hT.compact k (f x) := by
  have := separating_lift A r
  have := separating_quotient (Pairing.closed_kernel I.continuous_form)
  have hc (x : Lift A r) : Continuous fun k ↦ full A r (j k)⁻¹ x := by
    simpa only [Function.comp_def,map_inv] using (full_strong r A hj x).comp continuous_inv
  have ha := accepts_quotient (dk := dl) (Positive.Target.rel r (Symplectic.source A))
    (σ := full A r) (i := fun k ↦ (j k)⁻¹) hc
  obtain ⟨f,hf,_,_,he⟩ := project_input A I
  exact hR.equivariant_image hc ha f hf.surjective he

end BMSZ.Analysis.SectionTen.Moment.Fock.Analytic
