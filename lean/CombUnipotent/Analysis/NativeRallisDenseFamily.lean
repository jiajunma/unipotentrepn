import CombUnipotent.Analysis.NativeRallisDenseComparison
import CombUnipotent.Analysis.NativeRallisDenseOutput

/-! # The dense embedding and the induced compact finite comparison -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open StarExact StarExact.IntegralTests MeasureTheory QuotientDual Topology
open Symplectic Heisenberg Symplectic.Two ActualMargins
open scoped Classical
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient
  StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {E V : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [ContinuousSMul ℂ E]

namespace Family
variable (F : Family A U R s xs q) (Z : F.Iterates π J μ)

variable (h : Setup s xs q)
  (hπ : ∀ x, Continuous fun g ↦ π g x)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)

include h hπ hb hμ

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1200000 in
theorem induction_of_dense {L : Characters s → Sections R} {Y : Characters s → Sections U}
    (p : ∀ j, F.IntegralData π J (L j) (Y j))
    (e : (∀ i, F.space i) →L[ℂ] (∀ j, (L j).X))
    (hi : Function.Injective e) (hd : DenseRange e)
    (he : ∀ g x, e (piAct F.action g x) = piAct (fun j a ↦ (L j).τ a) g (e x)) :
    Sections.DenseComparison (X := ∀ i, F.OutputSpace Z i) (piAct (F.output Z)) Y := by
  obtain ⟨d,h₁,h₂,h₃⟩ := F.star_dense Z h hπ hb hμ p e hi hd he
  choose _ Q _ using p
  let : ∀ i, UniformSpace (F.OutputSpace Z i) := F.outUniform Z
  let : ∀ i, IsUniformAddGroup (F.OutputSpace Z i) := F.outGroup Z
  let : ∀ i, CompleteSpace (F.OutputSpace Z i) := F.outComplete Z
  let : ∀ i, FirstCountableTopology (F.OutputSpace Z i) :=
    fun i ↦ first_quotient (Z i).I.left.form.ker
  let : ∀ i, PolynormableSpace ℂ (F.OutputSpace Z i) :=
    fun i ↦ polynormable_quotient (Z i).I.left.form.ker
  exact Sections.dense_comparison (d := d) Q
    (fun x ↦ continuous_pi fun i ↦ F.output_strong Z i (x i))
    (F.sum_growth Z h hμ) h₁ h₂ h₃

end Family
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
