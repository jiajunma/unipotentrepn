import CombUnipotent.Analysis.NativeRallisSplitIterates

/-! # Passing the direct isomorphism through both integrals -/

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

variable (h : ∀ i, Split (F.S i).sig A.sig U.sig (kappa s xs.sum (q.1+q.2)))
  (hπ : ∀ x, Continuous fun g ↦ π g x)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
  (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)

include h hπ hb hμ

set_option maxHeartbeats 1200000 in
theorem star_sum_of_splits {L : Characters s → Sections R} {Y : Characters s → Sections U}
    (p : ∀ j, F.IntegralData π J (L j) (Y j))
    (e : (∀ i, F.space i) ≃L[ℂ] (∀ j, (L j).X))
    (he : ∀ g x, e (piAct F.action g x) = piAct (fun j a ↦ (L j).τ a) g (e x)) :
    F.InducedSum Z Y := by
  choose P τ hT hP using fun i ↦ F.integral_test_of_splits Z i h hπ hb hμ
  choose D DY hD using p
  let := fun j ↦ (D j).add
  let := fun j ↦ (D j).mod
  let := fun j ↦ (D j).top
  have hL := CompactSource.sum (fun j ↦ (D j).compact)
  have ha := (CompactAverages.sum hT).of_injection (f := e.toContinuousLinearMap) hL e.injective he
  have ht := ha.compare (f := e.toContinuousLinearMap) hL.toCompactPair R.native.separates
    e.injective he
  exact (Presents.sum hP).equiv (Presents.sum hD) e ht (fun g ↦ he (F.j g))
    (fun g ↦ he (F.ι g))

end Family
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
