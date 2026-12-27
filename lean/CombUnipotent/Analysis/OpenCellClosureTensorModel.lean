import CombUnipotent.Analysis.OpenCellClosureTensorSmooth

/-! # A single-factor smoothness test for the two induced representations -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Closure
open scoped InnerProductSpace
open StarExact

variable {H D A Y E F : Type*} [Group H]
  [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
  [AddCommGroup A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  {π : H → D →L[ℂ] D} {σ : H → A →L[ℂ] A}
  {B : Pairing D A} {T : Pairing E F}
  {r : F →L[ℂ] Y} {L : E →L[ℂ] A} {R : F →L[ℂ] D}
variable {K Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {i : K → H} {j : A →L[ℂ] Q} {v : D →L⋆[ℂ] Q}
variable [Group K] [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [OpensMeasurableSpace K] [SecondCountableTopology K]
  {dk : Measure K} [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]
variable {P : Set (ℝ → K)} {V : Set (ℝ → H)}
variable [PolynormableSpace ℂ A] [PolynormableSpace ℂ D]
  [FirstCountableTopology A] [CompleteSpace A] [T2Space A]
variable {τ : H → F →L[ℂ] F}

variable {X W : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [PolynormableSpace ℂ W] [FirstCountableTopology W] [CompleteSpace W] [T2Space W]
  {M : Pairing (CompletedTensor X W) Y} {ρ : H → W →L[ℂ] W}
  {l : E →L[ℂ] CompletedTensor X W}

/-- Scalar tests on one inducing factor suffice. -/
structure Regular (i : K → H) (V : Set (ℝ → H)) (ρ : H → W →L[ℂ] W) : Prop where
  smooth : ∀ p ∈ V, Smooth (ρ ∘ p)
  compact : ∀ x, Continuous fun k ↦ ρ (i k) x
  one : ∀ x, ρ (i 1) x = x

omit [IsUniformAddGroup D] in
theorem Small.of_tensor
    (s : Small dk i π σ B P V j v) (h : Invariant M r (right X ∘ ρ) τ)
    (t : Tests T M l.toLinearMap r.toLinearMap)
    (hc : Continuous fun z : (CompletedTensor X W) × Y ↦ M z.1 z.2)
    (hρ : Regular i V ρ)
    (he : ∀ x y, T x y = B (R y) (L x))
    (ol : IsOpenMap L) (sl : Function.Surjective L)
    (or' : IsOpenMap R) (sr : Function.Surjective R)
    (hf : ∀ g y, R (τ g y) = π g (R y)) :
    ∃ g : A ≃L[ℂ] Star M, (∀ x, g (L x) = M.ker.mkQ (l x)) ∧
      ∀ k a, g (σ k a) = h.action t k (g a) := by
  have : PolynormableSpace ℂ (CompletedTensor X W) := CompletedTensor.polynormable
  have : FirstCountableTopology (CompletedTensor X W) := CompletedTensor.first_countable
  refine s.of_average h t hc (tensor_weak hρ.smooth)
    (right_continuous (S := ρ ∘ i) hρ.compact) ?_ he ol sl or' sr hf
  intro x
  have e : ρ (i 1) = ContinuousLinearMap.id ℂ W :=
    ContinuousLinearMap.ext (fun y ↦ hρ.one y)
  change right X (ρ (i 1)) x = x
  rw [e,right,CompletedTensor.map_id]
  rfl

omit [IsUniformAddGroup A] [PolynormableSpace ℂ A] [FirstCountableTopology A]
  [CompleteSpace A] [T2Space A] [FirstCountableTopology X] [dk.IsOpenPosMeasure]
  [IsFiniteMeasure dk] [CompactSpace K] [OpensMeasurableSpace K] [Group H] [MeasurableSpace K] in
theorem Regular.quotient (h : Regular i V ρ)
    {f : CompletedTensor X W →L[ℂ] A} (hs : Function.Surjective f)
    (he : ∀ g z, f (right X (ρ g) z) = σ g (f z)) : Regular i V σ := by
  constructor
  · intro p hp a L
    obtain ⟨z,rfl⟩ := hs a
    simp only [Function.comp_apply,← he]
    exact (h.smooth p hp).tensor z (L.comp f)
  · intro a
    obtain ⟨z,rfl⟩ := hs a
    simp only [← he]
    exact f.continuous.comp (right_continuous (S := ρ ∘ i) h.compact z)
  · intro a
    obtain ⟨z,rfl⟩ := hs a
    have e : ρ (i 1) = ContinuousLinearMap.id ℂ W :=
      ContinuousLinearMap.ext (fun y ↦ h.one y)
    rw [← he,e,right,CompletedTensor.map_id]
    rfl

end Closure
end BMSZ.Analysis.OpenCell
