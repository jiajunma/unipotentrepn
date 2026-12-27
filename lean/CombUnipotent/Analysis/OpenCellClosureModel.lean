import CombUnipotent.Analysis.OpenCellClosureUniform

/-! # A compact Hilbert criterion for Construction, Lemma 7.8 -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Closure
open scoped InnerProductSpace
variable {H D A U : Type*} [Group H]
  [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
  [AddCommGroup A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [IsUniformAddGroup U]
  {π : H → D →L[ℂ] D} {σ : H → A →L[ℂ] A} {ρ : H → U →L[ℂ] U}
  {B : Pairing D A} {C : Pairing D U} {φ : A →L[ℂ] U}
variable {K Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {i : K → H} {j : A →L[ℂ] Q} {v : D →L⋆[ℂ] Q}
variable [Group K] [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [OpensMeasurableSpace K] [SecondCountableTopology K]
  {dk : Measure K} [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]

/-- Only properties of the small representation, its paired dual, and
the compact subgroup enter here. In particular no estimate, regularity
of weak functionals or admissibility of the large quotient is assumed. -/
structure Small (dk : Measure K) (i : K → H) (π : H → D →L[ℂ] D)
    (σ : H → A →L[ℂ] A) (B : Pairing D A) (P : Set (ℝ → K)) (V : Set (ℝ → H))
    (j : A →L[ℂ] Q) (v : D →L⋆[ℂ] Q) : Prop where
  paired : QuotientDual.Paired π σ B
  metric : MetricPair i σ B j v
  dual : SmoothTopology (π ∘ i) P (normD v)
  model : SmoothTopology σ V (normA j)
  weak : WeakOn σ V
  pos : ∀ p ∈ P, (i ∘ p) ∈ V
  neg : ∀ p ∈ P, (fun t ↦ (i (p t))⁻¹) ∈ V
  continuous : ∀ a, Continuous fun k ↦ σ (i k) a
  inverse : ∀ a, Continuous fun k ↦ σ (i k)⁻¹ a
  one : ∀ a, σ (i 1)⁻¹ a = a
  admissible : Admissible dk i π
  separates : (Kernels.algebra (K := K)).SeparatesPoints

variable {P : Set (ℝ → K)} {V : Set (ℝ → H)}
variable [PolynormableSpace ℂ A] [PolynormableSpace ℂ U] [PolynormableSpace ℂ D]
  [FirstCountableTopology A] [CompleteSpace A] [T2Space A]
  [FirstCountableTopology U] [CompleteSpace U] [T2Space U]

variable (s : Small dk i π σ B P V j v)
include s

omit [IsUniformAddGroup D] in
theorem Small.uniform (c : QuotientDual.Paired π ρ C) (hφ : ∀ d a, C d (φ a) = B d a)
    (hρ : WeakOn ρ V) : IsUniformInducing φ := by
  let : Module ℝ A := Module.compHom A (algebraMap ℝ ℂ)
  let : IsScalarTower ℝ ℂ A := IsScalarTower.restrictScalars ℝ ℂ A
  let : LocallyConvexSpace ℝ A :=
    (PolynormableSpace.withSeminorms ℂ A).toLocallyConvexSpace
  have hd := s.metric.dense_matched s.paired s.admissible s.continuous s.inverse s.separates s.one
  obtain ⟨q,hq,h⟩ := s.metric.match_bound s.paired c hφ
    (P := P) (fun p hp ↦ s.weak _ (s.pos p hp)) (fun p hp ↦ hρ _ (s.pos p hp))
    (fun p hp ↦ hρ _ (s.neg p hp)) s.dual
  apply s.model.uniform hρ (fun g ↦ s.paired.equivariant c φ.toLinearMap hφ g) hq
  intro a
  have h' := closure_minimal (s := (matched j v : Set A))
    (t := {x | ‖j x‖ ≤ q (φ x)}) (fun x hx ↦ by
      obtain ⟨d,e⟩ := hx
      exact h d x e) (isClosed_le j.continuous.norm (hq.comp φ.continuous))
  exact h' (hd a)

omit [IsUniformAddGroup D] in
theorem Small.equiv (c : QuotientDual.Paired π ρ C) (hφ : ∀ d a, C d (φ a) = B d a)
    (hρ : WeakOn ρ V) (hU : ∀ u, Continuous fun k ↦ ρ (i k) u)
    (h₁ : ∀ u, ρ (i 1) u = u) :
    ∃ e : A ≃L[ℂ] U, (∀ a, e a = φ a) ∧ ∀ g a, e (σ g a) = ρ g (e a) := by
  let : Module ℝ U := Module.compHom U (algebraMap ℝ ℂ)
  let : IsScalarTower ℝ ℂ U := IsScalarTower.restrictScalars ℝ ℂ U
  let : LocallyConvexSpace ℝ U :=
    (PolynormableSpace.withSeminorms ℂ U).toLocallyConvexSpace
  have hd := dense_of_admissible s.paired c hφ s.admissible s.separates s.continuous hU h₁
  have hc := (s.uniform c hφ hρ).isComplete_range.isClosed
  apply paired_equiv s.paired c hφ
  intro u
  change u ∈ Set.range φ
  rw [← hc.closure_eq]
  exact hd u

end Closure
end BMSZ.Analysis.OpenCell
