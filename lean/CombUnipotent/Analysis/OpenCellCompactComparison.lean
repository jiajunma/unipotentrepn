import CombUnipotent.Analysis.OpenCellCompactRadial

/-! # From scalar compact pictures to the actual quotient in Construction 7.5 -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Closure Induction

variable {G H X Y Y' E F W U V D : Type*} [Group G] [Group H]
  [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology G] [CompactSpace X]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [PolynormableSpace ℂ U]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {σ : G → U →L[ℂ] U}
  {M : Induction.Model H Y F W χ ρ} {N : Induction.Model H Y' V D χ σ}
  {μ : Measure G} {ν : Measure X} {B : Pairing E U}
  {A : G → Pairing E U} {S : G → Pairing F V}
  {K : Picture M X} {L : Picture N X}

variable [IsUniformAddGroup E] [CompleteSpace E] [T2Space E]
  [IsUniformAddGroup U] [CompleteSpace U] [T2Space U]
  [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W]
  [PolynormableSpace ℂ D] [CompleteSpace D] [T2Space D]
  [IsFiniteMeasure ν] [SigmaFinite μ] [MeasurableMul₂ G] [MeasurableInv G]
  [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
  (c : Comparison K L μ ν B A S) (d : Extension μ M) (d' : Extension μ N)
  {r : Seminorm ℂ (CompletedTensor E F)} {s : Seminorm ℂ (CompletedTensor U V)}
  {C : ℝ} (I : MatrixIntegral μ A S r s C)


variable {K₀ Q : Type*} [Group K₀] [TopologicalSpace K₀] [IsTopologicalGroup K₀]
  [CompactSpace K₀] [MeasurableSpace K₀] [BorelSpace K₀] [SecondCountableTopology K₀]
  {dk : Measure K₀} [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] [dk.IsMulRightInvariant]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {i : K₀ →* H} {j : (fixed M.δ) →L[ℂ] Q} {v : (fixed N.δ) →L⋆[ℂ] Q}
  {P : Set (ℝ → K₀)} {Z : Set (ℝ → H)}
  [PolynormableSpace ℂ F] [FirstCountableTopology F] [T2Space F] [CompleteSpace F]
  [PolynormableSpace ℂ V] [FirstCountableTopology V] [CompleteSpace V]
  [FirstCountableTopology W] [FirstCountableTopology D]

variable {F' V' : Type*}
  [AddCommGroup F'] [Module ℂ F'] [UniformSpace F'] [IsUniformAddGroup F']
  [PolynormableSpace ℂ F'] [FirstCountableTopology F'] [T2Space F'] [CompleteSpace F']
  [AddCommGroup V'] [Module ℂ V'] [TopologicalSpace V']
  [FirstCountableTopology E]
  {S' : G → Pairing F' V'}
  {r' : Seminorm ℂ (CompletedTensor E F')} {s' : Seminorm ℂ (CompletedTensor U V')}
  {C' : ℝ} (J : MatrixIntegral μ A S' r' s' C')
  {τ : H → F' →L[ℂ] F'} {a : F →L[ℂ] F'} {b : V →L[ℂ] V'}

variable {K₁ : Type*} [TopologicalSpace K₁] [CompactSpace K₁] [MeasurableSpace K₁]
  [OpensMeasurableSpace K₁] {dk₁ : Measure K₁} {W₁ : View dk₁ S'}
  {p : Seminorm ℂ E} {q : Seminorm ℂ U} {u : G → ℝ}
include c d d' I J dk in
set_option maxHeartbeats 1500000 in
theorem comparison
    (sl : IsOpenMap d.map ∧ Function.Surjective d.map)
    (sr : IsOpenMap d'.map ∧ Function.Surjective d'.map)
    (ha : ∀ h x, a (M.L h x) = τ h (a x))
    (m : MetricPair i M.target (c.compact.form ν).flip j v)
    (hj : Function.Injective j) (hv : Function.Injective v) (hd : DenseRange v)
    (hD : SmoothTopology (N.target ∘ i) P (normD v))
    (hA : SmoothTopology M.target Z (normA j))
    (hp : ∀ p ∈ P, (i ∘ p) ∈ Z) (hn : ∀ p ∈ P, (fun t ↦ (i (p t))⁻¹) ∈ Z)
    (hσ : Regular i Z M.L) (hπ : ∀ x, Continuous fun k ↦ N.L (i k) x)
    (hm : QuotientDual.IrreducibleMultiplicity i N.target)
    (hs : (Kernels.algebra (K := K₀)).SeparatesPoints)
    (hτ : Regular i Z τ)
    (hb : ∀ k g f y, S' g (τ k f) (b y) = S' g f (b (N.L k⁻¹ y)))
    (D₁ : Data μ W₁ A S a b p q u)
    (hl : TestsOn dk₁ a W₁.left) (hr : TestsOn dk₁ b W₁.dual) :
    ∃ g : (fixed M.δ) ≃L[ℂ] Star J.form,
      (∀ z, g (d.map z) = J.form.ker.mkQ
        (CompletedTensor.map (ContinuousLinearMap.id ℂ E) a z)) ∧
      ∀ k z, g (M.target k (g.symm (J.form.ker.mkQ z))) =
        J.form.ker.mkQ (Closure.right E (τ k) z) := by
  have ha' (h g x y) : S g (M.L h x) y = S g x (N.L h⁻¹ y) := by
    rw [← D₁.agrees,← D₁.agrees,ha,hb]
  exact Closure.theorem_7_5 (dk := dk) c d d' I J sl sr ha' m hj hv hd hD hA hp hn
    hσ hπ hm hs hτ hb (D₁.tests I J hl hr)

end Compact
end BMSZ.Analysis.OpenCell
