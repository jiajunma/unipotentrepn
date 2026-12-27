import CombUnipotent.Analysis.OpenCellClosureInduced

/-! # The comparison in Theorem 7.5 from two actual matrix integrals -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Closure
open scoped InnerProductSpace
open StarExact Induction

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

include c d d' I J dk in
set_option maxHeartbeats 1400000 in
/-- Here `sl,sr` can come from `matrix_average` on the two open cells and
`t` from `StarExact.from_cutoffs`. Invariance is only tested before integration.
No assumption on the quotient or on arbitrary completed tensor orbits occurs. -/
theorem theorem_7_5
    (sl : IsOpenMap d.map ∧ Function.Surjective d.map)
    (sr : IsOpenMap d'.map ∧ Function.Surjective d'.map)
    (ha : ∀ h g x y, S g (M.L h x) y = S g x (N.L h⁻¹ y))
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
    (t : Tests I.form J.form
      (CompletedTensor.map (ContinuousLinearMap.id ℂ E) a).toLinearMap
      (CompletedTensor.map (ContinuousLinearMap.id ℂ U) b).toLinearMap) :
    ∃ g : (fixed M.δ) ≃L[ℂ] Star J.form,
      (∀ z, g (d.map z) = J.form.ker.mkQ
        (CompletedTensor.map (ContinuousLinearMap.id ℂ E) a z)) ∧
      ∀ k z, g (M.target k (g.symm (J.form.ker.mkQ z))) =
        J.form.ker.mkQ (right E (τ k) z) := by
  have : FirstCountableTopology (fixed M.δ) :=
    TopologicalSpace.firstCountableTopology_induced _ W Subtype.val
  have : CompleteSpace (fixed M.δ) := fixed_closed.isComplete.completeSpace_coe
  have : IsUniformAddGroup (fixed M.δ) := .comap (fixed M.δ).toAddSubgroup.subtype
  have h := induced (dk := dk) c d d' I sl.2 sr.2 ha m hj hv hd hD hA hp hn hσ hπ hm hs
  have h' : Invariant J.form (CompletedTensor.map (ContinuousLinearMap.id ℂ U) b)
      (right E ∘ τ) N.source := invariant_of_formula J (τ := N.L) hb
  obtain ⟨g,hg,he⟩ := h.of_tensor (L := d.map) (R := d'.map) h' t J.continuous_form hτ
    (c.completed d d' I) sl.1 sl.2 sr.1 sr.2 d'.equivariant
  refine ⟨g,hg,fun k z ↦ ?_⟩
  rw [he,g.apply_symm_apply,h'.action_mk]
  rfl

end Closure
end BMSZ.Analysis.OpenCell
