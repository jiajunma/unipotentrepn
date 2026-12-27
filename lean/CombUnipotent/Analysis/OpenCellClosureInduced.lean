import CombUnipotent.Analysis.OpenCellClosureIntegral

/-! # The small-model criterion from the actual two induction averages -/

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
  [PolynormableSpace ℂ V] [FirstCountableTopology V] [T2Space V] [CompleteSpace V]
  [FirstCountableTopology W] [FirstCountableTopology D]

include c I in
omit [FirstCountableTopology W] [T2Space V] in
set_option maxHeartbeats 1000000 in
theorem induced
    (sl : Function.Surjective d.map) (sr : Function.Surjective d'.map)
    (ha : ∀ h g x y, S g (M.L h x) y = S g x (N.L h⁻¹ y))
    (m : MetricPair i M.target (c.compact.form ν).flip j v)
    (hj : Function.Injective j) (hv : Function.Injective v) (hd : DenseRange v)
    (hD : SmoothTopology (N.target ∘ i) P (normD v))
    (hA : SmoothTopology M.target Z (normA j))
    (hp : ∀ p ∈ P, (i ∘ p) ∈ Z) (hn : ∀ p ∈ P, (fun t ↦ (i (p t))⁻¹) ∈ Z)
    (hσ : Regular i Z M.L) (hπ : ∀ x, Continuous fun k ↦ N.L (i k) x)
    (hm : QuotientDual.IrreducibleMultiplicity i N.target)
    (hs : (Kernels.algebra (K := K₀)).SeparatesPoints) :
    Small dk i N.target M.target (c.compact.form ν).flip P Z j v := by
  have : IsUniformAddGroup (fixed N.δ) := .comap (fixed N.δ).toAddSubgroup.subtype
  have : FirstCountableTopology (fixed N.δ) :=
    TopologicalSpace.firstCountableTopology_induced _ D Subtype.val
  have : CompleteSpace (fixed N.δ) :=
    (fixed_closed (δ := N.δ)).isComplete.completeSpace_coe
  have hr (x) : Continuous fun k ↦ N.target (i k) x := by
    obtain ⟨z,rfl⟩ := sr x
    simp only [← d'.equivariant]
    exact d'.map.continuous.comp (right_continuous (S := fun k ↦ N.L (i k)) hπ z)
  have hl : Regular i Z M.target :=
    hσ.quotient (X := E) (f := d.map) sl d.equivariant
  apply Small.of_regular _ m hD hA hp hn hl hr hm hs
  refine ⟨(c.compact.continuous_form ν).comp continuous_swap,fun x hx ↦ ?_,
    fun y hy ↦ ?_,fun h x y ↦ ?_⟩
  · apply hv
    rw [map_zero]
    apply ext_inner_right ℂ
    intro z
    refine m.dense.induction_on z (p := fun z ↦ ⟪v x,z⟫_ℂ = ⟪(0:Q),z⟫_ℂ)
      (isClosed_eq (continuous_const.inner continuous_id)
        (continuous_const.inner continuous_id)) ?_
    intro a
    rw [← m.value,hx,inner_zero_left]
  · apply hj
    rw [map_zero]
    apply ext_inner_left ℂ
    intro z
    refine hd.induction_on z (p := fun z ↦ ⟪z,j y⟫_ℂ = ⟪z,(0:Q)⟫_ℂ)
      (isClosed_eq (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const)) ?_
    intro a
    rw [← m.value,hy,inner_zero_right]
  · obtain ⟨a,rfl⟩ := sr x
    obtain ⟨b,rfl⟩ := sl y
    change c.compact.form ν (M.target h (d.map b)) (d'.map a) =
      c.compact.form ν (d.map b) (N.target h⁻¹ (d'.map a))
    rw [← d.equivariant,← d'.equivariant,← c.completed d d' I,← c.completed d d' I]
    exact integral_dual I I (i := M.L h) (r := N.L h⁻¹) (ha h) b a

end Closure
end BMSZ.Analysis.OpenCell
