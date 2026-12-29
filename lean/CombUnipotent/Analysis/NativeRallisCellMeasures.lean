import CombUnipotent.Analysis.NativeRallisCellQuotient

/-! # Open and full integrals with common scalar bounds -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical
namespace Compact
open UniformSpace Cutoff StarExact Induction Induction.Packing Kernel

variable {G H E F W U V D : Type*} [Group G] [Group H]
  [MeasurableSpace G] [MeasurableMul₂ G]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [PolynormableSpace ℂ U]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {σ : G → U →L[ℂ] U}
  {M : Induction.Model H H F W χ ρ} {N : Induction.Model H H V D χ σ}
  {μ : Measure G} [SigmaFinite μ] [μ.IsMulLeftInvariant]
  {A : G → Pairing E U}
  [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W]
  [PolynormableSpace ℂ D] [CompleteSpace D] [T2Space D]

variable {F' V' : Type*}
  [AddCommGroup F'] [Module ℂ F'] [UniformSpace F']
  [AddCommGroup V'] [Module ℂ V'] [TopologicalSpace V']
  {S' : G → Pairing F' V'}
  {a : F →L[ℂ] F'} {b : V →L[ℂ] V'}
  {K₁ : Type*} [TopologicalSpace K₁] [CompactSpace K₁] [MeasurableSpace K₁]
  [OpensMeasurableSpace K₁] {dk₁ : Measure K₁} {W₁ : View dk₁ S'}

/-- Intermediate data in (7.14)–(7.17). The cutoff tests refer only to
compact scalar values. The identity is the unfolded compact integral. -/
structure OrbitForms (μ : Measure G) [SigmaFinite μ] [μ.IsMulLeftInvariant]
    (A : G → Pairing E U) (W₁ : View dk₁ S') (a : F →L[ℂ] F') (b : V →L[ℂ] V')
    (M : Induction.Model H H F W χ ρ) (N : Induction.Model H H V D χ σ) where
  p : Seminorm ℂ E
  q : Seminorm ℂ U
  major : G → ℝ
  data : Data μ W₁ A (pull a b S') a b p q major
  left : TestsOn dk₁ a W₁.left
  right : TestsOn dk₁ b W₁.dual
  ξ : Induction.Extension μ M
  ξ' : Induction.Extension μ N
  onto : IsOpenMap ξ.map ∧ Function.Surjective ξ.map
  dualOnto : IsOpenMap ξ'.map ∧ Function.Surjective ξ'.map
  Q : Pairing (fixed M.δ) (fixed N.δ)
  pairing : QuotientDual.Paired M.target N.target Q
  unfolded : ∀ {r s c} (I : MatrixIntegral μ A (pull a b S') r s c) z w,
    I.form z w = Q (ξ.map z) (ξ'.map w)

namespace OrbitForms
variable (P : OrbitForms μ A W₁ a b M N)

omit [OpensMeasurableSpace K₁] in
theorem lemma_7_6 {r s c} (I : MatrixIntegral μ A (pull a b S') r s c) :
    ∃ e : StarExact.Star I.form ≃L[ℂ] fixed M.δ,
      (∀ z, e (I.form.ker.mkQ z) = P.ξ.map z) ∧
      ∀ k z, e (I.form.ker.mkQ (M.source k z)) = M.target k (e (I.form.ker.mkQ z)) := by
  obtain ⟨e,he⟩ := orbit_quotient I.form P.Q P.ξ.map P.ξ'.map P.onto.1
    P.onto.2 P.dualOnto.2 P.pairing.left (P.unfolded I)
  exact ⟨e,he,fun k z ↦ by rw [he,he,P.ξ.equivariant]⟩

include P in
theorem lemma_7_7 {r s c} (J : MatrixIntegral μ A S' r s c) (z)
    (hz : ∀ w, J.form z (CompletedTensor.map (ContinuousLinearMap.id ℂ U) b w) = 0) :
    ∀ w, J.form z w = 0 := by
  obtain ⟨_,_,_,⟨I⟩⟩ := P.data.integrals.2
  exact (P.data.tests I J P.left P.right).left z hz

include P in
theorem lemma_7_7_dual {r s c} (J : MatrixIntegral μ A S' r s c) (w)
    (hw : ∀ z, J.form (CompletedTensor.map (ContinuousLinearMap.id ℂ E) a z) w = 0) :
    ∀ z, J.form z w = 0 := by
  obtain ⟨_,_,_,⟨I⟩⟩ := P.data.integrals.2
  exact (P.data.tests I J P.left P.right).right w hw

end OrbitForms
end Compact
end BMSZ.Analysis.OpenCell
