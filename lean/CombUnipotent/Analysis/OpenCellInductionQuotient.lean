import CombUnipotent.Analysis.OpenCellInductionComparison

/-!
# The completed open-cell quotient

A dense right image suffices. A continuous right inverse on the left
gives an open quotient. The equivariance statement is on representatives,
so it includes well-definedness of the transported action.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open MeasureTheory
open scoped ComplexConjugate

section
variable {H Z T A D : Type*} [Group H]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
  [AddCommGroup T] [Module ℂ T] [TopologicalSpace T]
  [AddCommGroup A] [Module ℂ A] [TopologicalSpace A]
  [AddCommGroup D] [Module ℂ D] [TopologicalSpace D]
  {P : Pairing Z T} {Q : Pairing A D}
  {L : Z →L[ℂ] A} {R : T →L[ℂ] D}

def Realizes (P : Pairing Z T) (L : Z →L[ℂ] A)
    (π : H →* (Z →L[ℂ] Z)) (τ : H →* (A →L[ℂ] A)) : Prop :=
  P.ker = L.toLinearMap.ker ∧
    ∃ e : (Z ⧸ P.ker) ≃L[ℂ] A, (∀ z, e (P.ker.mkQ z) = L z) ∧
      ∀ k z, e (P.ker.mkQ (π k z)) = τ k (e (P.ker.mkQ z))

theorem realizes_of_dense {π : H →* (Z →L[ℂ] Z)} {τ : H →* (A →L[ℂ] A)}
    (he : ∀ z w, P z w = Q (L z) (R w))
    (hc : Continuous fun z : A × D ↦ Q z.1 z.2)
    (hn : ∀ x, (∀ y, Q x y = 0) → x = 0)
    (hd : DenseRange R) (ho : IsOpenMap L) (hs : Function.Surjective L)
    (hi : ∀ k z, L (π k z) = τ k (L z)) : Realizes P L π τ := by
  have hk : P.ker = L.toLinearMap.ker := by
    ext z
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro h
      apply hn
      intro y
      refine hd.induction_on y (isClosed_eq (hc.comp
        (continuous_const.prodMk continuous_id)) continuous_const) ?_
      intro w
      change Q (L z) (R w) = 0
      rw [← he,h]
      rfl
    · intro h
      change L z = 0 at h
      ext w
      rw [he,h,map_zero]
      rfl
  obtain ⟨e,hm⟩ := quotient_exact hk hs ho
  exact ⟨hk,e,hm,fun k z ↦ by rw [hm,hm,hi]⟩

end

variable {G H X Y Y' E F W U V D : Type*} [Group G] [Group H]
  [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology G] [CompactSpace X]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [PolynormableSpace ℂ U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {σ : G → U →L[ℂ] U}
  {M : Model H Y F W χ ρ} {N : Model H Y' V D χ σ}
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


namespace Comparison

include c d' in
set_option maxHeartbeats 600000 in
/-- Construction, Lemma 7.6, with left and right Schwartz models. -/
theorem quotient {P P' : Type*} [AddCommGroup P] [Module ℂ P] [TopologicalSpace P]
    [AddCommGroup P'] [Module ℂ P'] [TopologicalSpace P']
    {κ : Y → ℝ} {κ' : Y' → ℝ} (a : Schwartz M κ P) (a' : Schwartz N κ' P')
    (ha : ∀ y, (∫ g, κ (M.a g y) ∂μ) = 1)
    (ha' : ∀ y, (∫ g, κ' (N.a g y) ∂μ) = 1)
    [ν.IsOpenPosMeasure] (dense : ∀ x, DenseRange (L.ev x))
    (mult : ∀ z w, ∃ w', ∀ x, L.ev x w' = conj (B (K.ev x z) (L.ev x w)) • L.ev x w)
    (sep : ∀ u, (∀ v, B u v = 0) → u = 0) :
    Realizes I.form d.map M.source M.target := by
  obtain ⟨ho,hs,_⟩ := d.open_surjective a ha
  exact realizes_of_dense (c.completed d d' I) (c.compact.continuous_form ν)
    (c.compact.nondegenerate ν K.detect dense mult sep)
    (d'.open_surjective a' ha').2.1.denseRange ho hs d.equivariant

end Comparison
end BMSZ.Analysis.OpenCell.Induction
