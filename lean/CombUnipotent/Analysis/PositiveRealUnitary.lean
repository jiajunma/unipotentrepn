import CombUnipotent.Analysis.PositiveRealAction

/-!
# Theorem 6.15 on the quotient defined by (6.8)

The positive and bilinear kernels are identified. The Hermitian form,
its strict positivity, continuity and target invariance all refer to the
quotient by the original left kernel of the matrix integral.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory CompletedTensor

variable {G H : Type*} [Group G] [MeasurableSpace G] [Group H]
  {P Q : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {dg : Measure G} {s : Kind} {n d N : ℕ} {μ : ℝ}
  {K : Subgroup G} {π : Action G P} {τ : Action G Q}
  {D : Data dg s n d N μ} {X Z : Type*}
  {E F U V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
  [IsTopologicalAddGroup U] [IsTopologicalAddGroup V]
  {A : G → Pairing E U} {B : G → Pairing F V}
  {J : E →L⋆[ℂ] U} {L : F →L⋆[ℂ] V}
  {p : Seminorm ℂ (CompletedTensor E F)} {q : Seminorm ℂ (CompletedTensor U V)}
  {C : ℝ} {W : Prop}

namespace SmoothSplit
variable (R : SmoothSplit D K π τ X Z A B J L) (I : MatrixIntegral dg A B p q C)
  (hJ : DenseRange J) (hL : DenseRange L)
  (chh : CHH88 dg τ W)
  (edge : (((s = .C ∨ s = .M) ∧ d = 0) ∨ (s = .D ∧ d = 2)) → W)
  (hls : HLS11 dg K π τ D.xi W)

include R hJ hL chh edge hls

theorem ker_eq : (realize I.form (conjMap J L)).ker = I.form.ker :=
  realize_ker I.continuous_form (conjMap_dense J L hJ hL) (R.positive I chh edge hls)

/-- The diagonal detects exactly the zero class in (6.9). -/
theorem diagonal_zero_iff (x : CompletedTensor E F) :
    (I.form x (conjMap J L x)).re = 0 ↔ I.form.ker.mkQ x = 0 :=
  (null_realize_iff I.continuous_form (conjMap_dense J L hJ hL)
    (R.positive I chh edge hls) x).trans (Submodule.Quotient.mk_eq_zero I.form.ker).symm

/-- The target representation and projection are constructed from the
oscillator action rather than assumed on the quotient. -/
theorem theorem_6_15 (T : Target H B) (he : ∀ h y, L (T.act h y) = T.dual h (L y)) :
    ∃ D₀ : Form (CompletedTensor E F ⧸ I.form.ker),
      UnitaryForm (fun h ↦ T.onQuotient I h) D₀ ∧
      (∀ x y, D₀ (I.form.ker.mkQ x) (I.form.ker.mkQ y) = I.form y (conjMap J L x)) ∧
      (∀ x y a b, D₀ (I.form.ker.mkQ (pureTensor x y)) (I.form.ker.mkQ (pureTensor a b)) =
        ∫ g, A g a (J x) * B g b (L y) ∂dg) ∧
      ∃ c : InnerProductSpace.Core ℂ (CompletedTensor E F ⧸ I.form.ker),
        ∀ x y, c.inner x y = D₀ x y := by
  have hd := conjMap_dense J L hJ hL
  have hp := R.positive I chh edge hls
  refine ⟨onBilinearQuotient I.continuous_form hd hp,
    unitary_on_bilinear I.continuous_form hd hp (fun h ↦ T.onTensor E h)
      (fun h ↦ T.onQuotient I h) (T.realize_invariant I J L he) (T.onQuotient_mk I),
    fun _ _ ↦ rfl,?_,bilinearCore I.continuous_form hd hp,fun _ _ ↦ rfl⟩
  intro x y a b
  rw [onBilinearQuotient_mk,conjMap_pure,I.formula]

end SmoothSplit
end BMSZ.Analysis.Positive
