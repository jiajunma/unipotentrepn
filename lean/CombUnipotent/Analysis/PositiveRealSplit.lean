import CombUnipotent.Analysis.PositiveRealDensity

/-!
# The oscillator split on the matrix-integral pairing

Before integration the split contributes two identities of matrix
coefficients. The pure integral formula and density in the completed
smooth tensor product follow from these data.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory CompletedTensor

variable {G : Type*} [Group G] [MeasurableSpace G]
  {P Q : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {dg : Measure G} {s : Kind} {n d N : ℕ} {μ : ℝ}
  {K : Subgroup G} {π : Action G P} {τ : Action G Q}
  {D : Data dg s n d N μ} {X Z : Type*}
  {E F U V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {A : G → Pairing E U} {B : G → Pairing F V}
  {J : E →L⋆[ℂ] U} {L : F →L⋆[ℂ] V}
  {p : Seminorm ℂ (CompletedTensor E F)} {q : Seminorm ℂ (CompletedTensor U V)}
  {C : ℝ}

/-- The smooth coefficient realization. The residual oscillator
coefficient is shared by the two factorization laws. -/
structure SmoothSplit (D : Data dg s n d N μ) (K : Subgroup G) (π : Action G P)
    (τ : Action G Q) (X Z : Type*) (A : G → Pairing E U) (B : G → Pairing F V)
    (J : E →L⋆[ℂ] U) (L : F →L⋆[ℂ] V) where
  S : Submodule ℂ Q
  denseS : Dense (S : Set Q)
  finite : ∀ y : S, KFinite K τ y
  input : X → E
  denseInput : DenseRange input
  osc : Z → S → F
  denseOsc : Dense (finiteSums osc : Set F)
  left : X → Z → P
  residual : G → Z → Z → ℂ
  inputProduct : ∀ x x' z z' g, coeff π (left x z) (left x' z') g =
    A g (input x') (J (input x)) * residual g z z'
  oscProduct : ∀ z z' (y y' : S) g, B g (osc z' y') (L (osc z y)) =
    residual g z z' * coeff τ y y' g
  first : ∀ x x' z z', D.First (coeff π (left x z) (left x' z'))
  last : ∀ y y' : S, D.Last (coeff τ y y')

namespace SmoothSplit
variable (R : SmoothSplit D K π τ X Z A B J L) (I : MatrixIntegral dg A B p q C)

theorem pure_formula (x x' : X) (z z' : Z) (y y' : R.S) :
    realize I.form (conjMap J L)
      (pureTensor (R.input x) (R.osc z y)) (pureTensor (R.input x') (R.osc z' y')) =
      ∫ g, coeff π (R.left x z) (R.left x' z') g * coeff τ y y' g ∂dg := by
  rw [realize_apply,conjMap_pure,I.formula]
  simp only [R.inputProduct,R.oscProduct,mul_assoc]

variable [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]

/-- The split used by the positivity theorem is constructed on the actual
completed tensor product with its matrix-integral form. -/
def split : Split D K π τ (X × Z) (realize I.form (conjMap J L)) where
  S := R.S
  denseS := R.denseS
  finite := R.finite
  left x := R.left x.1 x.2
  tensor x y := pureTensor (R.input x.1) (R.osc x.2 y)
  dense := dense_nested R.input R.denseInput R.osc R.denseOsc
  first x x' := R.first x.1 x'.1 x.2 x'.2
  last := R.last
  pure x x' := R.pure_formula I x.1 x'.1 x.2 x'.2

include R in
theorem positive {W : Prop} (chh : CHH88 dg τ W)
    (edge : (((s = .C ∨ s = .M) ∧ d = 0) ∨ (s = .D ∧ d = 2)) → W)
    (hls : HLS11 dg K π τ D.xi W) :
    ∀ z, Nonnegative (realize I.form (conjMap J L) z z) :=
  (R.split I).positive chh edge hls (realize_continuous I.continuous_form _)

end SmoothSplit
end BMSZ.Analysis.Positive
