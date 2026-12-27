import CombUnipotent.Analysis.WeakSmoothXi
import CombUnipotent.Analysis.PositiveRealSplit

/-!
# The smooth coefficient realization without K-finiteness

For the tensor identities and density statements one can use the earlier
algebraic split for the trivial subgroup. Positivity uses the actual
compact subgroup throughout the spherical estimates.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory CompletedTensor

variable {G : Type*} [Group G] [MeasurableSpace G]
  {P Q : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {dg : Measure G} {s : Kind} {n d N : ℕ} {μ : ℝ}
  {π : Action G P} {τ : Action G Q}
  {D : Data dg s n d N μ} {X Z : Type*}
  {E F U V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {A : G → Pairing E U} {B : G → Pairing F V}
  {J : E →L⋆[ℂ] U} {L : F →L⋆[ℂ] V}
  {p : Seminorm ℂ (CompletedTensor E F)} {q : Seminorm ℂ (CompletedTensor U V)}
  {C : ℝ}


/-- Source vectors, oscillator factorization and their quantitative
bounds, independent of the choice of a compact subgroup. -/
structure SmoothFamily (D : Data dg s n d N μ) (π : Action G P)
    (τ : Action G Q) (X Z : Type*) (A : G → Pairing E U) (B : G → Pairing F V)
    (J : E →L⋆[ℂ] U) (L : F →L⋆[ℂ] V) where
  S : Submodule ℂ Q
  denseS : Dense (S : Set Q)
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


def SmoothSplit.forgetFinite {K : Subgroup G} (R : SmoothSplit D K π τ X Z A B J L) :
    SmoothFamily D π τ X Z A B J L where
  S := R.S
  denseS := R.denseS
  input := R.input
  denseInput := R.denseInput
  osc := R.osc
  denseOsc := R.denseOsc
  left := R.left
  residual := R.residual
  inputProduct := R.inputProduct
  oscProduct := R.oscProduct
  first := R.first
  last := R.last

namespace SmoothFamily

variable (R : SmoothFamily D π τ X Z A B J L)

/-- Only the subgroup-independent expansion and density lemmas of the
earlier structure will be used through this conversion. -/
def algebraic : SmoothSplit D ⊥ π τ X Z A B J L where
  S := R.S
  denseS := R.denseS
  finite _ := Module.Finite.span_of_finite ℂ (Set.finite_range _)
  input := R.input
  denseInput := R.denseInput
  osc := R.osc
  denseOsc := R.denseOsc
  left := R.left
  residual := R.residual
  inputProduct := R.inputProduct
  oscProduct := R.oscProduct
  first := R.first
  last := R.last

theorem forget_algebraic : R.algebraic.forgetFinite = R := rfl

variable [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
  [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [BorelSpace G] [dg.IsHaarMeasure]
  [dg.IsInvInvariant] [CompleteSpace P] {K : Subgroup G}
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {dk : Measure K} [IsProbabilityMeasure dk] [dk.IsOpenPosMeasure]

include R in
theorem positive (I : MatrixIntegral dg A B p q C)
    (Y : XiFormula dk (fun g ↦ D.Ξ (D.T.coord g)))
    (hπ : ∀ z, Continuous fun g ↦ π g z)
    (hτ : ∀ z, Continuous fun g ↦ τ g z) (hw : WeakRegular dg τ) :
    ∀ z, Nonnegative (realize I.form (conjMap J L) z z) := by
  let S := R.algebraic.split I
  apply extend (realize_continuous I.continuous_form _) S.dense
  rintro _ ⟨r,x,y,rfl⟩
  rw [S.expand]
  exact (D.hls Y hπ hτ hw (fun i ↦ S.left (x i)) (fun i ↦ y i)
    (fun i j ↦ S.first _ _) (fun i j ↦ S.last _ _)).2

end SmoothFamily
end BMSZ.Analysis.Positive
