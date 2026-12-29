import CombUnipotent.Analysis.NativeRallisCharts

/-!
# Showing the diagonal character separately in an induced model

Moving the scalar out of the twisting representation preserves the evaluation
maps, the compact picture, the matrix tests and both group actions, literally
on the same spaces. This lets the integral use the original matrix coefficient
while the induced representation uses the twisted action.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Induction
open Symplectic MeasureTheory Analysis.OpenCell.Kernel

namespace TwistedModel
variable {G H E F W : Type*} [Group G] [TopologicalSpace G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : UnitaryCharacter G} {π : G →* (E →L[ℂ] E)}
  (M : Induction.Model H H F W 1 (χ.twist π))

def model : Induction.Model H H F W χ.val π where
  a := M.a
  b := M.b
  commute := M.commute
  δ := M.δ
  R := M.R
  L := M.L
  fib := {
    ev := M.fib.ev
    separate := M.fib.separate
    action := fun g y w ↦ by
      rw [M.fib.action,MonoidHom.one_apply,one_smul]
      rfl }
  value := M.value
  rightW := M.rightW
  rightF := M.rightF
  elementary := M.elementary
  pure := M.pure

variable {M} {X X₀ : Type*} [TopologicalSpace X] [TopologicalSpace X₀] {Z : Type}

def picture (K : Picture M X) : Picture (model M) X :=
  ⟨K.base,K.eval,K.detect⟩

def test (J : MatrixTest M X₀ Z) : MatrixTest (model M) X₀ Z :=
  ⟨J.base,J.ev,J.p,J.hp,J.L,J.R,⟨J.matched.pure,J.matched.commute⟩,J.z⟩

variable {U D Z₀ : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Z₀] [InnerProductSpace ℝ Z₀]
  {S : Type*} [Group S] {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {ι : G →* H} {η : S →* H} [Group X] {κ : X →* H} {I₀ : Type*}
  [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace S]
  [IsTopologicalGroup S] [MeasurableSpace S] {ds : Measure S} {θ : S → ℂ}
  {Y₀ I : Type*} [TopologicalSpace Y₀] {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {J₀ : Type*} {q : J₀ → T → H}
  {L : Type*} [AddCommGroup L] [Module ℂ L] [UniformSpace L]
  {Q : Gram.Parabolic ι η κ} {Y : Gram.Witt Q A B Z₀}
  {K : Picture M X} {pr : H → Y₀} {P : Bundle pr I V}

def geometry (R : GeometricSections K Y ds θ q P L I₀ X₀ Z) :
    GeometricSections (picture K) Y ds θ q P L I₀ X₀ Z where
  source := R.source
  cosets := R.cosets
  charts := R.charts
  left := R.left
  right := R.right
  base := R.base
  tests i := test (R.tests i)
  support := R.support
  topology := R.topology
  smooth := R.smooth
  equivariance := R.equivariance

end TwistedModel
end BMSZ.Theory.GoodIntegral.Directional
