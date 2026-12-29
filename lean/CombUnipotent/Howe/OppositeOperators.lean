import CombUnipotent.Howe.OppositeHeisenberg
import CombUnipotent.Howe.QuantizationChange

/-! # Exchange of the two infinitesimal oscillator actions -/

noncomputable section
namespace BMSZ.AC.Model
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {Y U Z' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z'] [Module ℂ Z']

variable (Z : Model s t α β b)

theorem exchange_lie (A : P.g) (B : Q.g) (f : W →ₗ[ℂ] V) :
    Fock.lie B.val A.val (Z.exchangeIndex f) = Z.exchangeIndex (Fock.lie A.val B.val f) := by
  change Fock.lie B.val A.val (P.bilAdjoint Q f) = P.bilAdjoint Q _
  apply P.bilAdjoint_unique
  intro x y
  rw [lie_apply,lie_apply,LinearMap.sub_apply,LinearMap.sub_apply,
    LinearMap.BilinForm.sub_left,map_sub]
  simp only [LinearMap.comp_apply]
  rw [eq_neg_of_add_eq_zero_left (B.prop _ _),eq_neg_of_add_eq_zero_right (A.prop _ _),
    P.bilAdjoint_spec,P.bilAdjoint_spec]
  abel

theorem exchange_derivative (A : P.g) (B : Q.g) :
    Z.exchangeOscillator.derived Z.exchange_dual B.val A.val =
      Z.oscillator.derived Z.chart.dual A.val B.val := by
  exact Quantization.transport_quantize (C := P.howeSpace Q Z.chart.dual)
    (D := Q.opposite.howeSpace P Z.exchange_dual) Z.exchangeIndex
    (P.swapEquiv_homB Q Z.chart.dual) Z.oscillator.op Z.exchangeOscillator.op
    Z.exchangedOp_apply _ _ (Z.exchange_lie A B)

end BMSZ.AC.Model
