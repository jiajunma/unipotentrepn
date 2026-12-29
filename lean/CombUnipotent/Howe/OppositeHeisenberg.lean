import CombUnipotent.Howe.OppositeChart

/-!
# The same canonical commutation relations in the reversed polarization

Use the inverse of the symplectic adjoint to transport the operator
map. The scalar changes from c to i c on the annihilation coordinates.
-/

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

open Complex (I)
open MvPolynomial
variable (Z : Model s t α β b)

def exchangedOp : (V →ₗ[ℂ] W) →ₗ[ℂ] Module.End ℂ (Pol ι) :=
  Z.oscillator.op.comp Z.exchangeIndex.symm.toLinearMap

theorem exchangedOp_apply (g : W →ₗ[ℂ] V) :
    Z.exchangedOp (Z.exchangeIndex g) = Z.oscillator.op g := by
  rw [exchangedOp,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]

theorem exchanged_scale :
    (I * Z.oscillator.c) * (I * Z.oscillator.c) = I * Q.opposite.d := by
  change _ = I * Q.d
  rw [mul_mul_mul_comm,Complex.I_mul_I,Z.oscillator.scale,Z.chart.dual.d_eq]
  ring

theorem exchanged_lower (x : ι → ℂ) (p : Pol ι) :
    Z.exchangedOp ((I • α) x) p = ∑ j, (I * Z.oscillator.c * x j) • pderiv j p := by
  rw [LinearMap.smul_apply,← Z.exchange_index,map_smul,Z.exchangedOp_apply,
    LinearMap.smul_apply,Z.oscillator.lower,Finset.smul_sum]
  simp only [smul_smul,mul_assoc]

theorem exchanged_upper (y : V →ₗ[ℂ] W) (hy : y ∈ Q.opposite.creation P)
    (z : ι → ℂ) (p : Pol ι) :
    eval z (Z.exchangedOp y p) =
      (2*(I*Z.oscillator.c)*Q.opposite.d) * Q.opposite.homB P ((I • α) z) y * eval z p := by
  obtain ⟨g,rfl⟩ := Z.exchangeIndex.surjective y
  have h := (Z.exchange_creation g).mp hy
  rw [Z.exchangedOp_apply,Z.oscillator.upper g h,LinearMap.smul_apply,← Z.exchange_index,
    map_smul,LinearMap.smul_apply,smul_eq_mul]
  have he : Q.opposite.homB P (Z.exchangeIndex (β z)) (Z.exchangeIndex g) =
      P.homB Q (β z) g := P.swapEquiv_homB Q Z.chart.dual _ _
  rw [he,show Q.opposite.d = -P.d from Z.chart.dual.d_eq]
  linear_combination 2 * Z.oscillator.c * P.d * P.homB Q (β z) g * eval z p * Complex.I_mul_I

def exchangeOscillator : Oscillator Q.opposite P (I • α) where
  c := I * Z.oscillator.c
  scale := Z.exchanged_scale
  op := Z.exchangedOp
  lower := Z.exchanged_lower
  upper := Z.exchanged_upper

end BMSZ.AC.Model
