import CombUnipotent.Howe.OppositeMoves
import CombUnipotent.Howe.OppositeOperators
import CombUnipotent.Howe.OppositeVacuum

/-! # The complete polynomial model in reverse order -/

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

variable (Z : Model s t α β b)

def exchanged :
    let c := Z.exchangeMove
    letI := (pullback (I • β) (I • α)).toAlgebra
    letI := (pullback (I • α) (I • β)).toAlgebra
    Model t (oppositeCover s) (I • β) (I • α) c := by
  have hc := Z.exchange_chart
  have ho := Z.exchange_onto
  have hs := Z.exchanged_source
  have ht := Z.exchanged_target
  let u := Z.exchangeOscillator
  letI := (pullback (I • β) (I • α)).toAlgebra
  letI := (pullback (I • α) (I • β)).toAlgebra
  exact {
    chart := hc
    onto := ho
    src := rfl
    tgt := rfl
    actions := ⟨hs,ht⟩
    oscillator := u }

theorem exchanged_omega (A : P.g) :
    (let R := Z.exchanged;
      letI := (pullback (I • β) (I • α)).toAlgebra;
      letI := (pullback (I • α) (I • β)).toAlgebra;
      R.omega A) = Z.omegaLeft A :=
  Z.exchange_derivative A 0

theorem exchanged_omegaLeft (B : Q.g) :
    (let R := Z.exchanged;
      letI := (pullback (I • β) (I • α)).toAlgebra;
      letI := (pullback (I • α) (I • β)).toAlgebra;
      R.omegaLeft (reverseLie Q B)) = Z.omega B :=
  Z.exchange_derivative 0 B

end BMSZ.AC.Model
