import CombUnipotent.Theory.GoodIntegralOscillatorActual
import CombUnipotent.Theory.GoodIntegralOscillatorSchur

/-! # The Siegel integral as an invariant Hermitian form before taking coinvariants -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

variable {S R : ClassicalGroup} {n : ℕ} {Ω : Oscillator (R.G × S.G) n}

open RootDensity ActualMargins

variable {A U : ClassicalGroup} {l m k κ : ℕ}
  (d : ClassicalGroup.Diagram S A U R l m n) (ha : Two.Appears S.sig A.sig U.sig k κ)
  (ph : d.Phases)

open Heisenberg.TensorIdentification
attribute [local instance] dk_inv inv

namespace Average

def form : Positive.Form (Model n) :=
  Positive.realize (SiegelVacuum.average d ha) conjugation

theorem formula (x y : Model n) : form d ha x y = SiegelVacuum.average d ha y (bar x) := rfl

theorem integral (x y : Model n) :
    form d ha x y = ∫ g, Heisenberg.pairing ((d.ambient.atPoint (1,g)).op y) x ∂S.dg := by
  rw [formula,SiegelVacuum.formula]
  simp only [Oscillator.coeff,Implementer.coeff_apply,bar_bar]

theorem cont : Continuous fun z : Model n × Model n ↦ form d ha z.1 z.2 :=
  Positive.realize_continuous (SiegelVacuum.continuous_average d ha) conjugation

theorem symm (x y : Model n) : conj (form d ha y x) = form d ha x y := by
  rw [integral,integral,← integral_conj,← integral_inv_eq_self
    (fun g ↦ Heisenberg.pairing ((d.ambient.atPoint (1,g)).op y) x) S.dg]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun g ↦ ?_
  change conj (Heisenberg.pairing ((d.ambient.atPoint (1,g)).op x) y) =
    Heisenberg.pairing ((d.ambient.atPoint (1,g⁻¹)).op y) x
  rw [← (d.ambient.atPoint (1,g)).iso ((d.ambient.atPoint (1,g⁻¹)).op y) x,
    ← d.ambient.mul,Prod.mk_mul_mk,one_mul,mul_inv_cancel,
    show ((1:R.G),(1:S.G)) = 1 from rfl,d.ambient.one,pairing_wave,pairing_wave,inner_conj_symm]

theorem invariant (g : R.G) (x y : Model n) :
    form d ha ((Symplectic.target d.ambient).act g x) ((Symplectic.target d.ambient).act g y) =
      form d ha x y := by
  rw [integral,integral]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t ↦ ?_
  change Heisenberg.pairing (Symplectic.source d.ambient t
    ((Symplectic.target d.ambient).act g y)) ((Symplectic.target d.ambient).act g x) = _
  rw [← commutes d.ambient]
  exact (d.ambient.atPoint (g,1)).iso _ _

theorem from_right :
    relations (Symplectic.source d.ambient) ≤ (form d ha).flip.ker := by
  intro x hx
  refine LinearMap.mem_ker.mpr (LinearMap.ext fun y ↦ ?_)
  exact LinearMap.congr_fun (LinearMap.mem_ker.mp (SiegelVacuum.relations_le d ha hx)) (bar y)

theorem from_left :
    relations (Symplectic.source d.ambient) ≤ (form d ha).ker := by
  intro x hx
  refine LinearMap.mem_ker.mpr (LinearMap.ext fun y ↦ ?_)
  have he : form d ha y x = 0 := LinearMap.congr_fun
    (LinearMap.mem_ker.mp (from_right d ha hx)) y
  rw [← symm,he,map_zero,LinearMap.zero_apply]

end Average
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
