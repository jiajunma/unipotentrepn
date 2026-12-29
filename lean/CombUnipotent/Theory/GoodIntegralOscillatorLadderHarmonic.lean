import CombUnipotent.Theory.GoodIntegralOscillatorOrbitalTests
import CombUnipotent.Theory.GoodIntegralOscillatorLadderDense

/-! # Second-order contractions and the harmonicity of lowerings -/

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


namespace Ladder
open Real Finset Module
open Complex (I)
open Moment.Fock
open scoped SchwartzMap
variable {n : ℕ}

variable (B : Frame n) (t : Fin n → ℝ)

def quadratic (A : Coord n → Model n →L[ℂ] Model n) : Module.End ℂ (Model n) :=
  ∑ i, (t i : ℂ) • ((A (B.v i)).toLinearMap.comp (A (B.v i)).toLinearMap)

theorem quadratic_apply (A : Coord n → Model n →L[ℂ] Model n) (u : Model n) :
    quadratic B t A u = ∑ i, (t i : ℂ) • A (B.v i) (A (B.v i) u) := by
  simp only [quadratic,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe]

def Harmonic (u : Model n) := quadratic B t down u = 0

theorem harmonic_down {u : Model n} (hu : Harmonic B t u) (v : Coord n) :
    Harmonic B t (down v u) := by
  unfold Harmonic at *
  apply Eq.trans _ (show down v (quadratic B t down u) = 0 by rw [hu,map_zero])
  rw [quadratic_apply,quadratic_apply,map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul,down_comm v,down_comm v]

theorem quadratic_up {r : ℕ} {u : Model n} (hu : u ∈ grade n r) :
    quadratic B t up u ∈ grade n (r+1+1) := by
  rw [quadratic_apply]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (up_mem (up_mem hu _) _)

theorem quadratic_down {r : ℕ} {u : Model n} (hu : u ∈ grade n (r+1+1)) :
    quadratic B t down u ∈ grade n r := by
  rw [quadratic_apply]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (down_mem (down_mem hu _) _)

theorem quadratic_adjoint (u w : Model n) :
    Heisenberg.pairing (quadratic B t up u) w = Heisenberg.pairing u (quadratic B t down w) := by
  simp only [quadratic_apply,pairing_wave,map_sum,map_smul,inner_sum,sum_inner,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  simp only [← pairing_wave,adjoint]

theorem harmonic_test {r : ℕ} {u : Model n} (hu : u ∈ grade n r)
    (ht : ∀ m, m+1+1 = r → ∀ w ∈ grade n m,
      Heisenberg.pairing (quadratic B t up w) u = 0) :
    Harmonic B t u := by
  match r with
  | 0 => simp [Harmonic,quadratic_apply,down_zero hu]
  | 1 => simp [Harmonic,quadratic_apply,fun v ↦ down_zero (down_mem hu v)]
  | m+1+1 =>
    exact separates ((quadratic_adjoint B t _ u).symm.trans
      (ht m rfl _ (quadratic_down B t hu)))

end Ladder
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
