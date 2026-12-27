import CombUnipotent.Analysis.HeisenbergHilbert
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Recovering the pointwise modulus from the Schrödinger representation

A linear symmetry preserving all Heisenberg matrix coefficients preserves
pointwise norms on the Schwartz space. We use uniqueness of characteristic
functions of finite measures, with no abstract irreducibility hypothesis.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open MeasureTheory Real
open scoped ENNReal

variable {l : ℕ}

def density (u : Model l) (x : Coord l) := ENNReal.ofReal (‖u x‖^2)

theorem density_continuous (u : Model l) : Continuous (density u) :=
  ENNReal.continuous_ofReal.comp (u.continuous.norm.pow 2)

theorem density_int (u : Model l) : (∫⁻ x, density u x) < ∞ :=
  by
    have h : MemLp (fun x ↦ u x) (↑(2:ℕ)) (volume : Measure (Coord l)) :=
      u.memLp _ (by norm_num) volume
    have hi : Integrable (fun x ↦ ‖u x‖ ^ 2) :=
      MemLp.integrable_norm_pow (p := 2) h (by norm_num)
    exact hi.lintegral_lt_top

def intensity (u : Model l) := volume.withDensity (density u)

instance (u : Model l) : IsFiniteMeasure (intensity u) := by
  constructor
  rw [intensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact density_int u

/-- Every continuous real linear functional is a momentum coordinate. -/
theorem frequency (L : StrongDual ℝ (Coord l)) :
    ∃ p : Coord l, ∀ x, phase (Point.mk 0 p 0) x = L x := by
  let e (i : Fin l) : Coord l := Pi.single i (1:ℝ)
  refine ⟨fun i ↦ (√2)⁻¹ * L (e i), fun x ↦ ?_⟩
  simp only [phase,dot_zero,add_zero,zero_add]
  simp only [dot,Finset.mul_sum]
  rw [← ContinuousLinearMap.sum_comp_single ℝ (fun _ : Fin l ↦ ℝ) L x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have he : (Pi.single i (x i) : Coord l) = x i • e i := by
    ext j
    by_cases hj : j = i <;> simp [e,hj]
  change √2 * ((√2)⁻¹ * L (e i) * x i) = L (Pi.single i (x i))
  rw [he,map_smul,smul_eq_mul,← mul_assoc,← mul_assoc,mul_inv_cancel₀ (by positivity)]
  ring

theorem intensity_char (u : Model l) (L : StrongDual ℝ (Coord l)) (p : Coord l)
    (hp : ∀ x, phase (Point.mk 0 p 0) x = L x) :
    charFunDual (intensity u) L = pairing (rho (Point.mk 0 p 0) u) u := by
  rw [charFunDual_apply,intensity,integral_withDensity_eq_integral_toReal_smul
    (density_continuous u).measurable (ae_of_all _ (fun _ ↦ ENNReal.ofReal_lt_top)),pairing]
  apply integral_congr_ae
  filter_upwards with x
  rw [density,ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul,rho_apply,hp,
    smul_zero,add_zero,mul_assoc,← starRingEnd_apply,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,mul_comm]
  rfl

theorem modulus {u v : Model l}
    (h : ∀ a : Point l, pairing (rho a u) u = pairing (rho a v) v) (x : Coord l) :
    ‖u x‖ = ‖v x‖ := by
  have he : intensity u = intensity v := by
    apply Measure.ext_of_charFunDual
    funext L
    obtain ⟨p,hp⟩ := frequency L
    rw [intensity_char u L p hp,intensity_char v L p hp,h]
  have ha := (withDensity_eq_iff (density_continuous u).measurable.aemeasurable
    (density_continuous v).measurable.aemeasurable (density_int u).ne).mp he
  have hc := congrFun (Measure.eq_of_ae_eq ha (density_continuous u) (density_continuous v)) x
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp hc)

end BMSZ.Analysis.Heisenberg
