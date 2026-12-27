import CombUnipotent.Analysis.Double
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-!
# The compact pairing and the spherical majorant in Construction §6.2

An element of the ambient group acts in the compact model by a scalar multiplier
and a change of argument. The compact Jacobian and the elementary spherical estimate
are separate inputs. The norm estimate uses only the first multiplier and Haar
integration over the compact group.
-/

noncomputable section
namespace BMSZ.Analysis.Cutoff

open MeasureTheory Filter
open scoped ENNReal

variable {K : Type*} [MeasurableSpace K] {dk : Measure K}

/-- The compact-picture Jacobian for one group element. -/
structure Change (dk : Measure K) where
  move : K → K
  jac : K → ℝ
  meas : Measurable move
  measJac : Measurable jac
  pos : ∀ k, 0 < jac k
  push : Measure.map move (dk.withDensity fun k ↦ ENNReal.ofReal (jac k)) = dk

/-- Null sets pull back to null sets under the compact action. -/
theorem Change.quasi (b : Change dk) : QuasiMeasurePreserving b.move dk dk := by
  let j := fun k ↦ ENNReal.ofReal (b.jac k)
  have hj : Measurable j := b.measJac.ennreal_ofReal
  have hm : QuasiMeasurePreserving b.move (dk.withDensity j) dk :=
    ⟨b.meas.aemeasurable,by
      rw [show Measure.map b.move (dk.withDensity j) = dk from b.push]⟩
  exact hm.mono_left (withDensity_absolutelyContinuous' hj.aemeasurable
    (Eventually.of_forall fun k ↦ (ENNReal.ofReal_pos.mpr (b.pos k)).ne'))

def pairing (dk : Measure K) (u v : K → ℂ) : ℂ := ∫ k, u k * v k ∂dk

def translate (ρ : K → ℂ) (a : K → K) (u : K → ℂ) (k : K) : ℂ := ρ k * u (a k)

/-- The factors of the character and its inverse cancel, leaving the Jacobian. -/
theorem pairing_invariant (b : Change dk) (ρ σ : K → ℂ)
    (hρ : ∀ k, ρ k * σ k = (b.jac k : ℂ)) {u v : K → ℂ}
    (hu : Measurable u) (hv : Measurable v) :
    pairing dk (translate ρ b.move u) (translate σ b.move v) = pairing dk u v := by
  let j := fun k ↦ ENNReal.ofReal (b.jac k)
  have hm : Measurable j := b.measJac.ennreal_ofReal
  have ht : ∀ᵐ k ∂dk, j k < ∞ := Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have he := integral_map_of_stronglyMeasurable (μ := dk.withDensity j) b.meas
    (hu.mul hv).stronglyMeasurable
  rw [show Measure.map b.move (dk.withDensity j) = dk from b.push,
    integral_withDensity_eq_integral_toReal_smul hm ht] at he
  refine Eq.trans ?_ he.symm
  apply integral_congr_ae
  refine Eventually.of_forall fun k ↦ ?_
  simp only [translate,j,ENNReal.toReal_ofReal (b.pos k).le,Complex.real_smul,← hρ,Pi.mul_apply]
  ring

/-- The two positive spherical sections have restriction one to K. -/
def spherical (dk : Measure K) (ρ : K → ℂ) : ℝ := ∫ k, ‖ρ k‖ ∂dk

theorem spherical_pairing (dk : Measure K) (a : K → K) (ρ : K → ℂ) :
    pairing dk (translate (fun k ↦ (‖ρ k‖ : ℂ)) a (fun _ ↦ 1)) (fun _ ↦ 1) =
      (spherical dk ρ : ℂ) := by
  simp [pairing,translate,spherical,integral_complex_ofReal]

theorem spherical_pos [NeZero dk] {ρ : K → ℂ} (hi : Integrable ρ dk)
    (hp : ∀ k, ρ k ≠ 0) : 0 < spherical dk ρ := by
  rw [spherical,integral_pos_iff_support_of_nonneg (fun k ↦ norm_nonneg _) hi.norm]
  have hs : Function.support (fun k ↦ ‖ρ k‖) = Set.univ := by
    ext k
    simp [Function.mem_support,hp k]
  rw [hs]
  exact Measure.measure_univ_pos.mpr (NeZero.ne dk)

/-- Pointwise domination by the positive section gives (6.6) without a loss in the
constant. No regularity of the choice of compact representative is needed here. -/
theorem compact_bound {ρ u v : K → ℂ} (a : K → K) (hi : Integrable ρ dk)
    {p q : ℝ} (hu : ∀ k, ‖u k‖ ≤ p) (hv : ∀ k, ‖v k‖ ≤ q) :
    ‖pairing dk (translate ρ a u) v‖ ≤ spherical dk ρ * p * q := by
  rw [spherical,← integral_mul_const,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hi.norm.mul_const p).mul_const q)
  refine Eventually.of_forall fun k ↦ ?_
  rw [translate,norm_mul,norm_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hu _) (norm_nonneg _)) (hv k)
    (norm_nonneg _) (mul_nonneg (norm_nonneg _) ((norm_nonneg (u k)).trans (hu k)))

section Compact
variable [TopologicalSpace K] [CompactSpace K]

theorem compact_sup_bound {ρ : K → ℂ} (a : K → K) (hi : Integrable ρ dk)
    (u v : C(K,ℂ)) :
    ‖pairing dk (translate ρ a u) v‖ ≤ spherical dk ρ * ‖u‖ * ‖v‖ :=
  compact_bound a hi u.norm_coe_le_norm v.norm_coe_le_norm

variable [OpensMeasurableSpace K] [IsFiniteMeasure dk]

theorem compact_integrable (u v : C(K,ℂ)) : Integrable (fun k ↦ u k * v k) dk :=
  (u.continuous.mul v.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def form (dk : Measure K) [IsFiniteMeasure dk] : C(K,ℂ) →ₗ[ℂ] C(K,ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun u v ↦ pairing dk u v)
    (by
      intro u w v
      simp only [pairing,add_apply,add_mul]
      exact integral_add (compact_integrable u v) (compact_integrable w v))
    (by
      intro c u v
      simp only [pairing,smul_apply,smul_eq_mul,mul_assoc,integral_const_mul])
    (by
      intro u v w
      simp only [pairing,add_apply,mul_add]
      exact integral_add (compact_integrable u v) (compact_integrable u w))
    (by
      intro c u v
      simp only [pairing,smul_apply,smul_eq_mul]
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_left_comm ..))

theorem form_apply (u v : C(K,ℂ)) : form dk u v = pairing dk u v := rfl

open scoped ComplexConjugate in
theorem conj_pairing_ne_zero [Measure.IsOpenPosMeasure dk] {u : C(K,ℂ)} (hu : u ≠ 0) :
    pairing dk u (fun k ↦ conj (u k)) ≠ 0 := by
  obtain ⟨k,hk⟩ : ∃ k, u k ≠ 0 := by
    by_contra! hz
    exact hu (ContinuousMap.ext hz)
  have hi : 0 < ∫ k, ‖u k‖ ^ 2 ∂dk :=
    (u.continuous.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (x := k) (HasCompactSupport.of_compactSpace _) (fun k ↦ sq_nonneg _) (by simp [hk])
  simp only [pairing,Complex.mul_conj',← Complex.ofReal_pow,integral_complex_ofReal]
  exact Complex.ofReal_ne_zero.mpr hi.ne'

open scoped ComplexConjugate in
theorem form_nondegenerate [Measure.IsOpenPosMeasure dk] (u : C(K,ℂ)) :
    (∀ v, form dk u v = 0) ↔ u = 0 := by
  constructor
  · intro h
    by_contra hn
    exact conj_pairing_ne_zero (dk := dk) hn
      (h ⟨fun k ↦ conj (u k),by fun_prop⟩)
  · rintro rfl v
    simp

theorem form_symm (u v : C(K,ℂ)) : form dk u v = form dk v u :=
  integral_congr_ae (Eventually.of_forall fun k ↦ mul_comm (u k) (v k))

theorem form_nondegenerate_right [Measure.IsOpenPosMeasure dk] (v : C(K,ℂ)) :
    (∀ u, form dk u v = 0) ↔ v = 0 := by
  simp only [form_symm (dk := dk) _ v,form_nondegenerate]

end Compact

/-- The exponent of Lemma 6.7 for all six kinds. -/
def exponent (s : Kind) (N χ : ℝ) : ℝ := s.mult - 2 * |χ| - N / 2

/-- Wallach's estimate in radial exponential coordinates is the external spherical
input. Both the boundedness statement and the coefficient estimate follow. -/
theorem lemma_6_7 [TopologicalSpace K] [CompactSpace K] [NeZero dk] {n : ℕ}
    (s : Kind) (N χ : ℝ) {Ξ : Coord n → ℝ} (H : HC s.alpha s.beta (s.nu N) Ξ)
    (ρ : Coord n → K → ℂ) (a : Coord n → K → K)
    (hi : ∀ t, Integrable (ρ t) dk) (hp : ∀ t k, ρ t k ≠ 0)
    (wal : ExpBound (growth s.alpha s.beta (s.nu N) (exponent s N χ))
      (fun t ↦ spherical dk (ρ t))) :
    ∃ Ψ : Coord n → ℝ, IsBounded s.mult (exponent s N χ) Ξ Ψ ∧
      (∀ t, 0 < Ψ t) ∧
      ∀ (t : Coord n) (u v : C(K,ℂ)),
        ‖pairing dk (translate (ρ t) (a t) u) v‖ ≤ Ψ t * ‖u‖ * ‖v‖ := by
  have hs : 0 ≤ s.mult := by cases s <;> norm_num [Kind.mult]
  exact ⟨_,(isBounded_iff hs H).mpr wal,fun t ↦ spherical_pos (hi t) (hp t),
    fun t ↦ compact_sup_bound (a t) (hi t)⟩

end BMSZ.Analysis.Cutoff
