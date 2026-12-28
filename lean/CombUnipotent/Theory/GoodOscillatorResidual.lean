import CombUnipotent.Theory.GoodOscillatorOverlap

/-! # Removing the unknown scalar phase on the Gaussian line -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

variable {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {C : ClassicalSpace E}
    {D : Adapted C l} (P : Line D)

def residual (t : ℝ) : Model l :=
  (P.move t).op (Vacuum.vector l) - P.scalar t • Vacuum.vector l

def diff (t : ℝ) : Hilbert l := t⁻¹ • wave (residual P t)

theorem residual_zero : residual P 0 = 0 := by
  rw [residual,P.one,P.scalar_zero,one_smul,sub_self]

theorem residual_sq (t : ℝ) : ‖wave (residual P t)‖ ^ 2 = 1 - ‖P.scalar t‖ ^ 2 := by
  let u := Vacuum.vector l
  let v := (P.move t).op u
  have hu : ‖wave u‖ = 1 := wave_unit l
  have hv : ‖wave v‖ = 1 := (wave_isometry _ _ ((P.move t).iso u u)).trans hu
  have hh : ⟪wave v,wave u⟫_ℂ = star (P.scalar t) := by
    rw [Line.scalar,pairing_wave,← starRingEnd_apply,inner_conj_symm]
  change ‖wave (v - P.scalar t • u)‖ ^ 2 = _
  rw [map_sub,map_smul,norm_sub_sq (𝕜 := ℂ),hv,norm_smul,hu,inner_smul_right,hh,
    ← starRingEnd_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  change 1 ^ 2 - 2 * ‖P.scalar t‖ ^ 2 + (‖P.scalar t‖ * 1) ^ 2 = _
  ring

theorem bounded (hd : ∀ t, Diagonal (P.move t)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t in 𝓝[≠] 0, ‖diff P t‖ ≤ M := by
  obtain ⟨M,hm,h⟩ := modulus P hd
  refine ⟨M,hm,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with t ht ht'
  rw [diff,norm_smul,Real.norm_eq_abs,abs_inv,
    inv_mul_le_iff₀ (abs_pos.mpr (show t ≠ 0 from ht'))]
  exact le_of_sq_le_sq ((residual_sq P t).trans_le ht) (by positivity)

theorem derivative_iff (v y : Model l) :
    HasDerivAt (fun t ↦ Heisenberg.pairing (residual P t) v) (Heisenberg.pairing y v) 0 ↔
    Tendsto (fun t ↦ ⟪wave v,diff P t⟫_ℂ) (𝓝[≠] 0) (𝓝 ⟪wave v,wave y⟫_ℂ) := by
  have h (r : ℝ) (u : Hilbert l) : ⟪wave v,r • u⟫_ℂ = r • ⟪wave v,u⟫_ℂ := by
    rw [← IsScalarTower.algebraMap_smul ℂ r u,inner_smul_right,← smul_eq_mul,
      IsScalarTower.algebraMap_smul]
  simp only [hasDerivAt_iff_tendsto_slope_zero,pairing_wave,zero_add,residual_zero,diff,
    h,map_zero,inner_zero_right,sub_zero]

end BMSZ.Theory.GoodOscillator
