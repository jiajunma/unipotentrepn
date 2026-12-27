import CombUnipotent.Analysis.IntegralFockPath

/-! # Scalar tests for the differentiability of the vacuum -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
open Module Finset Symplectic Heisenberg Real
open scoped Classical InnerProductSpace
open Complex (I)

variable {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {C : ClassicalSpace E}

open Filter Topology
variable [FiniteDimensional ℂ E] {D : Adapted C l}

namespace Line
variable (P : Line D)

/-- Two scalar conditions on a single vacuum coefficient. -/
structure Normalized (P : Line D) : Prop where
  first : HasDerivAt (fun t ↦ Heisenberg.pairing ((P.move t).op (Vacuum.vector l))
    (Vacuum.vector l)) (Heisenberg.pairing (quad D P.Z (Vacuum.vector l)) (Vacuum.vector l)) 0
  bound : ∃ M : ℝ, ∀ᶠ t : ℝ in 𝓝[≠] 0,
    2*(1-(Heisenberg.pairing ((P.move t).op (Vacuum.vector l)) (Vacuum.vector l)).re) ≤
      (t * M)^2

def slopeWave (t : ℝ) : Hilbert l :=
  t⁻¹ • (wave ((P.move t).op (Vacuum.vector l)) - wave (Vacuum.vector l))

theorem slope_bounded {P : Line D} (h : P.Normalized) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t in 𝓝[≠] 0, ‖P.slopeWave t‖ ≤ M := by
  obtain ⟨M,hM⟩ := h.bound
  refine ⟨|M|,abs_nonneg _,?_⟩
  filter_upwards [hM,self_mem_nhdsWithin] with t ht ht'
  have hn : t ≠ 0 := ht'
  let u := Vacuum.vector l
  let v := (P.move t).op u
  have hu : ‖wave u‖ = 1 := wave_unit l
  have hv : ‖wave v‖ = 1 := (wave_isometry _ _ ((P.move t).iso u u)).trans hu
  have hh : ‖wave u - wave v‖ ≤ |t*M| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs,norm_sub_sq (𝕜 := ℂ),hu,hv]
    rw [pairing_wave] at ht
    change 1^2 - 2*(⟪wave u,wave v⟫_ℂ).re + 1^2 ≤ _
    change 2*(1-(⟪wave u,wave v⟫_ℂ).re) ≤ _ at ht
    linarith
  change ‖t⁻¹ • (wave v - wave u)‖ ≤ |M|
  rw [norm_smul,norm_sub_rev,Real.norm_eq_abs,abs_inv]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ |t|⁻¹)).trans
    (by rw [abs_mul,inv_mul_cancel_left₀ (abs_ne_zero.mpr hn)])

theorem slope_iff (v : Model l) :
    HasDerivAt (fun t ↦ Heisenberg.pairing ((P.move t).op (Vacuum.vector l)) v)
      (Heisenberg.pairing (quad D P.Z (Vacuum.vector l)) v) 0 ↔
      Tendsto (fun t ↦ ⟪wave v,P.slopeWave t⟫_ℂ) (𝓝[≠] 0)
        (𝓝 ⟪wave v,wave (quad D P.Z (Vacuum.vector l))⟫_ℂ) := by
  have h (r : ℝ) (u : Hilbert l) : ⟪wave v,r • u⟫_ℂ = r • ⟪wave v,u⟫_ℂ := by
    rw [← IsScalarTower.algebraMap_smul ℂ r u,inner_smul_right,← smul_eq_mul,IsScalarTower.algebraMap_smul]
  simp only [hasDerivAt_iff_tendsto_slope_zero,pairing_wave,zero_add,P.one,slopeWave,
    h,inner_sub_right]

theorem weak_closure {f : ℝ → Hilbert l} {u : Hilbert l} {M : ℝ} (hm : 0 ≤ M)
    (hb : ∀ᶠ t in 𝓝[≠] 0, ‖f t‖ ≤ M) {S : Set (Model l)} (hd : Dense S)
    (h : ∀ v ∈ S, Tendsto (fun t ↦ ⟪wave v,f t⟫_ℂ) (𝓝[≠] 0) (𝓝 ⟪wave v,u⟫_ℂ))
    (v : Model l) :
    Tendsto (fun t ↦ ⟪wave v,f t⟫_ℂ) (𝓝[≠] 0) (𝓝 ⟪wave v,u⟫_ℂ) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let c := M + ‖u‖ + 1
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨w,hw,hw'⟩ := hd.exists_mem_open
    (isOpen_lt (continuous_const.sub wave_cont).norm continuous_const)
    (show {z : Model l | ‖wave v - wave z‖ < (ε/2)/c}.Nonempty from
      ⟨v,by simp; positivity⟩)
  have ht : ‖wave v - wave w‖ * c < ε/2 := (lt_div_iff₀ hc).mp hw'
  filter_upwards [hb,Metric.tendsto_nhds.mp (h _ hw) (ε/2) (by positivity)] with t h₁ h₂
  rw [dist_eq_norm,← inner_sub_right] at h₂ ⊢
  have he : ‖⟪wave v-wave w,f t-u⟫_ℂ‖ < ε/2 :=
    (norm_inner_le_norm _ _).trans_lt ((mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (show ‖f t‖ + ‖u‖ ≤ c by unfold c; linarith))
        (norm_nonneg _)).trans_lt ht)
  rw [← sub_add_cancel (wave v) (wave w),inner_add_left]
  exact (norm_add_le _ _).trans_lt (by linarith)

end Line
end BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
