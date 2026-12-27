import CombUnipotent.Analysis.IntegralFockLineBound

/-! # The two scalar tests follow from the real Cartan reversal -/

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

variable {P}

omit [FiniteDimensional ℂ E] in
theorem scalar_le (P : Line D) (t : ℝ) : ‖P.scalar t‖ ≤ 1 := by
  rw [scalar,pairing_wave]
  apply (norm_inner_le_norm _ _).trans
  rw [wave_unit,wave_isometry _ _ ((P.move t).iso _ _),wave_unit,one_mul]

omit [FiniteDimensional ℂ E] in
theorem Reflection.stationary (R : Reflection P) : HasDerivAt P.scalar 0 0 := by
  obtain ⟨M,hM⟩ := P.modulus_bound R
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine squeeze_zero_norm' (a := fun t ↦ |t| * M^2) ?_ ?_
  · filter_upwards [hM,R.near,self_mem_nhdsWithin] with t ht hh hn
    have hz : (P.scalar t).re ≤ 1 := hh.trans_le (P.scalar_le t)
    have h : ‖P.scalar t - 1‖ = 1 - ‖P.scalar t‖ := by
      rw [← hh,← abs_of_nonneg (sub_nonneg.mpr hz),abs_sub_comm,← Real.norm_eq_abs,
        ← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_one,
        Complex.conj_eq_iff_re.mp (R.real t)]
    rw [zero_add,P.scalar_zero,norm_smul,h,Real.norm_eq_abs,abs_inv,
      inv_mul_le_iff₀ (abs_pos.mpr (show t ≠ 0 from hn)),← mul_assoc,← pow_two,sq_abs,← mul_pow]
    linarith [sq_nonneg (t*M)]
  simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
    (s := {0}ᶜ) (show Tendsto (fun x : ℝ ↦ x) (𝓝 0) (𝓝 0) from tendsto_id)).abs.mul_const (M^2))

theorem Reflection.normalized (R : Reflection P) (hd : C.d = -1) (hs : C.ε = -1) :
    P.Normalized := by
  refine ⟨?_,?_⟩
  · rw [quad_orthogonal D hd hs _ R.odd]
    exact R.stationary
  obtain ⟨M,hM⟩ := P.modulus_bound R
  refine ⟨M,?_⟩
  change ∀ᶠ t in 𝓝[≠] 0, 2 * (1 - (P.scalar t).re) ≤ _
  filter_upwards [hM,R.near] with t ht hh
  rwa [hh]


variable {ι V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]
  {P₁ : ClassicalSpace W} {Q₁ : ClassicalSpace V} {hd : P₁.IsHoweDual Q₁}
  {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {B : Adapted (P₁.howeSpace Q₁ hd) l}
  (R : Fock.Oscillator P₁ Q₁ β)
  (hi : LinearMap.ker β = ⊥) (ho : LinearMap.range β = P₁.polarization Q₁)
  {A : Line B}
include R hi ho in
theorem Reflection.test (F : Reflection A) (u : Model l) (L : Model l →L[ℂ] ℂ) :
    HasDerivAt (fun t ↦ L ((A.move t).op u))
      (L (Quantization.quantize (P₁.howeSpace Q₁ hd) (op B) A.Z u)) 0 :=
  normalized_test R hi ho (F.normalized rfl rfl) u L

end Line
end BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
