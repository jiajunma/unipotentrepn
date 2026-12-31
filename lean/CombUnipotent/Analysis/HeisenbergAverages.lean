import CombUnipotent.Analysis.SchwartzCoordinates
import CombUnipotent.Analysis.IntegralGradedAverages
import CombUnipotent.Analysis.PositiveWave
import CombUnipotent.Analysis.PositiveRallis

/-!
# Rank-one averages in the smooth Heisenberg representation

The window in the Fourier coefficient and the vector acted upon may
differ. This gives topological irreducibility and the full continuous
commutant on Schwartz space without an isometry hypothesis.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open MeasureTheory Real FourierTransform
open scoped SchwartzMap InnerProductSpace

namespace Kernel
open Heisenberg.Fourier

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem mixed_frequency (g u f : 𝓢(V,ℂ)) (x z : V) :
    (∫ ξ, amplitude g f (z,ξ) * packet u (z,ξ) x) =
      f x * (g (x-z) * u (x-z)) := by
  have he : (𝓕⁻ (𝓕 (window g f z))) x = window g f z x := by rw [fourierInv_fourier_eq]
  rw [← SchwartzMap.fourierInv_coe,Real.fourierInv_eq] at he
  simp only [Circle.smul_def,smul_eq_mul] at he
  rw [← mul_assoc,← window_apply,← he,← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp only [amplitude,packet_apply,OpenCell.Kernel.phase]
  ring

attribute [local instance] schwartz_poly

theorem rank_one (g u f : 𝓢(V,ℂ)) :
    (packet_poly u).synthesis g f = (∫ x, g x * u x) • f := by
  ext x
  obtain ⟨hi,he⟩ := (packet_poly u).applied g f (OpenCell.Kernel.point x)
  rw [Measure.volume_eq_prod] at hi he
  rw [integral_prod _ hi] at he
  refine he.trans ?_
  change (∫ z, ∫ ξ, amplitude g f (z,ξ) * packet u (z,ξ) x) = (∫ z, g z * u z) * f x
  simp_rw [mixed_frequency]
  rw [integral_const_mul,integral_sub_left_eq_self (fun z ↦ g z * u z),mul_comm]

variable {l : ℕ}

/-- The central term cancels the constant part of the Schrödinger phase. -/
def displacement (z : E l × E l) : Point l :=
  let q := -((√2)⁻¹ • forget l z.1)
  let p := (2 * π / √2) • forget l z.2
  ⟨q,p,-dot p q⟩

theorem displacement_apply (u : Model l) (z : E l × E l) :
    lift l (rho (displacement z) u) = packet (lift l u) z := by
  ext x
  rw [packet_apply]
  change rho _ u (forget l x) = _ * u (forget l (x-z.1))
  have hs : √2 ≠ (0:ℝ) := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hp : phase (displacement z) (forget l x) = 2 * π * ⟪z.2,x⟫_ℝ := by
    dsimp only [phase,displacement]
    rw [add_right_comm,neg_add_cancel,zero_add,smul_dot,dot_inner]
    field_simp
  rw [rho_apply,hp,map_sub]
  dsimp only [displacement]
  rw [smul_neg,smul_smul,mul_inv_cancel₀ hs,one_smul,← sub_eq_add_neg]
  rfl

end Kernel

open Kernel Heisenberg.Fourier
attribute [local instance] Kernel.schwartz_poly
variable {l : ℕ}

theorem rank_one_integral (u v f : Model l) (L : Model l →L[ℂ] ℂ) :
    pairing u v * L f =
      ∫ z, amplitude (lift l (bar v)) (lift l f) z * L (rho (displacement z) u) := by
  let T := L.comp (lift l).symm.toContinuousLinearMap
  have he := ((packet_poly (lift l u)).applied (lift l (bar v)) (lift l f) T).2
  have hpair : (∫ x, lift l (bar v) x * lift l u x) = pairing u v := by
    rw [pairing,← change_measure (fun x ↦ u x * star (v x))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  change T ((packet_poly (lift l u)).synthesis (lift l (bar v)) (lift l f)) = _ at he
  rw [rank_one,hpair,map_smul] at he
  simpa only [← displacement_apply,T,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply,smul_eq_mul] using he

/-- A nonzero Schwartz vector is cyclic in the Schwartz topology. -/
theorem cyclic {u : Model l} (hu : u ≠ 0) (L : Model l →L[ℂ] ℂ)
    (h : ∀ a, L (rho a u) = 0) (f : Model l) : L f = 0 := by
  have he := rank_one_integral u u f L
  simp only [h,mul_zero,integral_zero] at he
  refine (mul_eq_zero.mp he).resolve_left ?_
  rw [pairing_wave,inner_self_eq_zero]
  exact fun hx ↦ hu (wave_injective (hx.trans (map_zero _).symm))

theorem irreducible :
    Positive.Irreducible (fun a : Point l ↦ (rho a).toLinearMap) := by
  intro S hs hi
  by_cases h : S = ⊥
  · exact .inl h
  obtain ⟨u,hu,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have := SectionTen.Moment.separating_quotient hs
  right
  refine top_unique fun f _ ↦ ?_
  apply (Submodule.Quotient.mk_eq_zero S).mp
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  rw [map_zero]
  refine cyclic hn (L.comp S.mkQL) (fun a ↦ ?_) f
  exact (congrArg L ((Submodule.Quotient.mk_eq_zero S).mpr (hi a u hu))).trans (map_zero L)

/-- The scalar need not be a phase. This applies even to noninvertible operators. -/
theorem continuous_commutant (T : Model l →L[ℂ] Model l)
    (h : ∀ a u, T (rho a u) = rho a (T u)) :
    ∃ c : ℂ, ∀ u, T u = c • u := by
  let v := Vacuum.vector l
  refine ⟨pairing (T v) v,fun f ↦ ?_⟩
  ext x
  let L := OpenCell.Kernel.point x
  have ht := rank_one_integral v v f (L.comp T)
  rw [show pairing v v = 1 from unit l,one_mul] at ht
  simp only [ContinuousLinearMap.comp_apply,h] at ht
  exact ht.trans (rank_one_integral (T v) v f L).symm

end BMSZ.Analysis.Heisenberg
