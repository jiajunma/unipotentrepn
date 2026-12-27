import CombUnipotent.Continuation.Stock

/-! # Recovery of unsigned coordinates and their transport with prescribed sign parity -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal

open Roots
variable {I J : Type} [Fintype I] [Fintype J] {μ : YoungDiagram}
  {x : I → ℤ} {y : J → ℤ} {δ : ℕ}

theorem freq_abs_pos (x : I → ℤ) {z : ℤ} (hz : 0 < z) :
    freq (fun i ↦ |x i|) z = freq x z + freq x (-z) := by
  unfold freq
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases ha : x i = z
  · simp [ha,hz.le,show z ≠ -z by omega]
  by_cases hb : x i = -z
  · simp [hb,hz.le,show -z ≠ z by omega]
  simp [abs_eq hz.le,ha,hb]

theorem spectrum_abs (hx : IsSpectrum δ x μ) (hy : IsSpectrum δ y μ) (z : ℤ) :
    freq (fun i ↦ |x i|) z = freq (fun j ↦ |y j|) z := by
  have he := (hx z).trans (hy z).symm
  rw [standard_freq,standard_freq] at he
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · simp [freq,fun a : ℤ ↦ (hz.trans_le (abs_nonneg a)).ne']
  · simp only [neg_zero] at he
    simp only [freq,abs_eq_zero]
    unfold freq at he
    omega
  · rw [freq_abs_pos _ hz,freq_abs_pos _ hz]
    omega

theorem match_abs (hx : IsSpectrum δ x μ) (hy : IsSpectrum δ y μ) (h : ∀ i, 0 ≤ x i) :
    ∃ e : I ≃ J, ∀ i, ((y (e i)).natAbs : ℤ) = x i := by
  refine ⟨matchWeights (spectrum_abs hx hy),fun i ↦ ?_⟩
  rw [Int.natCast_natAbs]
  exact (matched (spectrum_abs hx hy) i).trans (abs_of_nonneg (h i))

theorem signed_transport (d : I ≃ J) (hx : IsSpectrum δ x μ) (hy : IsSpectrum δ y μ)
    (h : ∀ i, 0 ≤ x i) (hn : ∀ j, y j ≠ 0) :
    (∀ i, x i ≠ 0) ∧ ∃ k : SignedPerm J, parity k = (-1 : ℂ) ^ negatives y ∧
      Sends k (x ∘ d.symm) y := by
  obtain ⟨e,he⟩ := match_abs hx hy h
  refine ⟨fun i hz ↦ hn (e i) ?_,signOf y * permute (d.symm.trans e),?_,?_⟩
  · have := he i
    omega
  · rw [map_mul,parity_permute,mul_one,sign_parity]
  · intro j
    change (y (e (d.symm j)) : ℂ) =
      (signOf y * permute (d.symm.trans e)).ε j * x (d.symm j)
    rw [sign_weight,mul_sign,permute_sign,mul_one,← Int.cast_natCast,he]
    rfl

end BMSZ.Counting.Continuation
