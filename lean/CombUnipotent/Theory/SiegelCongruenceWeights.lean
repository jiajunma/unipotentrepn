import CombUnipotent.Theory.SiegelCongruenceMinimum
import CombUnipotent.Theory.GoodIntegralOscillatorCompactBracket

/-! # Even dominant weight of a symmetric highest vector -/

noncomputable section

namespace BMSZ.Theory.SiegelCongruence
open MvPolynomial
open scoped Classical ComplexConjugate
open GoodIntegral.OscillatorChoice.Rallis
open Fischer
open Fischer.Skew (basic opposite_basic opposite_plus field_basic field_plus
  row field_row opposite_row Entries Joint score score_single score_add
  Lead lead cut exclusion detected advance degree degree_eq scalar combine)
open SiegelSymmetric
open SiegelJacobi (entry entry_diag entry_swap minor minor_eq minors)
open Skew.Compact (column Adjacent liftWeight under recover strip shift_exists)

variable {n : ℕ}

variable {U : Submodule ℂ (Poly (Slot (Fin n)))} {p : Poly (Slot (Fin n))} {m : Exponents (Fin n)}

variable {χ : Fin n → ℂ}

theorem even_weight (h : Highest p χ) (hn : p ≠ 0) :
    ∃ x : Fin n → ℤ, Highest p (fun r ↦ (2 * (x r : ℂ))) := by
  obtain ⟨d,hd⟩ := lead Pivot hn
  let x : Fin n → ℤ := fun i ↦ d (diagonal i)
  have he : χ = fun r ↦ (2 * (x r : ℂ)) := by
    funext r
    rw [← degree_eq hd.1 (h.weight r)]
    rw [read_degree (pure h hd)]
    simp [x,diagonal]
  exact ⟨x,he ▸ h⟩

theorem norm_commutator {x : Fin n → ℤ} (h : Highest p (fun r ↦ (2 * (x r : ℂ))))
    (r t : Fin n) (hr : r < t) :
    pairing (field (row t r) p) (field (row t r) p) =
      (2 * (x r:ℂ) - 2 * (x t:ℂ)) * pairing p p := by
  have hb := Skew.Compact.Casimir.bracket r t p
  rw [h.raise _ _ hr,Skew.Compact.Casimir.field_zero,sub_zero,h.weight,h.weight,← sub_smul] at hb
  rw [← smul_left,← hb,field_transpose (row r t),opposite_row]

theorem dominant {x : Fin n → ℤ} (h : Highest p (fun r ↦ (2 * (x r : ℂ))))
    (hn : p ≠ 0) : Antitone x := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  let f := field (row j i) p
  have ha : 0 ≤ (pairing f f).re := by
    by_cases hz : f = 0
    · rw [hz,zero_left,Complex.zero_re]
    exact (Fischer.positive hz).le
  have he := norm_commutator h i j hlt
  change pairing f f = (2 * (x i:ℂ) - 2 * (x j:ℂ)) * pairing p p at he
  rw [he] at ha
  have ht : 0 ≤ 2 * (x i : ℝ) - 2 * (x j : ℝ) := by
    have hh : 0 ≤ (2 * (x i : ℝ) - 2 * (x j : ℝ)) * (pairing p p).re := by
      simpa [Complex.mul_re,Complex.mul_im] using ha
    exact nonneg_of_mul_nonneg_left hh (Fischer.positive hn)
  have hd : (x j : ℝ) ≤ x i := by linarith
  exact_mod_cast hd

end BMSZ.Theory.SiegelCongruence
