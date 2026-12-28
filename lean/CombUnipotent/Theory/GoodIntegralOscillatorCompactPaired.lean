import CombUnipotent.Theory.GoodIntegralOscillatorCompactMinimum
import CombUnipotent.Theory.GoodIntegralOscillatorCompactCasimir

/-! # Every highest polynomial has a dominant pair-repeated integral weight -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer
namespace Skew.Compact

variable {n : ℕ}

variable {U : Submodule ℂ (Poly (Slot (Fin n)))} {p : Poly (Slot (Fin n))} {m : Exponents (Fin n)}

variable {χ : Point (Fin n) → ℂ}

theorem read_mate (h : Pure m) (i : Fin n) :
    degree m (i,true) = m (diagonal i) := by
  have he (j : Point (Fin n)) : ¬ Pivot ((i,true),j) := by simp [Pivot]
  rw [degree]
  simp_rw [fun j ↦ h _ (he j),Finset.sum_const_zero,zero_add]
  rw [Finset.sum_eq_single_of_mem (i,false) (Finset.mem_univ _) (fun j _ hj ↦ ?_)]
  exact h _ (fun hv ↦ hj (Prod.ext hv.1 hv.2.1))

theorem repeated (h : Highest p χ) (hn : p ≠ 0) :
    ∃ x : Fin n → ℤ, Highest p (fun r ↦ (x r.1 : ℂ)) := by
  obtain ⟨d,hd⟩ := lead Pivot hn
  let x : Fin n → ℤ := fun i ↦ d (diagonal i)
  have he : χ = fun r ↦ (x r.1 : ℂ) := by
    funext r
    rw [← degree_eq hd.1 (h.weight r)]
    rcases r with ⟨i,b⟩
    cases b
    · rw [read_degree (pure h hd)]
      simp [x]
    rw [read_mate (pure h hd)]
    simp [x]
  exact ⟨x,he ▸ h⟩

theorem norm_commutator {x : Fin n → ℤ} (h : Highest p (fun r ↦ (x r.1 : ℂ)))
    (r t : Point (Fin n)) (hr : r.1 < t.1) :
    pairing (field (row t r) p) (field (row t r) p) =
      ((x r.1:ℂ) - (x t.1:ℂ)) * pairing p p := by
  have hb := Casimir.bracket r t p
  rw [h.raise _ _ hr,Casimir.field_zero,sub_zero,h.weight,h.weight,← sub_smul] at hb
  rw [← smul_left,← hb,field_transpose (row r t),opposite_row]

theorem dominant {x : Fin n → ℤ} (h : Highest p (fun r ↦ (x r.1 : ℂ)))
    (hn : p ≠ 0) : Antitone x := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  let f := field (row (j,false) (i,false)) p
  have ha : 0 ≤ (pairing f f).re := by
    by_cases hz : f = 0
    · rw [hz,zero_left,Complex.zero_re]
    exact (Fischer.positive hz).le
  have he := norm_commutator h (i,false) (j,false) hlt
  change pairing f f = ((x i:ℂ) - (x j:ℂ)) * pairing p p at he
  rw [he] at ha
  simp only [Complex.mul_re,Complex.sub_re,Complex.intCast_re,Complex.sub_im,Complex.intCast_im,
    sub_zero,zero_mul] at ha
  have hi := nonneg_of_mul_nonneg_left ha (Fischer.positive hn)
  exact_mod_cast sub_nonneg.mp hi

end Skew.Compact
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
