import CombUnipotent.Analysis.HeisenbergFrequency
import CombUnipotent.Analysis.HeisenbergLine

/-! # Uniqueness up to phase of the Cartan operator -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open MeasureTheory Real
open scoped ENNReal

variable {l : ℕ}

theorem translate_zero (u : Model l) (x : Coord l) :
    rho (Point.mk ((√2)⁻¹ • x) 0 0) u 0 = u x := by
  simp [rho_apply,phase,smul_smul]

/-- Uniqueness on the Schwartz space, deduced from the full set of
modulations and translations in the Heisenberg group. -/
theorem commutant (T : Model l →L[ℂ] Model l)
    (hi : ∀ u v, pairing (T u) (T v) = pairing u v)
    (hc : ∀ a u, T (rho a u) = rho a (T u)) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ u, T u = ζ • u := by
  have hnorm (u : Model l) (x : Coord l) : ‖T u x‖ = ‖u x‖ := by
    apply modulus
    intro a
    rw [← hc,hi]
  let v := Vacuum.vector l
  have hv : v 0 ≠ 0 := by
    rw [show v = Vacuum.vector l from rfl,Vacuum.vector_apply]
    exact Complex.ofReal_ne_zero.mpr (mul_pos (normal_pos _) (exp_pos _)).ne'
  let ζ := T v 0 / v 0
  have hζ : ‖ζ‖ = 1 := by rw [norm_div,hnorm,div_self (norm_ne_zero_iff.mpr hv)]
  have h₀ (u : Model l) : T u 0 = ζ * u 0 := by
    have hn := hnorm (u - (u 0 / v 0) • v) 0
    rw [map_sub,map_smul] at hn
    change ‖T u 0 - u 0 / v 0 * T v 0‖ = ‖u 0 - u 0 / v 0 * v 0‖ at hn
    rw [div_mul_cancel₀ _ hv,sub_self,norm_zero,norm_eq_zero,sub_eq_zero] at hn
    exact hn.trans (by unfold ζ; ring)
  refine ⟨ζ,hζ,fun u ↦ ?_⟩
  ext x
  have he := h₀ (rho (Point.mk ((√2)⁻¹ • x) 0 0) u)
  rw [hc,translate_zero,translate_zero] at he
  exact he

theorem diagonal_unique (w : Coord l) (T : Model l →L[ℂ] Model l)
    (hi : ∀ u v, pairing (T u) (T v) = pairing u v)
    (hc : ∀ a u, T (rho a u) = rho (diagonal w a) (T u)) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ u, T u = ζ • scale w u := by
  let S := (scale (-w)).comp T
  have hs (u v : Model l) : pairing (S u) (S v) = pairing u v :=
    (scale_unitary (-w) _ _).trans (hi u v)
  have he (a : Point l) (u : Model l) : S (rho a u) = rho a (S u) := by
    have hid : diagonal (-w) (diagonal w a) = a := by
      simp [diagonal,← dilate_add]
    simp only [S,ContinuousLinearMap.comp_apply,hc,covariance,hid]
  obtain ⟨ζ,hζ,h⟩ := commutant S hs he
  refine ⟨ζ,hζ,fun u ↦ ?_⟩
  have h' := congrArg (scale w) (h u)
  simpa only [S,ContinuousLinearMap.comp_apply,← scale_add,add_neg_cancel,scale_zero,
    map_smul] using h'

end BMSZ.Analysis.Heisenberg
