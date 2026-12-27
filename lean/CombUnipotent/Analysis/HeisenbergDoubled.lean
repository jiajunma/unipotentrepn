import CombUnipotent.Analysis.HeisenbergChart
import CombUnipotent.Analysis.VacuumAxes
import CombUnipotent.Analysis.PrincipalEndpoint

/-! # The restricted vacuum in the doubled rank-two descent -/

noncomputable section
namespace BMSZ.Analysis.Vacuum
open RankOne

theorem exchange (x y : ℝ) : kernel x y = kernel y x := by
  rw [kernel,kernel,add_comm x y,← neg_sub y x,overlap_neg]

/-- Restricting the diagonal to the smaller copy leaves one zero
coordinate and gives both factors of the nonintegrable product. -/
theorem coefficient_pad (t r : Coord 1) :
    coefficient 2 0 0 (pad 1 r) t =
      coefficient 2 0 0 t r * coefficient 2 0 0 t (0 : Coord 1) := by
  have h₀ : pad 1 r 0 = r 0 := rfl
  have h₁ : pad 1 r 1 = 0 := rfl
  rw [coefficient,Fin.prod_univ_two,h₀,h₁,rank_one,rank_one]
  simp only [row,pow_zero,mul_one,Fin.prod_univ_one,Pi.zero_apply]
  rw [exchange (r 0),exchange 0]
  ring

theorem rank_one_value (t r : Coord 1) :
    CartanValue 2 0 0 t r 1 (coefficient 2 0 0 t r : ℂ) := by
  have h := realized 2 t r 1
  have e := h.eval
  rw [one_mul] at e
  rwa [← e]

theorem factors (t r : Coord 1) :
    ∃ w w' : ℂ, CartanValue 2 0 0 t r 1 w ∧ CartanValue 2 0 0 t (0 : Coord 1) 1 w' ∧
      (coefficient 2 0 0 (pad 1 r) t : ℂ) = w * w' :=
  ⟨_,_,rank_one_value t r,rank_one_value t 0,by rw [coefficient_pad,Complex.ofReal_mul]⟩

end BMSZ.Analysis.Vacuum
