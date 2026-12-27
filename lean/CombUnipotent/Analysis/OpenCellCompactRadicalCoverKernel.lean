import CombUnipotent.Analysis.OpenCellCompactArbitraryTransport

/-! # An order-two defining kernel and the central commutator correction -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace RadicalCover
variable {H A : Type*} [Group H] [Monoid A] {B : H →* A} {N : Subgroup H}


structure Data (B : H →* A) (N : Subgroup H) : Prop where
  small : ∃ z, ∀ x, B x = 1 → x = 1 ∨ x = z
  root : ∀ x ∈ N, ∃ y ∈ N, B (y*y) = B x
  unipotent : ∀ x ∈ N, B (x*x) = 1 → B x = 1
  two : ∀ x ∈ N, ∀ y ∈ N, ∀ w ∈ N, Commute (B (x*y*x⁻¹*y⁻¹)) (B w)

variable (C : Data B N)

theorem square_eq (h : ∃ z, ∀ x, B x = 1 → x = 1 ∨ x = z)
    {x y} (e : B x = B y) : x*x = y*y := by
  by_cases h' : x = y
  · rw [h']
  obtain ⟨z,hz⟩ := h
  have h₁ : y*x⁻¹ = z := (hz _ (by rw [map_mul,← e,← map_mul,mul_inv_cancel,map_one]))
    |>.resolve_left (fun he ↦ h' (mul_inv_eq_one.mp he).symm)
  have h₂ : y⁻¹*x = z := (hz _ (by rw [map_mul,e,← map_mul,inv_mul_cancel,map_one]))
    |>.resolve_left (fun he ↦ h' (inv_mul_eq_one.mp he).symm)
  calc
    _ = (y*(y⁻¹*x))*x := by rw [mul_inv_cancel_left]
    _ = _ := by rw [h₂,← h₁,mul_assoc,inv_mul_cancel_right]

theorem central (h : ∃ z, ∀ x, B x = 1 → x = 1 ∨ x = z)
    {x} (e : B x = 1) (y) : Commute x y := by
  by_cases h' : x = 1
  · rw [h']
    exact Commute.one_left _
  obtain ⟨z,hz⟩ := h
  have hx := (hz x e).resolve_left h'
  have he : B (y*x*y⁻¹) = 1 := by rw [map_mul,map_mul,e,mul_one,← map_mul,mul_inv_cancel,map_one]
  have hn : y*x*y⁻¹ ≠ 1 := by
    intro he
    rw [mul_inv_eq_one] at he
    exact h' (mul_left_cancel (he.trans (mul_one y).symm))
  have ha : y*x*y⁻¹ = x := ((hz _ he).resolve_left hn).trans hx.symm
  exact (mul_inv_eq_iff_eq_mul.mp ha).symm

theorem central_square (h : ∃ z, ∀ x, B x = 1 → x = 1 ∨ x = z)
    {x y} (e : Commute (B x) (B y)) : Commute (x*x) y := by
  have he : B (y*x*y⁻¹) = B x := by
    rw [map_mul,map_mul,← e.eq,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
  have hm := square_eq h he
  have heq : y*(x*x)*y⁻¹ = x*x := by simpa [mul_assoc] using hm
  exact (mul_inv_eq_iff_eq_mul.mp heq).symm

end RadicalCover

end Compact
end BMSZ.Analysis.OpenCell
