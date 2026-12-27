import CombUnipotent.Cartans.RealParameterSpUnitary

/-! # The compact factor of an arbitrary symplectic Cartan element -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Meta
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
variable {t k : ℕ} {A : Type} [Fintype A]

open RealMatrix Regular Standard FormData Lines Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H : Subgroup (V ≃ₗ[ℂ] V)}
  (p : Standard.Position C H (Chart.realSympl t k A))
local notation "B" => Chart.realSympl t k A

private theorem conj_two : conj (2:ℂ) = 2 := by
  rw [show (2:ℂ) = 1 + 1 by norm_num,map_add,map_one]

def circular (v : Lie t k A) : Lie t k A := (2:ℝ)⁻¹ • (v + Regular.flip v)
def radial (v : Lie t k A) : Lie t k A := (2:ℝ)⁻¹ • (v - Regular.flip v)

omit [Fintype A] in
theorem add_parts (v : Lie t k A) : circular v + radial v = v := by
  rw [circular,radial,← smul_add,add_add_sub_cancel,← two_smul ℝ,inv_smul_smul₀ (by norm_num)]

omit [Fintype A] in
theorem circular_value (v : Lie t k A) (i : Axis t k A) :
    (circular v).val i = (v.val i - conj (v.val i)) / 2 := by
  change (2:ℝ)⁻¹ • (v.val i + -conj (v.val i)) = _
  rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat,div_eq_inv_mul,sub_eq_add_neg]

omit [Fintype A] in
theorem radial_real (v : Lie t k A) (i : LinesOf t k 0 A) :
    conj ((exponential (radial v)).val i) = (exponential (radial v)).val i ∧
    0 < ((exponential (radial v)).val i).re := by
  have he : conj (signed (radial v) i) = signed (radial v) i := by
    have hh : conj ((radial v).val i.1) = (radial v).val i.1 := by
      change conj ((2:ℝ)⁻¹ • (v.val i.1 - -conj (v.val i.1))) = _
      simp [conj_two,radial,Regular.flip,Complex.real_smul,add_comm]
    simp only [signed]
    split <;> simp [hh]
  obtain ⟨x,hx⟩ := Complex.conj_eq_iff_real.mp he
  change conj (Complex.exp _) = Complex.exp _ ∧ 0 < (Complex.exp _).re
  rw [hx,← Complex.ofReal_exp]
  exact ⟨Complex.conj_ofReal _,Real.exp_pos _⟩

omit [Fintype A] in
theorem circular_unitary (v : Lie t k A) : Unitary (exponential (circular v)) := by
  intro i
  have he : conj (signed (circular v) i) = -signed (circular v) i := by
    simp only [signed,circular_value]
    split <;> simp [conj_two] <;> ring
  change Complex.exp _ * conj (Complex.exp _) = _
  rw [← Complex.exp_conj,he,← Complex.exp_add,add_neg_cancel,Complex.exp_zero]

end BMSZ.Counting.CartanSp.Meta
