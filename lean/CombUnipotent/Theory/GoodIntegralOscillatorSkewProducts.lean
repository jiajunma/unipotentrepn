import CombUnipotent.Theory.GoodIntegralOscillatorSkewLine

/-! # Products of successive determinant weights -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew

variable {ι : Type} [Fintype ι]

variable [LinearOrder ι] {p q : Poly (Slot ι)} {χ μ : Point ι → ℂ}

theorem highest_one : Highest (1 : Poly (Slot ι)) 0 := by
  constructor
  · intro i j
    rw [pderiv_one,pderiv_one,add_zero]
  · intro r t _
    simp [field]
  intro r
  simp [field]

theorem highest_mul (hp : Highest p χ) (hq : Highest q μ) :
    Highest (p*q) (χ+μ) := by
  constructor
  · intro i j
    rw [pderiv_mul,pderiv_mul,add_add_add_comm,← add_mul,← mul_add,hp.skew,hq.skew,
      zero_mul,mul_zero,zero_add]
  · intro r t he
    rw [field_product,hp.raise _ _ he,hq.raise _ _ he,zero_mul,mul_zero,zero_add]
  intro r
  rw [field_product,hp.weight,hq.weight,smul_mul_assoc,mul_smul_comm,Pi.add_apply,add_smul]

omit [LinearOrder ι] [Fintype ι] in
theorem supported_mul {J : ι → Prop}
    (hp : Supported J p) (hq : Supported J q) : Supported J (p*q) := by
  intro t ht u
  obtain ⟨ha,hb⟩ := hp t ht u
  obtain ⟨hc,hd⟩ := hq t ht u
  rw [pderiv_mul,pderiv_mul,ha,hb,hc,hd,zero_mul,mul_zero,zero_add]
  exact ⟨rfl,rfl⟩

end Skew
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
