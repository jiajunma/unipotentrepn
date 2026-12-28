import CombUnipotent.Theory.GoodIntegralOscillatorFischerTranspose

/-! # The adjoint constant-coefficient differential operator -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer
variable {ι : Type} [Fintype ι]

abbrev Poly (ι : Type) := MvPolynomial ι ℂ

theorem symbol (f v : Poly ι) : ∃ w : Poly ι, ∀ q, pairing w q = pairing v (f * q) := by
  induction f using MvPolynomial.induction_on generalizing v with
  | C c =>
    refine ⟨conj c • v,fun q ↦ ?_⟩
    rw [smul_left,C_mul',smul_right]
  | add f g hf hg =>
    obtain ⟨x,hx⟩ := hf v
    obtain ⟨y,hy⟩ := hg v
    exact ⟨x+y,fun q ↦ by rw [add_left,hx,hy,add_mul,add_right]⟩
  | mul_X f i hf =>
    obtain ⟨x,hx⟩ := hf v
    refine ⟨pderiv i x,fun q ↦ ?_⟩
    rw [adjoint,hx,mul_assoc,mul_comm (X i)]

def dual (f v : Poly ι) : Poly ι := Classical.choose (symbol f v)

theorem dual_apply (f v q : Poly ι) : pairing (dual f v) q = pairing v (f * q) :=
  Classical.choose_spec (symbol f v) q

theorem dual_commute (f v : Poly ι) (i : ι) :
    pderiv i (dual f v) = dual f (pderiv i v) := by
  apply ext
  intro q
  rw [adjoint,dual_apply,dual_apply,adjoint,mul_assoc]

theorem dual_X (v : Poly ι) (i : ι) : dual (X i) v = pderiv i v := by
  apply ext
  intro q
  rw [dual_apply,adjoint,mul_comm]

theorem dual_mul (f g v : Poly ι) : dual (f*g) v = dual g (dual f v) := by
  apply ext
  intro q
  rw [dual_apply,dual_apply,dual_apply,mul_assoc]

end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
