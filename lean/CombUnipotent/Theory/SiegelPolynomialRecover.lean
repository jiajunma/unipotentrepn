import CombUnipotent.Theory.SiegelPolynomialFinite

/-! # Recovering matrix polynomials from finite translation spans -/

noncomputable section

namespace BMSZ.Theory.SiegelPolynomial
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open GoodIntegral.OscillatorChoice.Rallis.Tube

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

def peak (Y : H Q) : ℂ :=
  ∑ i, ∑ j, (Y.val i j - (1 : Mat m) i j) * conj (Y.val i j - (1 : Mat m) i j)

theorem peak_member (Q : Form (Fin m) b) : Expression (peak (Q := Q)) := by
  apply Expression.sum
  intro i
  apply Expression.sum
  intro j
  have h : Expression (fun Y : H Q ↦ Y.val i j - (1 : Mat m) i j) :=
    (Expression.entry i j).sub (Expression.const _)
  exact h.mul h.conjugate

theorem detects (Y : H Q) (hy : peak Y = 0) : Y = 1 := by
  have h := congrArg Complex.re hy
  simp only [peak,Complex.re_sum,Complex.mul_conj,Complex.ofReal_re,Complex.zero_re] at h
  have hp (i j) : 0 ≤ Complex.normSq (Y.val i j - (1 : Mat m) i j) := Complex.normSq_nonneg _
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
    Finset.sum_nonneg (fun j _ ↦ hp i j))).mp h
  apply Subtype.ext
  ext i j
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hp i j)).mp
    (hi i (Finset.mem_univ _)) j (Finset.mem_univ _)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp he)

theorem recover [CompactSpace (H Q)] (hf : FiniteFunction f) : Expression f := by
  let := borel (H Q)
  let : BorelSpace (H Q) := ⟨rfl⟩
  let z : C(H Q,ℂ) := ⟨peak,(peak_member Q).finite.cont⟩
  exact FiniteFunction.recover Measure.haar (algebra Q)
    (fun _ hp ↦ Expression.finite hp) (fun _ hp k ↦ Expression.translate hp k)
    z (peak_member Q) (peak_member Q).conjugate (by simp [z,peak,one_val]) hf
    (fun k hk x ↦ by rw [detects k hk,inv_one,one_mul])

theorem of_left [CompactSpace (H Q)] {U : Submodule ℂ (H Q → ℂ)}
    (h : SiegelRegular.Simple U) (hc : ∀ g ∈ U, Continuous g) (hf : f ∈ U) :
    Expression f :=
  recover ⟨hc _ hf,SiegelRegular.orbit U,h.full.finite,fun k ↦ SiegelRegular.translated k hf⟩

end BMSZ.Theory.SiegelPolynomial
