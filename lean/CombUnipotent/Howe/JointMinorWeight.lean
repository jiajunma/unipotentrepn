import CombUnipotent.Howe.JointBlocks

/-!
# The two trace contributions to one minor

Apply the algebraic Jacobi formula. The left and right matrix
fields can be independent. Their traces add, including in size zero.
-/

noncomputable section
namespace BMSZ.Howe.JointTest
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open BMSZ.Theory.SiegelJacobi
variable {ι : Type} {l : ℕ} (z : Fin l → Fin l → ι) (u : Fin l → ℕ)
open Matrix
variable [Fintype ι]

omit [Fintype ι] in
theorem determinant_weight {τ : Type} [Fintype τ] [DecidableEq τ]
    (D : Poly ι →+ Poly ι) (h₁ : D 1 = 0)
    (hd : ∀ p q, D (p*q) = D p * q + p * D q)
    (A L R : Matrix τ τ (Poly ι))
    (he : ∀ i j, D (A i j) = (Lᵀ * A + A * R) i j) :
    D A.det = (L.trace + R.trace) * A.det := by
  rw [derivative D h₁ hd A _ he,mul_add,trace_add,← Matrix.mul_assoc,trace_mul_cycle,
    mul_adjugate,← Matrix.mul_assoc,adjugate_mul,smul_mul_assoc,smul_mul_assoc,one_mul,
    one_mul,trace_smul,trace_smul,trace_transpose,smul_eq_mul,smul_eq_mul,add_mul,
    mul_comm A.det,mul_comm A.det]

theorem minor_weight (hu : Antitone u) (k : ℕ)
    (r c : Fin l → Fin l → ℂ)
    (hr : ∀ i j, j < i → r i j = 0) (hc : ∀ i j, j < i → c i j = 0)
    (w : ι → ι → ℂ) (he : ∀ i j, field w (X (z i j)) =
      (∑ a, r a i • (X (z a j) : Poly ι)) + (∑ a, c a j • X (z i a))) :
    field w (minor z (cut u k)) =
      (∑ i ∈ cut u k, (r i i + c i i)) • minor z (cut u k) := by
  have h₁ : first w 1 = 0 := by change field w 1 = _; simp [field]
  change first w (arrayOn z (cut u k)).det = _
  rw [determinant_weight _ h₁ (field_product w) (arrayOn z (cut u k)) (block _ r) (block _ c)
    (fun i j ↦ (he i j).trans (block_change z u hu k r c hr hc i j)),
    block_trace,block_trace,← map_add,← sum_add_distrib,C_mul']
  rfl

end BMSZ.Howe.JointTest
