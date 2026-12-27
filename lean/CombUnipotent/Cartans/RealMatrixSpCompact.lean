import CombUnipotent.Cartans.RealMatrixSpMatch

/-! # The signed phase on a compact line is a real group invariant -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData
variable {I : Type}

open Lines Sum
variable {t s r : ℕ} {A : Type}

open Module.End Regular Change
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {E : ClassicalSpace W}
  {H : Subgroup (V ≃ₗ[ℂ] V)} {N : Subgroup (W ≃ₗ[ℂ] W)}

namespace Data
variable (D : Data I)

def signedPhase (i : I) : ℂ := D.j i * D.k i

theorem phase_unit (i : I) : D.signedPhase i * conj (D.signedPhase i) = 1 := by
  rw [signedPhase,map_mul,D.k_conj,mul_mul_mul_comm,D.j_unit,D.k_sq,one_mul]

end Data

namespace RealMap
variable {J : Type} {D : Data I} {D' : Data J} {f : Vec I ≃ₗ[ℂ] Vec J}
  {e : I ≃ J} {c : I → ℂ} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem signed_phase (h : RealMap D D' f) (l : lineMap f e c) (i : I)
    (hi : D.bar i = D.pair i) : D.signedPhase i = D'.signedPhase (e i) := by
  have he : D.signedPhase i = (Complex.normSq (c i) : ℂ) * D'.signedPhase (e i) := by
    rw [← Complex.mul_conj]
    exact h.compact_scalar l i hi
  have hu := D.phase_unit i
  rw [he,map_mul,Complex.conj_ofReal,mul_mul_mul_comm,D'.phase_unit,mul_one] at hu
  have hr : Complex.normSq (c i) * Complex.normSq (c i) = 1 := by exact_mod_cast hu
  have ho := (mul_self_eq_one_iff.mp hr).resolve_right (by linarith [Complex.normSq_nonneg (c i)])
  rw [he,ho,Complex.ofReal_one,one_mul]
end RealMap

namespace Chart
variable (B : Chart t s r A)

theorem compact_phase (p : Fin s ⊕ Fin r) (u : Bool) :
    B.data.signedPhase (inr (inl p),u) = B.toSigns.phase p * (if u then B.d else 1) := by
  cases u
  · simp [Data.signedPhase,data,Signs.model,Signs.j,Signs.k]
  · change B.toSigns.phase p * (B.ε*B.d) * B.ε = B.toSigns.phase p * B.d
    rw [mul_assoc,mul_right_comm B.ε, B.ε_sq,one_mul]
end Chart

end BMSZ.Counting.RealMatrix.Standard
