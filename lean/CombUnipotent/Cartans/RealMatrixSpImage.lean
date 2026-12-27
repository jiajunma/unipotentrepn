import CombUnipotent.Cartans.RealMatrixSpFlags

/-! # The exact sign restriction on the compact summand -/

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

namespace Chart
variable (B : Chart t s r A) (e : Perm (LinesOf t s r A))

theorem allowed_iff : Allowed B.data e ↔ PairedLines e ∧ RealLines e ∧
    (B.d = -1 → ∀ x, compactAxis x.1 = true → (e x).2 = x.2) := by
  rw [B.flags]
  constructor
  · rintro ⟨hp,hc,hf⟩
    refine ⟨hp,⟨hc,fun x ↦ ?_⟩,fun hd x hx ↦ ?_⟩
    · rcases mul_self_eq_one_iff.mp B.d_sq with hd|hd
      · by_cases hx : compactAxis x.1 = true
        · simpa [flag,hd] using hf x hx
        have hy := preserves_compact e hp hc x
        rw [Bool.not_eq_true] at hx
        have h0 (z : LinesOf t s r A) (hz : compactAxis z.1 = false) :
            positive z.1 = false := by
          rcases z with ⟨i|(j|k),b⟩ <;> simp_all only [positive,compactAxis,reduceCtorEq]
        rw [h0 _ hx,h0 _ (hy.trans hx)]
      · rw [B.positive_false hd,B.positive_false hd]
    · have hh := hf x hx
      norm_num [flag,hd] at hh
      exact hh
  · rintro ⟨hp,hc,hf⟩
    refine ⟨hp,hc.1,fun x hx ↦ ?_⟩
    rcases mul_self_eq_one_iff.mp B.d_sq with hd|hd
    · simp [flag,hd,hc.2]
    · norm_num [flag,hd,hf hd x hx]

theorem full_image (hd : B.d = 1) : Allowed B.data e ↔
    ∃! g, onLines (normalMap t s r A g) = e := by
  rw [B.allowed_iff,← normalizer_iff]
  norm_num [hd]

theorem restricted_image (hd : B.d = -1) : Allowed B.data e ↔
    (∃! g, onLines (normalMap t s r A g) = e) ∧
      (∀ x, compactAxis x.1 = true → (e x).2 = x.2) := by
  rw [B.allowed_iff,← normalizer_iff]
  simp [hd,and_assoc]

end Chart

end BMSZ.Counting.RealMatrix.Standard
