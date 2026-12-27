import CombUnipotent.Cartans.RealMatrixSpLift

/-! # Reading the compact colours from the phase coefficient -/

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

def flag (x : LinesOf t s r A) : Bool :=
  if B.d = 1 then positive x.1 else x.2

theorem phase_flag (x : LinesOf t s r A) (hx : compactAxis x.1 = true) :
    B.data.signedPhase x =
      (if B.d = 1 then 1 else -Complex.I) * (if B.flag x then 1 else -1) := by
  rcases x with ⟨i|(p|a),b⟩ <;> simp [compactAxis] at hx
  rw [B.compact_phase]
  rcases mul_self_eq_one_iff.mp B.d_sq with hd|hd <;> cases b <;>
    norm_num [Signs.phase,hd,flag,positive]

theorem phase_iff (x y : LinesOf t s r A) (hx : compactAxis x.1 = true)
    (hy : compactAxis y.1 = true) :
    B.data.signedPhase x = B.data.signedPhase y ↔ B.flag x = B.flag y := by
  rw [B.phase_flag _ hx,B.phase_flag _ hy]
  have hn : (if B.d = 1 then (1:ℂ) else -Complex.I) ≠ 0 := by split <;> simp
  rw [mul_right_inj' hn]
  cases B.flag x <;> cases B.flag y <;> norm_num

theorem positive_false (hd : B.d = -1) (x : LinesOf t s r A) :
    positive x.1 = false := by
  rcases x with ⟨i|((j|k)|a),b⟩ <;> try rfl
  exact (Nat.not_lt_zero _ (k.isLt.trans_le (B.single hd).le)).elim

theorem preserves_compact (hp : PairedLines e) (hc : Commute e (bar t s r A))
    (x : LinesOf t s r A) : compactAxis (e x).1 = compactAxis x.1 := by
  have he : e (bar t s r A x) = bar t s r A (e x) := DFunLike.congr_fun hc.eq x
  apply Bool.eq_iff_iff.mpr
  rw [← compact_iff,← compact_iff,← he,← hp x,e.injective.eq_iff]

theorem flags : Allowed B.data e ↔ PairedLines e ∧ Commute e (bar t s r A) ∧
    ∀ x, compactAxis x.1 = true → B.flag (e x) = B.flag x := by
  constructor
  · intro h
    have hc : Commute e (bar t s r A) := Equiv.ext h.bar
    refine ⟨h.pair,hc,fun x hx ↦ ?_⟩
    exact (B.phase_iff _ _ ((preserves_compact e h.pair hc x).trans hx) hx).mp
      (h.compact x ((compact_iff x).mpr hx)).symm
  · rintro ⟨hp,hc,hf⟩
    refine ⟨hp,fun i ↦ DFunLike.congr_fun hc.eq i,fun i hi ↦ ?_⟩
    have hx := (compact_iff i).mp hi
    exact (B.phase_iff _ _ hx ((preserves_compact e hp hc i).trans hx)).mpr (hf i hx).symm

end Chart

end BMSZ.Counting.RealMatrix.Standard
