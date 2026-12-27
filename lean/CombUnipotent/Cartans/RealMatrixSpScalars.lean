import CombUnipotent.Cartans.RealMatrixSpCompatible

/-! # Choosing unit multipliers for a real normalizer -/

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

/-- The first vector on the second axis of a complex pair is uniquely
determined by the first vector of the pair and the two operators. -/
def initial : Axes t s r A → ℂ
  | inl (j,true) => conj (B.data.j (e (inl (j,false),false))) * B.data.k (e (inl (j,true),false))
  | _ => 1

def scalar (i : LinesOf t s r A) : ℂ :=
  if i.2 then conj (B.initial e i.1) * B.data.k (e (i.1,false)) else B.initial e i.1

theorem initial_unit (i : Axes t s r A) : B.initial e i * conj (B.initial e i) = 1 := by
  rcases i with ⟨j,_|_⟩|i
  · simp [initial]
  · rw [initial,map_mul,B.data.k_conj,Complex.conj_conj,mul_mul_mul_comm,
      mul_comm (conj _),B.data.j_unit,B.data.k_sq,one_mul]
  · simp [initial]

theorem scalar_unit (i : LinesOf t s r A) : B.scalar e i * conj (B.scalar e i) = 1 := by
  unfold scalar
  split
  · rw [map_mul,B.data.k_conj,Complex.conj_conj,mul_mul_mul_comm,
      mul_comm (conj _),B.initial_unit,B.data.k_sq,one_mul]
  · exact B.initial_unit _ _

theorem scalar_pair (p : Allowed B.data e) (i : LinesOf t s r A) :
    B.scalar e (B.data.pair i) = B.data.k i * conj (B.scalar e i) * B.data.k (e i) := by
  rcases i with ⟨i,_|_⟩
  · change conj (B.initial e i) * _ = 1 * conj (B.initial e i) * _
    rw [one_mul]; rfl
  · change B.initial e i = B.data.ε * conj (conj (B.initial e i) *
      B.data.k (e (i,false))) * B.data.k (e (B.data.pair (i,false)))
    rw [p.pair,B.data.k_pair,map_mul,B.data.k_conj,Complex.conj_conj]
    calc
      _ = B.initial e i * (B.data.ε * B.data.ε) *
          (B.data.k (e (i,false)) * B.data.k (e (i,false))) := by
        rw [B.data.ε_sq,B.data.k_sq,mul_one,mul_one]
      _ = _ := by ring

end Chart

end BMSZ.Counting.RealMatrix.Standard
