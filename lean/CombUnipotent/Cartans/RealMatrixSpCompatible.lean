import CombUnipotent.Cartans.RealMatrixSpMonomial

/-! # Propagating the scalar equations around a four-line orbit -/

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

variable {D : Data I} {e : Perm I} {c : I → ℂ}

structure Allowed (D : Data I) (e : Perm I) : Prop where
  pair : ∀ i, e (D.pair i) = D.pair (e i)
  bar : ∀ i, e (D.bar i) = D.bar (e i)
  compact : ∀ i, D.bar i = D.pair i → D.signedPhase i = D.signedPhase (e i)

theorem RealMap.allowed [Fintype I] [DecidableEq I] {f : Vec I ≃ₗ[ℂ] Vec I}
    (h : RealMap D D f) (l : lineMap f e c) : Allowed D e :=
  ⟨h.pair l,h.bar l,h.signed_phase l⟩

theorem Data.jk' (D : Data I) (i : I) :
    D.j (D.pair i) * D.k (D.bar i) = D.k i * conj (D.j i) := by
  apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (D.k_sq i))
  rw [← mul_assoc,D.jk,mul_assoc,D.k_sq,mul_one,← mul_assoc,D.k_sq,one_mul]

namespace Allowed
variable (p : Allowed D e)
include p

theorem j_bar (i : I) (h : D.j i * c (D.bar i) = conj (c i) * D.j (e i)) :
    D.j (D.bar i) * c (D.bar (D.bar i)) = conj (c (D.bar i)) * D.j (e (D.bar i)) := by
  rw [p.bar,D.bar_sq,D.j_bar,D.j_bar]
  have he : c i * D.j (e i) * conj (D.j (e i)) =
      conj (D.j i) * conj (c (D.bar i)) * D.j (e i) := by
    rw [← map_mul,h,map_mul,Complex.conj_conj]
    ring
  rw [mul_assoc,D.j_unit,mul_one] at he
  rw [he]
  calc
    _ = D.ε * D.d * (D.j i * conj (D.j i)) *
        (conj (c (D.bar i)) * D.j (e i)) := by ring
    _ = _ := by rw [D.j_unit]; ring

theorem j_pair (hk : ∀ i, c (D.pair i) = D.k i * conj (c i) * D.k (e i))
    (i : I) (h : D.j i * c (D.bar i) = conj (c i) * D.j (e i)) :
    D.j (D.pair i) * c (D.bar (D.pair i)) = conj (c (D.pair i)) * D.j (e (D.pair i)) := by
  rw [D.commute,hk,hk,p.bar,p.pair,map_mul,map_mul,D.k_conj,D.k_conj,Complex.conj_conj]
  calc
    _ = D.j (D.pair i) * D.k (D.bar i) *
        (conj (c (D.bar i)) * D.k (D.bar (e i))) := by ring
    _ = D.k i * conj (D.j i * c (D.bar i)) * D.k (D.bar (e i)) := by
      rw [D.jk',map_mul]; ring
    _ = D.k i * c i * (conj (D.j (e i)) * D.k (D.bar (e i))) := by
      rw [h,map_mul,Complex.conj_conj]; ring
    _ = _ := by rw [← D.jk]; ring
end Allowed

end BMSZ.Counting.RealMatrix.Standard
