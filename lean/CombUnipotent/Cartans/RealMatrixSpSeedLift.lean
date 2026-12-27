import CombUnipotent.Cartans.RealMatrixSpScalars

/-! # The real equation on one line from each block -/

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

def RealAt (i : LinesOf t s r A) : Prop :=
  B.data.j i * B.scalar e (B.data.bar i) = conj (B.scalar e i) * B.data.j (e i)

theorem fixed_j (i : LinesOf t s r A) (hi : B.data.bar i = i) : B.data.j i = 1 := by
  have hh := (real_fixed i).mp hi
  rcases i with ⟨j|(p|a),u⟩ <;> simp [Change.split] at hh
  rfl

theorem real_split (p : Allowed B.data e) (a : A) : B.RealAt e (inr (inr a),false) := by
  let i : LinesOf t s r A := (inr (inr a),false)
  have he : B.data.bar i = i := (real_fixed i).mpr rfl
  have hi : B.data.bar (e i) = e i := by rw [← p.bar,he]
  have hs : B.scalar e i = 1 := rfl
  change B.RealAt e i
  rw [RealAt,B.fixed_j i he,B.fixed_j _ hi,he,hs,map_one]

theorem real_compact (p : Allowed B.data e) (a : Fin s ⊕ Fin r) :
    B.RealAt e (inr (inl a),false) := by
  let i : LinesOf t s r A := (inr (inl a),false)
  have he : B.data.bar i = B.data.pair i := (compact_iff i).mpr rfl
  have hk : B.data.k i = 1 := rfl
  have hs : B.scalar e i = 1 := rfl
  have hu := p.compact i he
  rw [Data.signedPhase,Data.signedPhase,hk,mul_one] at hu
  change B.RealAt e i
  rw [RealAt,he,B.scalar_pair e p,hk,hs,map_one,one_mul,one_mul,one_mul,
    hu,mul_assoc,B.data.k_sq,mul_one]

theorem real_complex (a : Fin t) : B.RealAt e (inl (a,false),false) := by
  let i : LinesOf t s r A := (inl (a,false),false)
  let j : LinesOf t s r A := (inl (a,true),false)
  have hb : B.data.bar i = (inl (a,true),true) := by
    change Lines.bar t s r A (inl (a,false),false) = _
    norm_num [Lines.bar,onLines_apply,realAction,complexPair]
  have hs : B.scalar e i = 1 := rfl
  have hj : B.data.j i = 1 := one_mul _
  change B.RealAt e i
  rw [RealAt,hb,hj,hs,map_one,one_mul,one_mul]
  change conj (conj (B.data.j (e i)) * B.data.k (e j)) * B.data.k (e j) = _
  rw [map_mul,Complex.conj_conj,B.data.k_conj,mul_assoc,B.data.k_sq,mul_one]

end Chart

end BMSZ.Counting.RealMatrix.Standard
