import CombUnipotent.Cartans.RealMatrixSpPresentation

/-! # The same diagonal Lie algebra works for each real structure -/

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

open RealTorus
namespace Chart
variable [Fintype A] (B : Chart t s r A)

local notation "F" => evenData t s r A

theorem skew (u : Tangent t s r A) : (F).op u ∈ B.space.g := by
  intro x y
  change B.data.B ((F).op u x) y + B.data.B x ((F).op u y) = 0
  rw [B.data.B_apply,B.data.B_apply,← sum_add_distrib]
  apply sum_eq_zero
  intro i _
  have he : (F).value u (B.data.pair i) = -(F).value u i := (F).skew u i
  rw [(F).apply,(F).apply,he]
  ring

theorem real (u : Tangent t s r A) : B.space.IsReal ((F).op u) := by
  intro x
  funext i
  obtain ⟨j,rfl⟩ := B.data.bar.surjective i
  change B.data.J ((F).op u x) (B.data.bar j) = (F).op u (B.data.J x) (B.data.bar j)
  have he : (F).value u (B.data.bar j) = conj ((F).value u j) := (F).real u j
  rw [B.data.J_bar,(F).apply,(F).apply,B.data.J_bar,he,map_mul,mul_assoc]

theorem stable (u : Tangent t s r A) : ∃ v, B.space.theta ((F).op u) = (F).op v := by
  obtain ⟨v,hv⟩ := (F).stable u
  have he (x : Vec (LinesOf t s r A)) : B.space.S ((F).op u x) = (F).op v (B.space.S x) := by
    rw [ClassicalSpace.S_apply,ClassicalSpace.S_apply,map_smul]
    congr 1
    funext i
    obtain ⟨j,rfl⟩ := B.data.pair.surjective i
    obtain ⟨k,rfl⟩ := B.data.bar.surjective j
    have hh : (F).value v (B.data.pair (B.data.bar k)) = (F).value u k := by
      change (F).value v ((paired t s r A).partner ((paired t s r A).real k)) = _
      rw [(F).skew,(F).real,hv,map_neg,Complex.conj_conj,neg_neg]
    change B.data.L _ _ = (F).op v (B.data.L _) _
    rw [B.data.L_pair,(F).apply,(F).apply,B.data.L_pair,hh]
    simp only [mul_assoc]
  refine ⟨v,LinearMap.ext fun x ↦ ?_⟩
  rw [ClassicalSpace.theta_apply,he,B.space.S_sq]

def family : Toral B.space (Tangent t s r A) where
  op := (F).op
  add := (F).family.add
  smul := (F).family.smul
  skew := B.skew
  real := B.real
  abelian := (F).family.abelian
  stable := B.stable

end Chart

end BMSZ.Counting.RealMatrix.Standard
