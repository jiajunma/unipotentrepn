import CombUnipotent.Cartans.RealParameterSpActive

/-! # An explicit linear equivalence on the positive grade of any occurrence -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Meta
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
variable {t k : ℕ} {A : Type} [Fintype A]

open RealMatrix Regular Standard FormData Lines Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H : Subgroup (V ≃ₗ[ℂ] V)}
  (p : Standard.Position C H (Chart.realSympl t k A))
local notation "B" => Chart.realSympl t k A

theorem active_zero (x : C.S.eigenspace 1) (hx : onPositive p x = 0) : x = 0 := by
  have h (i : Axis t k A) : p.P.map x.val (active i) = 0 := congrFun hx i
  have ho (i : Axis t k A) := active_other p x _ (h i)
  apply Subtype.ext
  apply p.P.map.injective
  rw [Submodule.coe_zero,map_zero]
  funext z
  rcases z with ⟨⟨i,_|_⟩|(j|a),b⟩
  · exact h (inl (i,b))
  · have he := ho (inl (i,b))
    change p.P.map x.val (Paired.swap _ (Lines.bar t k 0 A (inl (i,false),b))) = 0 at he
    cases b <;> norm_num [Lines.bar,onLines_apply,realAction,complexPair] at he <;> exact he
  · cases b
    · exact h (inr (inl j))
    rcases j with j|j
    · exact active_last p x j
    · exact j.elim0
  · cases b
    · exact h (inr (inr a))
    have he := ho (inr (inr a))
    change p.P.map x.val (Paired.swap _ (Lines.bar t k 0 A (inr (inr a),false))) = 0 at he
    norm_num [Lines.bar,onLines_apply,realAction] at he
    exact he

theorem active_injective : Function.Injective (onPositive p) := by
  intro x y h
  exact sub_eq_zero.mp (active_zero p _ (by rw [map_sub,h,sub_self]))

variable [FiniteDimensional ℂ V]

include p in
theorem active_dimension : finrank ℂ (C.S.eigenspace 1) = finrank ℂ (Axis t k A → ℂ) := by
  have he : C.gradingSignature = (2*t+k+Fintype.card A,2*t+k+Fintype.card A) :=
    p.signature.trans (Signs.sp_signature t k A)
  change C.gradingSignature.1 = _
  rw [he,finrank_pi]
  simp [Axis,Space,CartanB.Axes,Doubled]
  omega

def coordinates : C.S.eigenspace 1 ≃ₗ[ℂ] (Axis t k A → ℂ) :=
  LinearEquiv.ofInjectiveOfFinrankEq (onPositive p) (active_injective p) (active_dimension p)

theorem coordinates_apply (x : C.S.eigenspace 1) (i : Axis t k A) :
    coordinates p x i = p.P.map x.val (active i) := rfl

end BMSZ.Counting.CartanSp.Meta
