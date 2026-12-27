import CombUnipotent.Analysis.SymplecticFrame

/-! # The compact and positive factors on real phase space -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module Real Weights
open scoped InnerProductSpace

variable {l : ℕ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}

theorem turn_skew (x y : Phase l) : ⟪turn l x,y⟫_ℝ = -⟪x,turn l y⟫_ℝ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Fintype.sum_prod_type,Fintype.sum_prod_type,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool,turn_q,turn_p,inner_neg_left,inner_neg_right]
  abel

namespace Adapted

variable (D : Adapted C l) (g : C.realGroup)

@[simp] theorem act_one (x : Phase l) : D.act 1 x = x := by
  apply D.injective
  rw [D.act_vec]
  rfl

theorem vec_neg (x : Phase l) : D.vec (-x) = -D.vec x := by simp [vec]

theorem inner_preserved (h : g.val ∈ C.compactGroup) (x y : Phase l) :
    ⟪D.act g x,D.act g y⟫_ℝ = ⟪x,y⟫_ℝ := by
  rw [D.inner,D.inner,D.act_vec,D.act_vec,ClassicalSpace.h,h.2,g.property.2,g.property.1]
  rfl

def rotation (h : g.val ∈ C.compactGroup) : Phase l ≃ₗᵢ[ℝ] Phase l where
  toFun := D.act g
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := D.act g⁻¹
  left_inv x := by rw [← D.act_mul,inv_mul_cancel,D.act_one]
  right_inv x := by rw [← D.act_mul,mul_inv_cancel,D.act_one]
  norm_map' x := by
    have e := D.inner_preserved g h x x
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

theorem commutes (h : g.val ∈ C.compactGroup) (x : Phase l) :
    D.rotation g h (turn l x) = turn l (D.rotation g h x) := by
  change D.act g (turn l x) = turn l (D.act g x)
  apply D.injective
  rw [D.act_vec,D.vec_turn,D.vec_turn,D.act_vec,h.2,map_neg]

variable (hr : ∀ x, g.val (C.L (g.val x)) = C.L x)
include hr

theorem symmetric : (D.act g).IsSymmetric := by
  intro x y
  rw [D.inner,D.inner,D.act_vec,D.act_vec]
  unfold ClassicalSpace.h
  rw [g.property.2,← g.property.1 (C.L (g.val _)) (C.J _),hr]

theorem reverse (x : Phase l) :
    D.act g (turn l (D.act g x)) = turn l x := by
  apply D.injective
  rw [D.act_vec,D.vec_turn,D.act_vec,D.vec_turn,map_neg,hr]

theorem polar (hpos : ∀ v : V, v ≠ 0 → ∀ a : ℝ, g.val v = (a : ℂ) • v → 0 < a) :
    Polar (turn l) (D.act g) where
  quarter := turn_sq
  skew := turn_skew
  symmetric := D.symmetric g hr
  reverse := D.reverse g hr
  positive x hx a e := by
    apply hpos (D.vec x)
    · have h₀ : D.vec 0 = 0 := by simp [vec]
      rw [← h₀]
      exact fun h ↦ hx (D.injective h)
    · rw [← D.act_vec,e,D.vec_smul]

end Adapted
end BMSZ.Analysis.Symplectic
