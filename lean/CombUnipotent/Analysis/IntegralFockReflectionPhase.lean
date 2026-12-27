import CombUnipotent.Analysis.IntegralFockAnti

/-! # Reflection of a normalized lift by an anti-symplectic symmetry -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.SignedIsometry
open Heisenberg CompactFrame
open scoped InnerProductSpace

variable {l : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  (A : SignedIsometry C (-1)) (F : Adapted C l)

def phase : Module.End ℝ (Phase l) :=
  realPart.comp <| ((F.e.symm.toLinearMap.comp
    (A.e.toLinearMap.comp F.e.toLinearMap)).restrictScalars ℝ).comp inc

theorem phase_vec (x : Phase l) : F.vec (A.phase F x) = A.e (F.vec x) :=
  F.recover (v := A.e (F.vec x)) (by rw [A.real,F.fixed])

theorem phase_norm (x : Phase l) : ‖A.phase F x‖ = ‖x‖ := by
  have hv (v : V) : C.h (A.e v) (A.e v) = C.h v v := by
    have h : C.L (A.e v) = -A.e (C.L v) := by
      rw [A.grade,neg_one_smul,neg_neg]
    rw [ClassicalSpace.h,ClassicalSpace.h,A.real,h,LinearMap.BilinForm.neg_left,
      A.form,neg_one_mul,neg_neg]
  have h := F.inner (A.phase F x) (A.phase F x)
  rw [A.phase_vec,hv,← F.inner,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem phase_turn (x : Phase l) : A.phase F (turn l x) = -turn l (A.phase F x) := by
  apply F.injective
  rw [A.phase_vec,F.vec_turn,map_neg,A.grade,F.vec_neg,F.vec_turn,A.phase_vec,neg_one_smul]

def flip (l : ℕ) : Module.End ℝ (Phase l) where
  toFun x := WithLp.toLp 2 fun p ↦ if p.2 then x p else -x p
  map_add' x y := by ext ⟨i,b⟩; cases b <;> simp [add_comm]
  map_smul' c x := by ext ⟨i,b⟩; cases b <;> simp

theorem flip_norm (x : Phase l) : ‖flip l x‖ = ‖x‖ := by
  have h : ⟪flip l x,flip l x⟫_ℝ = ⟪x,x⟫_ℝ := by
    simp only [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    rintro ⟨i,b⟩ _
    cases b <;> simp [flip]
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem flip_turn (x : Phase l) : flip l (turn l x) = -turn l (flip l x) := by
  ext ⟨i,b⟩
  cases b <;> simp [flip]

theorem phase_operator :
    ∃ R : Implementer l, R.UnitaryFrame ∧ ∀ x z,
      Implementer.flipP l (R.sym (point x z)) = point (A.phase F x) (-z) := by
  let a := LinearMap.toContinuousLinearMap ((flip l).comp (A.phase F))
  have ha : good a := by
    intro x
    change ‖flip l (A.phase F x)‖ = _ ∧ flip l (A.phase F (turn l x)) = turn l (flip l _)
    rw [flip_norm,A.phase_norm,A.phase_turn,map_neg,flip_turn,neg_neg]
    exact ⟨rfl,rfl⟩
  let g := ContinuousLinearMap.isUnit_iff_bijective.mpr (good_bijective a ha)
  let k : K l := ⟨g.unit,ha⟩
  refine ⟨(oscillator l).atPoint k,(rotations l).unitary k,?_⟩
  intro x z
  rw [oscillator_point]
  change Implementer.flipP l (point (flip l (A.phase F x)) z) = _
  apply Point.ext
  · rfl
  · change -(-(point (A.phase F x) (-z)).p) = _
    rw [neg_neg]
  rfl

theorem commutes (g : C.realGroup) (h : ∀ v, A.e (g.val v) = g.val (A.e v)) (x : Phase l) :
    A.phase F (F.act g x) = F.act g (A.phase F x) := by
  apply F.injective
  rw [A.phase_vec,F.act_vec,F.act_vec,A.phase_vec,h]

end BMSZ.Analysis.Symplectic.SignedIsometry
