import CombUnipotent.Fock.Join

/-! # The diagonal noncompact root on two consecutive oscillators -/

noncomputable section

namespace BMSZ.UnitaryFock
open Module LinearMap Finset

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

omit [Fintype I] [Fintype J] [Fintype K] [DecidableEq J] in
theorem lower_inl (x : Degrees (I ⊕ K)) (i : I) :
    left (lower x (.inl i)) = lower (left x) i ∧
    right (lower x (.inl i)) = right x := by
  constructor
  · funext j
    by_cases h : j = i <;> simp [left,lower,h]
  · funext j
    simp [right,lower]

omit [Fintype I] [Fintype J] [Fintype K] [DecidableEq J] in
theorem lower_inr (x : Degrees (I ⊕ K)) (i : K) :
    left (lower x (.inr i)) = left x ∧
    right (lower x (.inr i)) = lower (right x) i := by
  constructor
  · funext j
    simp [left,lower]
  · funext j
    by_cases h : j = i <;> simp [right,lower,h]

theorem join_root (f : Poly I J →ₗ[ℂ] Poly K Empty →ₗ[ℂ] V) (a b : ℂ)
    (h : Diagonal f (root a b) (root a b)) (p : Poly (I ⊕ K) J) :
    join f (root a b p) = 0 := by
  suffices join f ∘ₗ root a b = 0 from DFunLike.congr_fun this p
  refine ext_mon fun x u ↦ ?_
  have ht := h (mon (left x) u) (mon (right x) 0)
  simp only [root,on_mon,map_smul,LinearMap.smul_apply,map_sum,LinearMap.sum_apply,
    map_add,LinearMap.add_apply,Fintype.sum_empty,smul_zero,add_zero] at ht
  simp only [comp_apply,root,on_mon,Fintype.sum_sum_type,map_add,map_smul,map_sum,join_mon,
    lower_inl,lower_inr,LinearMap.zero_apply,smul_add]
  rw [add_right_comm]
  exact ht


theorem consecutive_zero {f : Poly (Fin 2) Unit →ₗ[ℂ] Poly Unit Empty →ₗ[ℂ] V}
    {a b : ℂ} (hb : b ≠ 0)
    (h₁ : Diagonal f (torus Prod.fst) (torus Prod.fst))
    (h₂ : Diagonal f (torus Prod.snd) (torus Prod.snd))
    (h₃ : Diagonal f (root a b) (root a b)) : f = 0 := by
  have hk : Kills (join f) a b :=
    ⟨join_torus f _ h₁,join_torus f _ h₂,join_root f _ _ h₃⟩
  exact join_zero (hk.zero (by simp) hb)

end BMSZ.UnitaryFock
