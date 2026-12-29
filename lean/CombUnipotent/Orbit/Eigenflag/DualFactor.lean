import CombUnipotent.Orbit.Eigenflag.RankFactor

/-! # Determinants of products over the dual numbers -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

open TrivSqZeroExt

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {n : ℕ} {M N : V →ₗ[ℂ] W}

omit [FiniteDimensional ℂ W] in
theorem coordinate_sum (b : Basis (Fin n) ℂ W) (F : W →ₗ[ℂ] (Fin (n+1) → ℂ))
    (w : W) (i : Fin (n+1)) :
    ∑ k, F (b k) i * b.repr w k = F w i := by
  have h := DFunLike.congr_arg F (b.sum_repr w)
  rw [map_sum] at h
  simpa only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm] using congrFun h i

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem composite_minor {Z : Type*} [AddCommGroup Z] [Module ℂ Z] (b : Basis (Fin n) ℂ Z)
    (R S : Z →ₗ[ℂ] W) (U H : V →ₗ[ℂ] Z) :
    minor_equations (R ∘ₗ U) (R ∘ₗ H + S ∘ₗ U) n := by
  intro p v
  let X : Matrix (Fin (n+1)) (Fin n) (TrivSqZeroExt ℂ ℂ) :=
    Matrix.of fun i k ↦ ⟨p (R (b k)) i,p (S (b k)) i⟩
  let Y : Matrix (Fin n) (Fin (n+1)) (TrivSqZeroExt ℂ ℂ) :=
    Matrix.of fun k j ↦ ⟨b.repr (U (v j)) k,b.repr (H (v j)) k⟩
  have hr := coordinate_sum b (p ∘ₗ R)
  have hs := coordinate_sum b (p ∘ₗ S)
  rw [← det_through_smaller X Y]
  congr 1
  ext i j
  · rw [Matrix.mul_apply,fst_sum]
    exact (hr (U (v j)) i).symm
  · rw [Matrix.mul_apply,snd_sum]
    change p (R (H (v j)) + S (U (v j))) i = _
    rw [map_add,Pi.add_apply]
    simp only [snd_mul,Finset.sum_add_distrib,smul_eq_mul,op_smul_eq_mul]
    exact congrArg₂ (· + ·) (hr (H (v j)) i).symm (hs (U (v j)) i).symm

end BMSZ.Orbit.Eigenflag
