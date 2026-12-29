import CombUnipotent.Orbit.Eigenflag.Cayley
import CombUnipotent.Orbit.Eigenflag.ConstantMiddle

/-! # All middle powers are constant on the fixed-flag pencil -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

variable {r : (V ⧸ P) →ₗ[ℂ] V} {Q : Submodule ℂ V} {w : P →ₗ[ℂ] V ⧸ P}

variable {D A H L : Module.End ℂ V} {E : Type*} [AddCommGroup E] [Module ℂ E]
  {σ : Type*} {e : E ≃ₗ[ℂ] (σ → ℂ)} {a : σ → TrivSqZeroExt ℂ ℂ}

omit [FiniteDimensional ℂ V] in
/-- The actual powers of the fixed-flag pencil induce constant
middle maps at every scalar, including zero. -/
theorem pencil_middle (ht : T ∈ C.g) (hk : P ≤ ker T)
    (hh : parameter_direction C P H) (s : ℂ) (i : ℕ) :
    middle_map C P ((T + s • H)^i) = middle_map C P (T^i) := by
  ext u
  let L := T + s • H
  change P.mkQ ((L^i) u) = P.mkQ ((T^i) u)
  rw [← sub_eq_zero,← map_sub]
  apply (Submodule.Quotient.mk_eq_zero P).mpr
  induction i with
  | zero => simp
  | succ i ih =>
    have hi : L ((L^i) u - (T^i) u) = s • ((L^i) u - (T^i) u) :=
      positive_pencil hk hh ih s
    have h₁ := P.smul_mem s ih
    rw [← hi,map_sub] at h₁
    have h₂ := P.smul_mem s (hh.2.2 _ (power_preserves_perp ht hk i u.prop))
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
    convert P.add_mem h₁ h₂ using 1
    dsimp only [L,LinearMap.add_apply,LinearMap.smul_apply]
    abel

theorem incidence_pencil (ht : T ∈ C.g) (hp : admissible C T xs k P)
    (hh : parameter_direction C P H) (s : ℂ) :
    incidence C xs k (T + s • H) s P := by
  refine ⟨C.g.add_mem ht (C.g.smul_mem s hh.1),hp.1,hp.2.1,
    fun _ h ↦ positive_pencil hp.2.2.1 hh h s,fun i ↦ ?_⟩
  rw [← middle_rank,pencil_middle ht hp.2.2.1 hh,middle_rank]
  exact hp.2.2.2 i

end BMSZ.Orbit.Eigenflag
