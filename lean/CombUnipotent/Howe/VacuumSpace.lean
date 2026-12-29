import CombUnipotent.Analysis.IntegralFockUniversal

/-!
# The algebraic Heisenberg space of a specified vacuum

This is the smallest invariant linear subspace containing the vacuum.
No closure is taken. The central operators act by scalars, so stability
under the linear oscillator operators is all that is required.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen.Moment Fock

variable {E X : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup X] [Module ℂ X]
  (ρ : E →ₗ[ℂ] Module.End ℂ X) (v : X)

def vacuumSpace : Submodule ℂ X where
  carrier := {x | ∀ U : Submodule ℂ X, v ∈ U → (∀ w z, z ∈ U → ρ w z ∈ U) → x ∈ U}
  zero_mem' := fun U _ _ ↦ U.zero_mem
  add_mem' := fun hx hy U h k ↦ U.add_mem (hx U h k) (hy U h k)
  smul_mem' := fun c _ hx U h k ↦ U.smul_mem c (hx U h k)

theorem vacuum_mem : v ∈ vacuumSpace ρ v := fun _ h _ ↦ h

theorem vacuum_stable (w : E) (x : X) (h : x ∈ vacuumSpace ρ v) :
    ρ w x ∈ vacuumSpace ρ v := fun U hu k ↦ k w x (h U hu k)

theorem vacuum_minimal (U : Submodule ℂ X) (h : v ∈ U)
    (k : ∀ w z, z ∈ U → ρ w z ∈ U) : vacuumSpace ρ v ≤ U := fun _ hx ↦ hx U h k

theorem vacuum_quantized [FiniteDimensional ℂ E] (C : ClassicalSpace E) (T : Module.End ℂ E)
    (x : X) (hx : x ∈ vacuumSpace ρ v) :
    Quantization.quantize C ρ T x ∈ vacuumSpace ρ v := by
  rw [Quantization.quantize,LinearMap.smul_apply,LinearMap.sum_apply]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  rw [Quantization.block_apply,Module.End.mul_apply]
  exact vacuum_stable _ _ _ _ (vacuum_stable _ _ _ _ hx)

def vacuumOperator [FiniteDimensional ℂ E] (C : ClassicalSpace E) (T : Module.End ℂ E) :
    End ℂ (vacuumSpace ρ v) :=
  (Quantization.quantize C ρ T).restrict (vacuum_quantized ρ v C T)

end BMSZ.AC
