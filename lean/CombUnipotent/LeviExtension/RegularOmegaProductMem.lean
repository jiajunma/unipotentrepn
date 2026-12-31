import CombUnipotent.LeviExtension.RegularPost

/-! # Pointwise Ω-scalar multiplication preserves regularity for fixed regular f -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G Ω : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    {Z : Type} [AddCommGroup Z] [Module ℂ Z] [Module Ω Z]
    [IsScalarTower ℂ Ω Z]

/-- Pointwise Ω-scalar multiplication preserves regularity for fixed regular f. -/
theorem regular_omega_product_mem {r : G → Ω} {f : G → Z}
    (hr : r ∈ regular A Ω) (hf : f ∈ regular A Z) :
    (fun g ↦ r g • f g) ∈ regular A Z := by
  change r ∈ Submodule.span A (Set.range (Function.const G : Ω → G → Ω)) at hr
  refine Submodule.span_induction (motive := fun r _ ↦
    (fun g ↦ r g • f g) ∈ regular A Z) (hx := hr) ?_ ?_ ?_ ?_
  · intro y hy
    rcases hy with ⟨c, rfl⟩
    let L : Z →ₗ[ℂ] Z :=
      { toFun := fun z ↦ c • z
        map_add' := by
          intro x y
          exact smul_add c x y
        map_smul' := by
          intro α z
          change c • (α • z) = α • (c • z)
          have hδ (w : Z) : (algebraMap ℂ Ω α) • w = α • w := by
            calc
              (algebraMap ℂ Ω α) • w = (α • (1 : Ω)) • w := by
                simp [Algebra.smul_def]
              _ = α • ((1 : Ω) • w) :=
                IsScalarTower.smul_assoc α (1 : Ω) w
              _ = α • w := by rw [one_smul]
          calc
            c • (α • z) = c • ((algebraMap ℂ Ω α) • z) := by rw [hδ]
            _ = (c * algebraMap ℂ Ω α) • z :=
              (mul_smul c (algebraMap ℂ Ω α) z).symm
            _ = (algebraMap ℂ Ω α * c) • z := by
              rw [mul_comm c (algebraMap ℂ Ω α)]
            _ = (algebraMap ℂ Ω α) • (c • z) :=
              mul_smul (algebraMap ℂ Ω α) c z
            _ = α • (c • z) := hδ (c • z) }
    simpa [L] using (regular_post hf L)
  · change (fun g ↦ (0 : Ω) • f g) ∈ regular A Z
    have hfun : (fun g ↦ (0 : Ω) • f g) = (0 : G → Z) := by
      funext g
      simp
    rw [hfun]
    exact Submodule.zero_mem _
  · intro r₁ r₂ hr₁ hr₂ h₁ h₂
    have hsum : (fun g ↦ (r₁ + r₂) g • f g) =
        (fun g ↦ r₁ g • f g) + (fun g ↦ r₂ g • f g) := by
      funext g
      change (r₁ g + r₂ g) • f g = r₁ g • f g + r₂ g • f g
      exact add_smul (r₁ g) (r₂ g) (f g)
    rw [hsum]
    exact Submodule.add_mem _ h₁ h₂
  · intro a r hr_mem ih
    have hsmul : (fun g ↦ (a • r) g • f g) =
        a • (fun g ↦ r g • f g) := by
      funext g
      change (a.val g • r g) • f g = a.val g • (r g • f g)
      exact IsScalarTower.smul_assoc (a.val g) (r g) (f g)
    rw [hsmul]
    exact Submodule.smul_mem _ a ih

end BMSZ.Theory.LeviExtension.CompactBase
