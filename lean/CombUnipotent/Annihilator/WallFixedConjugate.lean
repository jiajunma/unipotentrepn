import CombUnipotent.Annihilator.WallCells
import CombUnipotent.Annihilator.WallFixed
import CombUnipotent.Annihilator.WallFixedVector

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent Representation JInduction
open scoped Classical
open Finset
variable {G K N V : Type} [Group G] [Finite G] [Group K] [Finite K] [Fintype N]
  [AddCommGroup V] [Module ℂ V]

/-- Conjugate stabilizer images give the same weight. -/
theorem weight_conjugate {H : Type} [Group H] [Finite H]
    (D₀ : Resolution G N) (φ : K →* G) (ψ : H →* G) (n : N) (g : G)
    (he : K ≃ H) (h : ∀ k, ψ (he k) * g = g * φ k) :
    weight D₀ φ n = weight D₀ ψ n := by
  rw [wall_weight_fixed D₀ φ n, wall_weight_fixed D₀ ψ n]
  let ρ := D₀.action n
  let A := characterSpace (1 : K →* ℂ) (ρ.comp φ)
  let B := characterSpace (1 : H →* ℂ) (ρ.comp ψ)
  have hforward (x : A) : ρ g x.1 ∈ B := by
    change ρ g x.1 ∈ characterSpace (1 : H →* ℂ) (ρ.comp ψ)
    rw [mem_wall_fixed]
    intro l
    obtain ⟨k, rfl⟩ := he.surjective l
    have hxmem : x.1 ∈ characterSpace (1 : K →* ℂ) (ρ.comp φ) := x.2
    have hx := (mem_wall_fixed ρ φ x.1).mp hxmem
    calc
      ρ (ψ (he k)) (ρ g x.1) = ρ (ψ (he k) * g) x.1 := by
        rw [← Module.End.mul_apply, ← map_mul]
      _ = ρ (g * φ k) x.1 := by rw [h k]
      _ = ρ g (ρ (φ k) x.1) := by
        rw [map_mul, Module.End.mul_apply]
      _ = ρ g x.1 := by rw [hx k]
  have hback (y : B) : ρ g⁻¹ y.1 ∈ A := by
    change ρ g⁻¹ y.1 ∈ characterSpace (1 : K →* ℂ) (ρ.comp φ)
    rw [mem_wall_fixed]
    intro k
    have hymem : y.1 ∈ characterSpace (1 : H →* ℂ) (ρ.comp ψ) := y.2
    have hy := ((mem_wall_fixed ρ ψ y.1).mp hymem) (he k)
    have hk : φ k = g⁻¹ * ψ (he k) * g := by
      calc
        φ k = g⁻¹ * (g * φ k) := by group
        _ = g⁻¹ * (ψ (he k) * g) := by rw [← h k]
        _ = g⁻¹ * ψ (he k) * g := by group
    have hinv : φ k * g⁻¹ = g⁻¹ * ψ (he k) := by
      calc
        φ k * g⁻¹ = (g⁻¹ * ψ (he k) * g) * g⁻¹ := by rw [hk]
        _ = g⁻¹ * ψ (he k) := by group
    calc
      ρ (φ k) (ρ g⁻¹ y.1) = ρ (φ k * g⁻¹) y.1 := by
        rw [← Module.End.mul_apply, ← map_mul]
      _ = ρ (g⁻¹ * ψ (he k)) y.1 := by rw [hinv]
      _ = ρ g⁻¹ (ρ (ψ (he k)) y.1) := by
        rw [map_mul, Module.End.mul_apply]
      _ = ρ g⁻¹ y.1 := by rw [hy]
  let e : A ≃ₗ[ℂ] B :=
    { toFun := fun x => ⟨ρ g x.1, hforward x⟩
      invFun := fun y => ⟨ρ g⁻¹ y.1, hback y⟩
      left_inv := by
        intro x
        apply Subtype.ext
        change ρ g⁻¹ (ρ g x.1) = x.1
        calc
          ρ g⁻¹ (ρ g x.1) = ρ (g⁻¹ * g) x.1 := by
            rw [← Module.End.mul_apply, ← map_mul]
          _ = x.1 := by simp
      right_inv := by
        intro y
        apply Subtype.ext
        change ρ g (ρ g⁻¹ y.1) = y.1
        calc
          ρ g (ρ g⁻¹ y.1) = ρ (g * g⁻¹) y.1 := by
            rw [← Module.End.mul_apply, ← map_mul]
          _ = y.1 := by simp
      map_add' := by
        intro x y
        apply Subtype.ext
        change ρ g (x.1 + y.1) = ρ g x.1 + ρ g y.1
        exact map_add (ρ g) x.1 y.1
      map_smul' := by
        intro c x
        apply Subtype.ext
        change ρ g (c • x.1) = c • ρ g x.1
        exact map_smul (ρ g) c x.1 }
  exact e.finrank_eq

end BMSZ.Counting.Continuation.AV
