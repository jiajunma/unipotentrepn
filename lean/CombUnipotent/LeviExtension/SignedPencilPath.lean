import CombUnipotent.LeviExtension.CayleyPathSection
import CombUnipotent.LeviExtension.SignedPencilValue
import CombUnipotent.LeviExtension.SignedPencilSlice
import CombUnipotent.LeviExtension.SignedPencilOrigin

/-! # Construct the transverse displacement of a signed time pencil with arbitrary regular quadratic remainder -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {V α : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Finite α] (C : ClassicalSpace V) (T : End ℂ V)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Construct the transverse displacement of a signed time pencil with arbitrary regular quadratic remainder. -/
theorem signed_pencil_path
    (ht : T ∈ C.p)
    (w : ↥(orbit_directions C T ⊓ C.p) ≃ₗ[ℂ] (α → ℂ))
    (e : (↥(orbit_directions C T ⊓ C.p) × ℂ) ≃ₗ[ℂ] (Option α → ℂ))
    (p : C.g × ℂ →ₗ[ℂ] ↥(orbit_directions C T ⊓ C.p))
    (he : ∀ y : ↥(orbit_directions C T ⊓ C.p) × ℂ, ∀ i : Option α, e y i = i.elim y.2 (w y.1))
    (hp : ∀ x : ↥(orbit_directions C T ⊓ C.p), p (⟨x.val,x.prop.2.1⟩,0) = x)
    (A : End ℂ V) (hA : A ∈ C.p)
    (H : ↥(orbit_directions C T ⊓ C.p) × ℂ → End ℂ V) (hH : regular_vector e H)
    (hHmem : near_zero e (fun y ↦ H y ∈ C.p)) :
    let N := fun y ↦ T + (e y none) • A + (e y none)^2 • H y
    ∃ (d : ↥(orbit_directions C T ⊓ C.p) × ℂ →ₗ[ℂ] End ℂ V)
      (r : MvPowerSeries (Option α) ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ)
      (D : MvPowerSeries Unit ℂ ⊗[ℂ] ↥C.g),
      (∀ y, d y ∈ C.k ∧ ⁅d y,T⁆ = y.1.val) ∧ (∀ z : ℂ, d (0,z) = 0) ∧
      r (MvPowerSeries.X none) = MvPowerSeries.X () ∧
      (origin Unit ℂ).comp r = origin (Option α) ℂ ∧
      (origin Unit ℂ).toLinearMap.rTensor ↥C.g D = 0 ∧
      (∀ i, read ((LinearMap.proj i).comp w.toLinearMap)
        ((p.comp (LinearMap.inl ℂ ↥C.g ℂ)).lTensor (MvPowerSeries Unit ℂ) D) = 0) ∧
      ∀ l : Dual ℂ (End ℂ V), rational_value e (fun i ↦ r (MvPowerSeries.X i))
        (fun y ↦ l (conjugated (motion d y) (N y) - T))
        (read l (C.g.subtype.lTensor (MvPowerSeries Unit ℂ) D)) := by
  dsimp only
  refine cayley_path_section C T ht w e p he hp _ A ?_ ?_ ?_
  · exact signed_pencil_origin e T A H
  · exact signed_pencil_slice e T A H C.p ht hA hHmem
  · intro a hx ha
    exact signed_pencil_value e a T A H hx ha hH

end BMSZ.Theory.LeviExtension.Effective
