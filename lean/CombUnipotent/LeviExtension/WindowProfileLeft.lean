import CombUnipotent.LeviExtension.VectorMean

/-! # Left translation preserves the coefficient range -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K V : Type} [Group K] [AddCommGroup V] [Module ℂ V]
    (r : K →* End ℂ V) (x : V)

/-- Left translation preserves the coefficient range. -/
theorem window_profile_left (L : Dual ℂ V →ₗ[ℂ] (K → ℂ)) (hL : ∀ l k, L l k = l (r k x)) : ∀ h : K, ∀ f ∈ LinearMap.range L, (fun g ↦ f (h * g)) ∈ LinearMap.range L := by
  intro h f hf
  rcases hf with ⟨l, hl⟩
  refine ⟨l.comp (r h), ?_⟩
  funext k
  change L (l.comp (r h)) k = f (h * k)
  have hmul : r h (r k x) = r (h * k) x := by
    rw [r.map_mul]
    rfl
  calc
    L (l.comp (r h)) k = (l.comp (r h)) (r k x) := hL _ _
    _ = l (r h (r k x)) := rfl
    _ = l (r (h * k) x) := by rw [hmul]
    _ = L l (h * k) := (hL l (h * k)).symm
    _ = f (h * k) := by rw [hl]

end BMSZ.Theory.LeviExtension.CompactBase
