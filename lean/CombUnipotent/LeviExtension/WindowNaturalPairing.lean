import CombUnipotent.LeviExtension.VectorMean

/-! # The intertwining linear map preserves the two R-averaged pairings -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K V : Type} [Group K] [AddCommGroup V] [Module ℂ V]
    (r : K →* End ℂ V) (R : Dual ℂ (K → ℂ))
    {U : Type} [AddCommGroup U] [Module ℂ U] (s : K →* End ℂ U)
    (P : End ℂ V) (Q : End ℂ U) (i : V →ₗ[ℂ] U)

/-- The intertwining linear map preserves the two R-averaged pairings. -/
theorem window_natural_pairing
    (hP : ∀ (x : V) (l : Dual ℂ V), l (P x) = R (fun k ↦ l (r k x)))
    (hQ : ∀ (y : U) (l : Dual ℂ U), l (Q y) = R (fun k ↦ l (s k y)))
    (hi : ∀ (k : K) (x : V), i (r k x) = s k (i x))
    (x : V) (l : Dual ℂ U) :
    l (i (P x)) = l (Q (i x)) := by
  have h₁ := hP x (l.comp i)
  have h₂ := hQ (i x) l
  have h₃ : (fun k ↦ (l.comp i) (r k x)) = (fun k ↦ l (s k (i x))) := by
    funext k
    change l (i (r k x)) = l (s k (i x))
    rw [hi k x]
  rw [h₃] at h₁
  exact h₁.trans h₂.symm

end BMSZ.Theory.LeviExtension.CompactBase
