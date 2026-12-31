import CombUnipotent.LeviExtension.WindowNaturalPairing
import CombUnipotent.LeviExtension.VectorMean

/-! # Separate vectors by linear forms and apply the pairing lemma -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {K V : Type} [Group K] [AddCommGroup V] [Module ℂ V]
    (r : K →* End ℂ V) (R : Dual ℂ (K → ℂ))
    {U : Type} [AddCommGroup U] [Module ℂ U] (s : K →* End ℂ U)
    (P : End ℂ V) (Q : End ℂ U) (i : V →ₗ[ℂ] U)

/-- Separate vectors by linear forms and apply the pairing lemma. -/
theorem window_natural_intertwine
    (hP : ∀ (x : V) (l : Dual ℂ V), l (P x) = R (fun k ↦ l (r k x)))
    (hQ : ∀ (y : U) (l : Dual ℂ U), l (Q y) = R (fun k ↦ l (s k y)))
    (hi : ∀ (k : K) (x : V), i (r k x) = s k (i x)) :
    ∀ (x : V), i (P x) = Q (i x) := by
  intro x
  apply Module.eval_apply_injective ℂ
  apply LinearMap.ext
  intro l
  simpa using window_natural_pairing (r := r) (R := R) (s := s) (P := P) (Q := Q) (i := i) hP hQ hi x l

end BMSZ.Theory.LeviExtension.CompactBase
