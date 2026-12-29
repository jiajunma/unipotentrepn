import CombUnipotent.Annihilator.TopHead
import CombUnipotent.Annihilator.TopOrbit
import CombUnipotent.Annihilator.TopPairing

/-! # The Verma column at a maximal integral orbit point
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

theorem top_at_maximum [Fintype R.weyl] (c : Central R) (ho : CentreOrbits R)
  {η x : B.Weight} (hx : ∀ a : R.positive, 0 < R.pairing a.val x)
  (hm : ∀ w : R.integralGroup η, R.pairing (w.val.val η) x ≤ R.pairing η x)
  (ξ : B.Weight) :
  (Z.factors ξ).count (Z.label η) = if ξ = η then 1 else 0 := by
  by_cases hξ : ξ = η
  · subst ξ
    simpa using Z.head_count η
  · rw [ite_eq_right hξ]
    apply List.count_eq_zero_of_not_mem
    intro hi
    obtain ⟨w, he⟩ := Z.factor_integral_orbit c ho hi
    have hle := hm w
    rw [he] at hle
    exact (not_le_of_gt (Z.factor_increases_pairing hx hi hξ)) hle

end BMSZ.Counting.Continuation.AV.Standards
