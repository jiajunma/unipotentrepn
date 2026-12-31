import CombUnipotent.Howe.PositiveSlice
import CombUnipotent.Howe.PositiveZero

noncomputable section
namespace BMSZ.AC.PositiveQuotient

open Module
open scoped ComplexConjugate
variable {X : Type} [AddCommGroup X] [Module ℂ X]
  {B : Analysis.Positive.Form X} {U S R : Submodule ℂ X}

/-- Every functional on a finite subspace is represented by the restricted form. -/
theorem slice_onto [FiniteDimensional ℂ S] (hB : ∀ x, x ≠ 0 → 0 < (B x x).re) :
    Function.Surjective (slice B S) := by
  let W := LinearMap.range (slice B S)
  have hco : W.dualCoannihilator = ⊥ := by
    apply le_antisymm
    · intro u hu
      have hφ : ∀ φ ∈ W, φ u = 0 :=
        (Submodule.mem_dualCoannihilator u).mp hu
      have h0 : (slice B S) u u = 0 :=
        hφ ((slice B S) u) (by exact ⟨u, rfl⟩)
      have hdiag : B u.val u.val = 0 := h0
      have hu0 : u.val = 0 := zero_of_diagonal hB hdiag
      rw [Submodule.mem_bot]
      exact Subtype.ext hu0
    · exact bot_le
  have hW : W = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), hco]
    simp
  exact LinearMap.range_eq_top.mp hW

end BMSZ.AC.PositiveQuotient
